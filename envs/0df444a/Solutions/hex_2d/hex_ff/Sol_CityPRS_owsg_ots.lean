-- Prove2me | solution 1 for CityPRS.owsg_ots
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:31:42.348036+00:00
-- url     : https://prove2.me/submissions/b1282684-ad20-42fe-a3fe-2409fe7675b8

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS

open scoped BigOperators Matrix ComplexOrder

namespace CityPRS

lemma ip_tens_self {d T : ℕ} (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    ip (tens (t := T) φ) (tens φ) = 1 := by
  have : ip (tens (t := T) φ) (tens φ) = ∏ _i : Fin T, ip φ φ := by
    simp only [ip, tens, Fintype.prod_sum, star_prod, ← Finset.prod_mul_distrib]
  rw [this, hφ, Finset.prod_const_one]

lemma embed_isometry {K : Type} {d : ℕ} (G : StateGen K d) (T : ℕ) (kt : K) (β : Bool)
    (h : IsUnitVec (G.φ kt)) : (embed G T kt β)ᴴ * embed G T kt β = 1 := by
  have hs := ip_tens_self (T := T) (G.φ kt) h
  simp only [ip] at hs
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embed, Matrix.one_apply,
    Fintype.sum_prod_type]
  cases β
  · simp only [Bool.false_eq_true, if_false]
    have key : ∀ a : ℂ, ∑ x1 : Fin T → Fin d, star (a * if x1 = y then 1 else 0) *
        (a * if x1 = y' then 1 else 0) = star a * a * if y = y' then 1 else 0 := by
      intro a
      rw [Finset.sum_eq_single y]
      · by_cases hy : y = y' <;> simp [hy]
      · intro b _ hb; simp [hb]
      · simp
    simp_rw [key]
    rw [← Finset.sum_mul, hs, one_mul]
  · simp only [if_true]
    rw [Finset.sum_eq_single y]
    · by_cases hy : y = y'
      · subst hy; simpa using hs
      · simp [hy]
    · intro b _ hb; simp [hb]
    · simp

lemma otsInv_psd {K : Type} [Fintype K] [DecidableEq K] [Inhabited K] {d T : ℕ}
    (G : StateGen K d) (F : OTSForger K d T) (hF : F.IsValid) (k' : K) :
    (otsInv G F k').PosSemidef := by
  unfold otsInv
  apply Matrix.PosSemidef.smul
  · refine Matrix.posSemidef_sum _ (fun kt _ => Matrix.posSemidef_sum _ (fun β _ =>
      Matrix.posSemidef_sum _ (fun j _ => ?_)))
    apply Matrix.PosSemidef.add
    · exact ((hF.2 β kt).1 k').conjTranspose_mul_mul_same _
    · split_ifs
      · exact Matrix.posSemidef_conjTranspose_mul_self _
      · exact Matrix.PosSemidef.zero
  · apply inv_nonneg.mpr
    exact_mod_cast Nat.zero_le _

lemma kraus_sum {K : Type} [Fintype K] {d T : ℕ} (F : OTSForger K d T) (hF : F.IsValid)
    (E : Matrix (PK T d) (Fin T → Fin d) ℂ) (β : Bool) :
    ∑ j : F.J, ((F.Kr β j * E)ᴴ * (F.Kr β j * E) + (F.Kr (!β) j * E)ᴴ * (F.Kr (!β) j * E))
      = Eᴴ * E := by
  have h1 : ∀ b j, (F.Kr b j * E)ᴴ * (F.Kr b j * E) = Eᴴ * ((F.Kr b j)ᴴ * F.Kr b j) * E := by
    intro b j; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  simp only [h1, ← Matrix.mul_add, ← Matrix.add_mul]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, Finset.sum_add_distrib]
  have h2 : ∑ j, (F.Kr β j)ᴴ * F.Kr β j + ∑ j, (F.Kr (!β) j)ᴴ * F.Kr (!β) j = 1 := by
    have := hF.1
    rw [Fintype.sum_bool] at this
    cases β
    · simpa [add_comm] using this
    · simpa using this
  rw [h2, Matrix.mul_one]

lemma otsInv_sum {K : Type} [Fintype K] [DecidableEq K] [Inhabited K] {d T : ℕ}
    (G : StateGen K d) (hG : G.IsValid) (F : OTSForger K d T) (hF : F.IsValid) :
    ∑ k', otsInv G F k' = 1 := by
  unfold otsInv
  rw [← Finset.smul_sum]
  have hswap : ∀ f : K → K → Bool → F.J → Matrix (Fin T → Fin d) (Fin T → Fin d) ℂ,
      ∑ k', ∑ kt, ∑ β, ∑ j, f k' kt β j = ∑ kt, ∑ β, ∑ j, ∑ k', f k' kt β j := by
    intro f
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun kt _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [Finset.sum_comm]
  rw [hswap]
  have hin : ∀ kt β j, ∑ k' : K, ((F.Kr β j * embed G T kt β)ᴴ * F.N β kt k' *
      (F.Kr β j * embed G T kt β) + (if k' = default then (F.Kr (!β) j * embed G T kt β)ᴴ *
        (F.Kr (!β) j * embed G T kt β) else 0)) =
      (F.Kr β j * embed G T kt β)ᴴ * (F.Kr β j * embed G T kt β) +
        (F.Kr (!β) j * embed G T kt β)ᴴ * (F.Kr (!β) j * embed G T kt β) := by
    intro kt β j
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, (hF.2 β kt).2,
      Matrix.mul_one, Finset.sum_ite_eq']
    simp
  simp only [hin, kraus_sum F hF, embed_isometry G T _ _ (hG _)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hK : (Fintype.card K : ℂ) ≠ 0 := by
    have : 0 < Fintype.card K := Fintype.card_pos
    exact_mod_cast this.ne'
  convert one_smul ℂ (1 : Matrix (Fin T → Fin d) (Fin T → Fin d) ℂ) using 2
  push_cast
  field_simp

lemma ip_sum_mulVec {ι n : Type*} [Fintype n] (s : Finset ι) (u : n → ℂ)
    (A : ι → Matrix n n ℂ) : ip u ((∑ i ∈ s, A i) *ᵥ u) = ∑ i ∈ s, ip u (A i *ᵥ u) := by
  rw [Matrix.sum_mulVec]
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma ip_eq_dot {n : Type*} [Fintype n] (u v : n → ℂ) : ip u v = star u ⬝ᵥ v := rfl

lemma ip_conj_mulVec {n m : Type*} [Fintype n] [Fintype m] (u : n → ℂ) (B : Matrix m n ℂ)
    (A : Matrix m m ℂ) : ip u ((Bᴴ * A * B) *ᵥ u) = ip (B *ᵥ u) (A *ᵥ (B *ᵥ u)) := by
  rw [ip_eq_dot, ip_eq_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma ip_conj_mulVec' {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m] (u : n → ℂ)
    (B : Matrix m n ℂ) : ip u ((Bᴴ * B) *ᵥ u) = ip (B *ᵥ u) (B *ᵥ u) := by
  have := ip_conj_mulVec u B 1
  rwa [Matrix.mul_one, Matrix.one_mulVec] at this

lemma ip_self_re_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ (ip v v).re := by
  simp only [ip, Complex.re_sum]
  apply Finset.sum_nonneg; intro i _
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]

lemma ip_smul' {n : Type*} [Fintype n] (u v : n → ℂ) (c : ℂ) : ip u (c • v) = c * ip u v := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma ip_add' {n : Type*} [Fintype n] (u v w : n → ℂ) : ip u (v + w) = ip u v + ip u w := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma embed_true {K : Type} {d : ℕ} (G : StateGen K d) (T : ℕ) (kt k : K) :
    embed G T kt true *ᵥ tens (G.φ k) = pkVec G T k kt := by
  ext x
  simp only [Matrix.mulVec, dotProduct, embed, if_true, pkVec, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x.1]
  · simp [mul_comm]
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · simp

lemma embed_false {K : Type} {d : ℕ} (G : StateGen K d) (T : ℕ) (kt k : K) :
    embed G T kt false *ᵥ tens (G.φ k) = pkVec G T kt k := by
  ext x
  simp only [Matrix.mulVec, dotProduct, embed, Bool.false_eq_true, if_false, pkVec, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul]
  rw [Finset.sum_eq_single x.2]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · simp

lemma ip_otsInv_re {K : Type} [Fintype K] [DecidableEq K] [Inhabited K] {d T : ℕ}
    (G : StateGen K d) (F : OTSForger K d T) (k k' : K) :
    (ip (tens (G.φ k)) (otsInv G F k' *ᵥ tens (G.φ k))).re =
      ((2 * Fintype.card K : ℝ))⁻¹ * ∑ kt : K, ∑ β : Bool, ∑ j : F.J,
        ((ip (F.Kr β j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))
          (F.N β kt k' *ᵥ (F.Kr β j *ᵥ (embed G T kt β *ᵥ tens (G.φ k))))).re +
         (if k' = default then (ip (F.Kr (!β) j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))
          (F.Kr (!β) j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))).re else 0)) := by
  have hterm : ∀ kt β j, ip (tens (G.φ k)) (((F.Kr β j * embed G T kt β)ᴴ * F.N β kt k' *
      (F.Kr β j * embed G T kt β) + (if k' = default then (F.Kr (!β) j * embed G T kt β)ᴴ *
        (F.Kr (!β) j * embed G T kt β) else 0)) *ᵥ tens (G.φ k)) =
      ip (F.Kr β j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))
          (F.N β kt k' *ᵥ (F.Kr β j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))) +
        (if k' = default then ip (F.Kr (!β) j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))
          (F.Kr (!β) j *ᵥ (embed G T kt β *ᵥ tens (G.φ k))) else 0) := by
    intro kt β j
    rw [Matrix.add_mulVec, ip_add', ip_conj_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    split_ifs
    · rw [ip_conj_mulVec', ← Matrix.mulVec_mulVec]
    · simp [ip]
  unfold otsInv
  rw [Matrix.smul_mulVec, ip_smul', ip_sum_mulVec]
  simp only [ip_sum_mulVec, hterm]
  have : ((2 * Fintype.card K : ℂ))⁻¹ = (((2 * Fintype.card K : ℝ))⁻¹ : ℝ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.re_sum, Complex.add_re]
  apply Finset.sum_congr rfl; intro kt _
  apply Finset.sum_congr rfl; intro β _
  apply Finset.sum_congr rfl; intro j _
  congr 1
  split_ifs <;> simp

lemma reorder5 {A B C D E M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [AddCommMonoid M] (f : A → B → C → D → E → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ d, ∑ a, ∑ c, ∑ e, ∑ b, f a b c d e := by
  have inner : ∀ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e = ∑ c, ∑ d, ∑ e, ∑ b, f a b c d e := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    exact Finset.sum_comm
  simp_rw [inner]
  have inner2 : ∀ a, ∑ c, ∑ d, ∑ e, ∑ b, f a b c d e = ∑ d, ∑ c, ∑ e, ∑ b, f a b c d e :=
    fun a => Finset.sum_comm
  simp_rw [inner2]
  exact Finset.sum_comm

theorem owsg_ots' {K : Type} [Fintype K] [DecidableEq K] [Inhabited K] {d T : ℕ}
    (G : StateGen K d) (hG : G.IsValid) (F : OTSForger K d T) (hF : F.IsValid) :
    IsPOVM (otsInv G F) ∧ otsAdv G F ≤ 2 * owsgAdv G T (otsInv G F) := by
  refine ⟨⟨fun k' => otsInv_psd G F hF k', otsInv_sum G hG F hF⟩, ?_⟩
  -- notation
  let Y : K → K → K → Bool → F.J → ℝ := fun k k' kt β j =>
    (ip (F.Kr β j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))
      (F.N β kt k' *ᵥ (F.Kr β j *ᵥ (embed G T kt β *ᵥ tens (G.φ k))))).re
  let Ab : K → K → K → Bool → F.J → ℝ := fun k k' kt β j =>
    if k' = default then (ip (F.Kr (!β) j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))
      (F.Kr (!β) j *ᵥ (embed G T kt β *ᵥ tens (G.φ k)))).re else 0
  have hAb : ∀ k k' kt β j, 0 ≤ Ab k k' kt β j := by
    intro k k' kt β j; simp only [Ab]; split_ifs
    · exact ip_self_re_nonneg _
    · exact le_refl _
  set c : ℝ := (Fintype.card K : ℝ) with hc
  have hcpos : 0 < c := by
    have : 0 < Fintype.card K := Fintype.card_pos
    simp only [hc]; exact_mod_cast this
  set S : ℝ := ∑ k, ∑ k', (∑ kt, ∑ β, ∑ j, Y k k' kt β j) *
    Complex.normSq (ip (G.φ k') (G.φ k)) with hS
  have hlow : c⁻¹ * ((2 * c)⁻¹ * S) ≤ owsgAdv G T (otsInv G F) := by
    unfold owsgAdv avgR
    simp only [ip_otsInv_re]
    rw [← hc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcpos.le)
    rw [hS, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k' _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
    apply Finset.sum_le_sum; intro kt _
    apply Finset.sum_le_sum; intro β _
    apply Finset.sum_le_sum; intro j _
    exact le_add_of_nonneg_right (hAb k k' kt β j)
  have hots : otsAdv G F = (c * c)⁻¹ * S := by
    unfold otsAdv avgR
    rw [Fintype.card_prod, Nat.cast_mul, ← hc]
    congr 1
    have hR : S = ∑ β, ∑ k, ∑ kt, ∑ j, ∑ k', Y k k' kt β j *
        Complex.normSq (ip (G.φ k') (G.φ k)) := by
      rw [hS]
      simp only [Finset.sum_mul]
      exact reorder5 _
    rw [hR, Finset.sum_comm, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl (fun k0 _ => Finset.sum_congr rfl (fun k1 _ =>
        Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun σ _ => ?_))))
      simp only [Y, embed_true, slot, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k1 _ => Finset.sum_congr rfl (fun k0 _ =>
        Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun σ _ => ?_))))
      simp only [Y, embed_false, slot, if_true, Bool.not_false, Bool.false_eq_true, if_false]
  rw [hots]
  have : (c * c)⁻¹ * S = 2 * (c⁻¹ * ((2 * c)⁻¹ * S)) := by
    field_simp
  rw [this]
  linarith

end CityPRS

open CityPRS in
theorem solution {K : Type} [Fintype K] [DecidableEq K] [Inhabited K] {d T : ℕ}
    (G : StateGen K d) (hG : G.IsValid) (F : OTSForger K d T) (hF : F.IsValid) :
    IsPOVM (otsInv G F) ∧ otsAdv G F ≤ 2 * owsgAdv G T (otsInv G F) :=
  owsg_ots' G hG F hF

#print axioms solution

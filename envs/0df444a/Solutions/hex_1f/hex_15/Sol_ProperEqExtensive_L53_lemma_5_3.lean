-- Prove2me | solution 1 for ProperEqExtensive.L53.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:28:03.324872+00:00
-- url     : https://prove2.me/submissions/b9849c16-768a-4e96-9624-eccc989a9c62

import Mathlib
import Theorems.hex_27.hex_3d.Thm_ProperEqExtensive_PPADRed_intpoly_sign_const
import Theorems.hex_ed.hex_b3.Thm_ProperEqExtensive_PPADRed_intpoly_no_small_root

open Polynomial Matrix

namespace ProperEqExtensive.L53

/-- evaluation of an integer polynomial at a real point -/
noncomputable def ev (ε : ℝ) : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) ε

theorem ev_apply (ε : ℝ) (p : ℤ[X]) : ev ε p = (p.map (Int.castRingHom ℝ)).eval ε := by
  simp [ev, Polynomial.eval_map]

/-- coefficient bound for a product -/
theorem coeff_prod_le {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) (d h : ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d) (hh : ∀ i ∈ s, ∀ n, |(f i).coeff n| ≤ h) :
    ∀ n, |(∏ i ∈ s, f i).coeff n| ≤ (((d + 1) * h : ℕ) : ℤ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp [Polynomial.coeff_one]; split_ifs <;> simp
  | insert a s ha ih =>
    intro n
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Polynomial.coeff_mul]
    have ih' := ih (fun i hi => hd i (Finset.mem_insert_of_mem hi)) (fun i hi => hh i (Finset.mem_insert_of_mem hi))
    set B : ℤ := (((d + 1) * h : ℕ) : ℤ) ^ s.card
    have hB : 0 ≤ B := by positivity
    calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, |(f a).coeff x.1| * B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ih' _) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range (n + 1), |(f a).coeff i|) * B := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
      _ ≤ (∑ i ∈ Finset.range (d + 1), |(f a).coeff i|) * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => i ≤ d)]
          have h0 : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬ i ≤ d), |(f a).coeff i| = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have : d < i := lt_of_not_ge (Finset.mem_filter.1 hi).2
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd a (Finset.mem_insert_self a s)) this)]
            simp
          rw [h0, add_zero]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
          intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      _ ≤ ((d + 1 : ℕ) * (h : ℤ)) * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          calc ∑ i ∈ Finset.range (d + 1), |(f a).coeff i| ≤ ∑ _i ∈ Finset.range (d + 1), (h : ℤ) :=
                Finset.sum_le_sum fun i _ => hh a (Finset.mem_insert_self a s) i
            _ = _ := by simp
      _ = (((d + 1) * h : ℕ) : ℤ) ^ (s.card + 1) := by
          rw [pow_succ, mul_comm]; push_cast; rfl


/-- coefficient bound for a determinant of an integer-polynomial matrix -/
theorem coeff_det_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ[X]) (d h : ℕ)
    (hd : ∀ r k, (A r k).natDegree ≤ d) (hh : ∀ r k n, |(A r k).coeff n| ≤ h) :
    ∀ n, |A.det.coeff n| ≤ ((m.factorial * ((d + 1) * h) ^ m : ℕ) : ℤ) := by
  intro n
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ • ∏ i, A (σ i) i).coeff n|
      ≤ ∑ _σ : Equiv.Perm (Fin m), (((d + 1) * h : ℕ) : ℤ) ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Polynomial.coeff_smul, Units.smul_def, zsmul_eq_mul]
        rw [abs_mul]
        have h1 : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        simp only [Int.cast_id] at *
        rw [h1, one_mul]
        have := coeff_prod_le Finset.univ (fun i => A (σ i) i) d h (fun i _ => hd _ _) (fun i _ => hh _ _) n
        simpa using this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; push_cast; ring

/-- sign data of an integer polynomial is constant on `(0, 1/(N+1))` -/
theorem sign_const (p : ℤ[X]) (N : ℕ) (hN : ∀ n, |p.coeff n| ≤ N) (s t : ℝ) (hs0 : 0 < s)
    (hs : s * (N + 1) < 1) (ht0 : 0 < t) (ht : t * (N + 1) < 1) :
    (0 < ev s p ↔ 0 < ev t p) ∧ (ev s p = 0 ↔ ev t p = 0) := by
  rw [ev_apply, ev_apply]
  by_cases hp : p = 0
  · subst hp; simp
  refine ⟨ProperEqExtensive.PPADRed.intpoly_sign_const p hp N hN s t hs0 hs ht0 ht, ?_⟩
  have h1 := ProperEqExtensive.PPADRed.intpoly_no_small_root p hp N hN s hs0 hs
  have h2 := ProperEqExtensive.PPADRed.intpoly_no_small_root p hp N hN t ht0 ht
  simp [h1, h2]


theorem inv_mul_nonneg_congr (a b a' b' : ℝ) (ha : a ≠ 0) (h1 : 0 < a ↔ 0 < a') (h2 : a = 0 ↔ a' = 0)
    (h3 : 0 < b ↔ 0 < b') (h4 : b = 0 ↔ b' = 0) : 0 ≤ a⁻¹ * b ↔ 0 ≤ a'⁻¹ * b' := by
  have ha' : a' ≠ 0 := fun h => ha (h2.2 h)
  have key : ∀ x y : ℝ, x ≠ 0 → (0 ≤ x⁻¹ * y ↔ (0 < x ∧ 0 ≤ y) ∨ (x < 0 ∧ y ≤ 0)) := by
    intro x y hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · constructor
      · intro h; right; refine ⟨hx, ?_⟩
        by_contra hy; push Not at hy
        have : x⁻¹ * y < 0 := mul_neg_of_neg_of_pos (inv_lt_zero.2 hx) hy
        linarith
      · rintro (⟨h, -⟩ | ⟨-, hy⟩)
        · linarith
        · exact mul_nonneg_of_nonpos_of_nonpos (inv_lt_zero.2 hx).le hy
    · constructor
      · intro h; left; refine ⟨hx, ?_⟩
        by_contra hy; push Not at hy
        have : x⁻¹ * y < 0 := mul_neg_of_pos_of_neg (inv_pos.2 hx) hy
        linarith
      · rintro (⟨-, hy⟩ | ⟨h, -⟩)
        · exact mul_nonneg (inv_pos.2 hx).le hy
        · linarith
  rw [key a b ha, key a' b' ha']
  have hn : a < 0 ↔ a' < 0 := by
    constructor
    · intro h; rcases lt_trichotomy a' 0 with h' | h' | h'
      · exact h'
      · exact absurd (h2.2 h') ha
      · linarith [h1.2 h']
    · intro h; rcases lt_trichotomy a 0 with h' | h' | h'
      · exact h'
      · exact absurd h' ha
      · linarith [h1.1 h']
  have hb1 : 0 ≤ b ↔ 0 ≤ b' := by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h3, eq_comm, h4, eq_comm]
  have hb2 : b ≤ 0 ↔ b' ≤ 0 := by
    rw [← not_lt, ← not_lt, h3]
  rw [h1, hn, hb1, hb2]

/-- The polynomial complementary-basis matrix. -/
noncomputable def basP {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ[X]) (C : Fin m → Bool) :
    Matrix (Fin m) (Fin m) ℤ[X] :=
  Matrix.of fun r k => if C k then -M r k else if r = k then 1 else 0

theorem lemma_5_3' (m d h : ℕ) (M : Matrix (Fin m) (Fin m) ℤ[X]) (q : Fin m → ℤ[X])
    (hMd : ∀ r k, (M r k).natDegree ≤ d) (hqd : ∀ r, (q r).natDegree ≤ d)
    (hMh : ∀ r k n, |(M r k).coeff n| ≤ h) (hqh : ∀ r n, |(q r).coeff n| ≤ h) (h1 : 1 ≤ h)
    (C : Fin m → Bool) (B : ℝ → Matrix (Fin m) (Fin m) ℝ) (y : ℝ → Fin m → ℝ)
    (hB : ∀ ε r k, B ε r k =
      if C k then -((M r k).map (Int.castRingHom ℝ)).eval ε else if r = k then 1 else 0)
    (hy : ∀ ε r, y ε r = ((q r).map (Int.castRingHom ℝ)).eval ε) :
    let εs : ℝ := 1 / (2 * (((m.factorial * ((d + 1) * h) ^ m : ℕ) : ℝ) + 1))
    0 < εs ∧
    (((B εs).det ≠ 0 ∧ ∀ k, 0 ≤ ((B εs)⁻¹ *ᵥ y εs) k) →
      ∀ ε : ℝ, 0 < ε → ε ≤ εs →
        ((B ε).det ≠ 0 ∧ ∀ k, 0 ≤ ((B ε)⁻¹ *ᵥ y ε) k) ∧
        ∃ z w : Fin m → ℝ, (∀ k, 0 ≤ z k) ∧ (∀ k, 0 ≤ w k) ∧ (∀ k, C k = false → z k = 0) ∧
          (∀ k, C k = true → w k = 0) ∧
          ∀ r, w r = ∑ k, ((M r k).map (Int.castRingHom ℝ)).eval ε * z k + y ε r) := by
  intro εs
  set N : ℕ := m.factorial * ((d + 1) * h) ^ m with hN
  have hεs : 0 < εs := by positivity
  refine ⟨hεs, fun hfeas ε hε0 hεle => ?_⟩
  have hsN : εs * (N + 1) < 1 := by
    show 1 / (2 * ((N : ℝ) + 1)) * (N + 1) < 1
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
  have htN : ε * (N + 1) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hεle (by positivity)) hsN
  -- polynomial matrices
  have hBmap : ∀ e, B e = (basP M C).map (ev e) := by
    intro e; ext r k; rw [hB]; simp only [basP, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [ev_apply]
  have hymap : ∀ e, y e = fun r => ev e (q r) := by intro e; funext r; rw [hy, ev_apply]
  have hentries : ∀ (A : Matrix (Fin m) (Fin m) ℤ[X]), (∀ r k, A r k = -M r k ∨ A r k = 1 ∨ A r k = 0 ∨ A r k = q r) →
      ∀ n, |A.det.coeff n| ≤ (N : ℤ) := by
    intro A hA
    refine coeff_det_le A d h (fun r k => ?_) (fun r k n => ?_)
    · rcases hA r k with e | e | e | e <;> rw [e]
      · rw [natDegree_neg]; exact hMd r k
      · simp
      · simp
      · exact hqd r
    · rcases hA r k with e | e | e | e <;> rw [e]
      · rw [coeff_neg, abs_neg]; exact hMh r k n
      · rw [coeff_one]; split_ifs <;> simp; exact_mod_cast h1
      · simp
      · exact hqh r n
  have hdetP := hentries (basP M C) (fun r k => by
    simp only [basP, Matrix.of_apply]; split_ifs <;> simp)
  have hdetPk : ∀ k, ∀ n, |((basP M C).updateCol k q).det.coeff n| ≤ (N : ℤ) := fun k =>
    hentries _ (fun r j => by
      simp only [Matrix.updateCol_apply, basP, Matrix.of_apply]; split_ifs <;> simp)
  have hdet : ∀ e, (B e).det = ev e (basP M C).det := by
    intro e; rw [hBmap, RingHom.map_det]; rfl
  have hcr : ∀ e, (B e).det ≠ 0 → ∀ k, ((B e)⁻¹ *ᵥ y e) k = ((B e).det)⁻¹ * ev e ((basP M C).updateCol k q).det := by
    intro e he k
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      Matrix.cramer_apply, smul_eq_mul, Ring.inverse_eq_inv']
    congr 1
    rw [hBmap, hymap, RingHom.map_det]
    congr 1
    ext r j
    simp only [Matrix.updateCol_apply, Matrix.map_apply, RingHom.mapMatrix_apply]
    split_ifs <;> rfl
  obtain ⟨sa1, sa2⟩ := sign_const _ N hdetP εs ε hεs hsN hε0 htN
  have hdε : (B ε).det ≠ 0 := by rw [hdet]; rw [hdet] at hfeas; exact fun h => hfeas.1 (sa2.2 h)
  have hfe : (B ε).det ≠ 0 ∧ ∀ k, 0 ≤ ((B ε)⁻¹ *ᵥ y ε) k := by
    refine ⟨hdε, fun k => ?_⟩
    have h0 := hfeas.2 k
    rw [hcr εs hfeas.1] at h0
    rw [hcr ε hdε]
    obtain ⟨sb1, sb2⟩ := sign_const _ N (hdetPk k) εs ε hεs hsN hε0 htN
    rw [hdet] at h0 ⊢
    rw [hdet] at hfeas
    exact (inv_mul_nonneg_congr _ _ _ _ hfeas.1 sa1 sa2 sb1 sb2).1 h0
  refine ⟨hfe, ?_⟩
  set x := (B ε)⁻¹ *ᵥ y ε
  have hBx : B ε *ᵥ x = y ε := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdε), Matrix.one_mulVec]
  refine ⟨fun k => if C k then x k else 0, fun k => if C k then 0 else x k, fun k => ?_, fun k => ?_,
    fun k hk => by simp [hk], fun k hk => by simp [hk], fun r => ?_⟩
  · show 0 ≤ (if C k then x k else 0)
    split_ifs; exact hfe.2 k; exact le_rfl
  · show 0 ≤ (if C k then 0 else x k)
    split_ifs; exact le_rfl; exact hfe.2 k
  · have := congrFun hBx r
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, hB]
    have hterm : ∀ k, (if C k = true then -((M r k).map (Int.castRingHom ℝ)).eval ε else if r = k then 1 else 0) * x k
        = -(((M r k).map (Int.castRingHom ℝ)).eval ε * (if C k then x k else 0)) +
          (if r = k then (if C k then 0 else x k) else 0) := by
      intro k; by_cases hc : C k <;> by_cases hr : r = k <;> simp [hc, hr]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq]
    simp

end ProperEqExtensive.L53

open ProperEqExtensive.L53 in
theorem solution (m d h : ℕ) (M : Matrix (Fin m) (Fin m) ℤ[X]) (q : Fin m → ℤ[X])
    (hMd : ∀ r k, (M r k).natDegree ≤ d) (hqd : ∀ r, (q r).natDegree ≤ d)
    (hMh : ∀ r k n, |(M r k).coeff n| ≤ h) (hqh : ∀ r n, |(q r).coeff n| ≤ h) (h1 : 1 ≤ h)
    (C : Fin m → Bool) (B : ℝ → Matrix (Fin m) (Fin m) ℝ) (y : ℝ → Fin m → ℝ)
    (hB : ∀ ε r k, B ε r k =
      if C k then -((M r k).map (Int.castRingHom ℝ)).eval ε else if r = k then 1 else 0)
    (hy : ∀ ε r, y ε r = ((q r).map (Int.castRingHom ℝ)).eval ε) :
    let εs : ℝ := 1 / (2 * (((m.factorial * ((d + 1) * h) ^ m : ℕ) : ℝ) + 1))
    0 < εs ∧
    (((B εs).det ≠ 0 ∧ ∀ k, 0 ≤ ((B εs)⁻¹ *ᵥ y εs) k) →
      ∀ ε : ℝ, 0 < ε → ε ≤ εs →
        ((B ε).det ≠ 0 ∧ ∀ k, 0 ≤ ((B ε)⁻¹ *ᵥ y ε) k) ∧
        ∃ z w : Fin m → ℝ, (∀ k, 0 ≤ z k) ∧ (∀ k, 0 ≤ w k) ∧ (∀ k, C k = false → z k = 0) ∧
          (∀ k, C k = true → w k = 0) ∧
          ∀ r, w r = ∑ k, ((M r k).map (Int.castRingHom ℝ)).eval ε * z k + y ε r) := lemma_5_3' m d h M q hMd hqd hMh hqh h1 C B y hB hy

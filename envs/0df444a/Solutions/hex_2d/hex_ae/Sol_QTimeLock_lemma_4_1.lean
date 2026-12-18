-- Prove2me | solution 1 for QTimeLock.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:21:49.024972+00:00
-- url     : https://prove2.me/submissions/069f81e7-5c73-4ee8-b54f-0d5c5879a091

import Mathlib
import Definitions.hex_b7.hex_72.Def_QTimeLock_Construction
import Theorems.hex_73.hex_2d.Thm_QTimeLock_footnote_5

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open PPADSIS.SubexpSIS

open QTimeLock

namespace L41

/-! ### Norms of vectors -/

section vnorm

variable {ι : Type} [Fintype ι]

lemma vnorm_eq (v : ι → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vnorm_nonneg (v : ι → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_add_le (v w : ι → ℂ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  simp only [vnorm_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma vnorm_sum_le {α : Type} (s : Finset α) (f : α → ι → ℂ) :
    vnorm (∑ t ∈ s, f t) ≤ ∑ t ∈ s, vnorm (f t) := by
  simp only [vnorm_eq, WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma vnorm_smul (c : ℂ) (v : ι → ℂ) : vnorm (c • v) = ‖c‖ * vnorm v := by
  simp only [vnorm_eq, WithLp.toLp_smul, norm_smul]

lemma vnorm_sq (v : ι → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma vnorm_sq_eq_re (v : ι → ℂ) : vnorm v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vnorm_sq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

variable [DecidableEq ι]

lemma vnorm_unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    vnorm (U *ᵥ v) = vnorm v := by
  have hU' : Uᴴ * U = 1 := by
    rw [Matrix.mem_unitaryGroup_iff'] at hU
    exact hU
  have h2 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU', Matrix.vecMul_one]
  have h3 : vnorm (U *ᵥ v) ^ 2 = vnorm v ^ 2 := by rw [vnorm_sq_eq_re, vnorm_sq_eq_re, h2]
  exact (pow_left_inj₀ (vnorm_nonneg _) (vnorm_nonneg _) two_ne_zero).mp h3

end vnorm

/-! ### Telescoping -/

lemma telescope {κ : Type} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ) (v : κ → ℂ) (g : ℕ) :
    (A ^ g - B ^ g) *ᵥ v = ∑ t ∈ Finset.range g, A ^ (g - 1 - t) *ᵥ ((A - B) *ᵥ (B ^ t *ᵥ v)) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ t ∈ Finset.range g, A ^ (g + 1 - 1 - t) *ᵥ ((A - B) *ᵥ (B ^ t *ᵥ v)) =
        A *ᵥ ∑ t ∈ Finset.range g, A ^ (g - 1 - t) *ᵥ ((A - B) *ᵥ (B ^ t *ᵥ v)) := by
      rw [Matrix.mulVec_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have htg : t < g := Finset.mem_range.mp ht
      have e : g + 1 - 1 - t = (g - 1 - t) + 1 := by omega
      rw [e, pow_succ', ← Matrix.mulVec_mulVec]
    rw [h1, ← ih, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mul,
      ← pow_succ']
    abel

/-! ### Unitarity -/

lemma hadamard_unitary : hadamard ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, h2]; norm_num
  have hsum : ∀ f : ZMod 2 → ℂ, ∑ c, f c = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  ext a b
  rw [Matrix.mul_apply, hsum]
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
  · rw [Matrix.one_apply_eq]
    simp (config := {decide := true}) [hadamard, Matrix.star_apply]
    rw [hinv]; norm_num
  · rw [Matrix.one_apply_ne (by decide)]
    simp (config := {decide := true}) [hadamard, Matrix.star_apply]
    ring
  · rw [Matrix.one_apply_ne (by decide)]
    simp (config := {decide := true}) [hadamard, Matrix.star_apply]
    ring
  · rw [Matrix.one_apply_eq]
    simp (config := {decide := true}) [hadamard, Matrix.star_apply]
    have e : (-1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (-1 / ((Real.sqrt 2 : ℝ) : ℂ)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by ring
    rw [e, hinv]; norm_num

lemma piKron_mul {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ]
    (M N : κ → Matrix ι ι ℂ) : piKron M * piKron N = piKron (fun i => M i * N i) := by
  ext x z
  simp only [piKron, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.prod_mul_distrib]

lemma piKron_star {κ ι : Type} [Fintype κ] (M : κ → Matrix ι ι ℂ) :
    star (piKron M) = piKron (fun i => star (M i)) := by
  ext x y
  simp only [piKron, Matrix.star_apply, Matrix.of_apply, RCLike.star_def, map_prod]

lemma piKron_one {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] :
    piKron (fun _ : κ => (1 : Matrix ι ι ℂ)) = 1 := by
  ext x y
  simp only [piKron, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h k => congrFun h k⟩

lemma piKron_unitary {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (M : κ → Matrix ι ι ℂ) (hM : ∀ i, M i ∈ Matrix.unitaryGroup ι ℂ) :
    piKron M ∈ Matrix.unitaryGroup (κ → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', piKron_star, piKron_mul]
  have : (fun i => star (M i) * M i) = fun _ => (1 : Matrix ι ι ℂ) := by
    funext i
    exact (Matrix.mem_unitaryGroup_iff').mp (hM i)
  rw [this, piKron_one]

lemma hadU_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ZMod 2) :
    hadU c ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ := by
  unfold hadU
  apply piKron_unitary
  intro i
  split_ifs
  · exact hadamard_unitary
  · exact Submonoid.one_mem _

/-! ### The search operators -/

section ops

lemma init_unit (k : ℕ) (θ : ℝ) (hN : (2 : ℝ) ^ k * Real.sin θ ^ 2 ≤ 1) :
    star (initVec k θ) ⬝ᵥ initVec k θ = 1 := by
  have hc : (Fintype.card (Fin k → ZMod 2) : ℝ) = 2 ^ k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  unfold initVec
  simp only [dotProduct, Fintype.sum_option, initState, Pi.star_apply, RCLike.star_def,
    Complex.conj_ofReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by rw [hc]; linarith)]
  have hcC : ((Fintype.card (Fin k → ZMod 2) : ℕ) : ℂ) = 2 ^ k := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  push_cast
  simp only [hcC]
  ring

lemma outer_sq {κ : Type} [Fintype κ] (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    outer v v * outer v v = outer v v := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have h : ∑ l, v i * star (v l) * (v l * star (v j)) = v i * (star v ⬝ᵥ v) * star (v j) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h, hv, mul_one]

lemma outer_star {κ : Type} (v : κ → ℂ) : star (outer v v) = outer v v := by
  ext i j
  simp only [outer, Matrix.star_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star]
  ring

lemma refl_unitary {κ : Type} [Fintype κ] [DecidableEq κ] (v : κ → ℂ) (hv : star v ⬝ᵥ v = 1) :
    reflAbout v ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  unfold reflAbout
  have hO := outer_sq v hv
  have hS : star ((2 : ℂ) • outer v v - 1) = (2 : ℂ) • outer v v - 1 := by
    rw [star_sub, star_smul, outer_star, star_one]
    simp
  rw [hS]
  calc ((2 : ℂ) • outer v v - 1) * ((2 : ℂ) • outer v v - 1)
      = (4 : ℂ) • (outer v v * outer v v) - (4 : ℂ) • outer v v + 1 := by
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
          Matrix.mul_one]
        module
    _ = 1 := by rw [hO]; module

lemma tagRefl_unitary {lam k : ℕ} (H : OracleFn (constrSpec lam k)) (i : Fin lam)
    (z : Fin lam → ZMod 2) (b : Fin k → ZMod 2) :
    (1 - (2 : ℂ) • tagProj H i z b) ∈ Matrix.unitaryGroup (Qb (Fin (lam * k))) ℂ := by
  have he : (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ) - (2 : ℂ) • tagProj H i z b =
      Matrix.diagonal fun y => if Hcall H i b y = z then (-1 : ℂ) else 1 := by
    ext p q
    simp only [tagProj, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  rw [he, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- The blocks of `R_{i,z}`. -/
noncomputable def blk {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) :
    SL k → Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ
  | none => 1
  | some b => hadU (enc b) * (1 - (2 : ℂ) • tagProj H i z b) * (hadU (enc b))ᴴ

lemma blk_unitary {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) (α : SL k) :
    blk enc H i z α ∈ Matrix.unitaryGroup (Qb (Fin (lam * k))) ℂ := by
  cases α with
  | none => exact Submonoid.one_mem _
  | some b =>
    show hadU (enc b) * (1 - (2 : ℂ) • tagProj H i z b) * (hadU (enc b))ᴴ ∈ _
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (hadU_unitary _) (tagRefl_unitary H i z b)) ?_
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (hadU_unitary _)

lemma Ractual_eq {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) :
    Ractual enc H i z = Matrix.of fun αy αx =>
      if αy.1 = αx.1 then blk enc H i z αx.1 αy.2 αx.2 else 0 := by
  ext ⟨α, y⟩ ⟨α', y'⟩
  cases α' <;> rfl

lemma Ractual_unitary {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) :
    Ractual enc H i z ∈ Matrix.unitaryGroup (SL k × Qb (Fin (lam * k))) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Ractual_eq]
  ext ⟨α, y⟩ ⟨α', y'⟩
  have hb := (Matrix.mem_unitaryGroup_iff').mp (blk_unitary enc H i z α)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Fintype.sum_prod_type]
  have hinner : ∀ β : SL k, ∑ w, star (if β = α then blk enc H i z α w y else 0) *
      (if β = α' then blk enc H i z α' w y' else 0) =
      if β = α ∧ β = α' then (star (blk enc H i z α) * blk enc H i z α) y y' else 0 := by
    intro β
    by_cases h1 : β = α
    · by_cases h2 : β = α'
      · subst h1; subst h2
        rw [if_pos ⟨rfl, rfl⟩, Matrix.mul_apply]
        simp [Matrix.star_apply]
      · rw [if_neg (fun h => h2 h.2)]
        simp [h2]
    · rw [if_neg (fun h => h1 h.1)]
      simp [h1]
  simp only [hinner, hb]
  by_cases hαα : α = α'
  · subst hαα
    simp only [and_self, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply,
      Prod.mk.injEq, true_and]
  · have h0 : ∀ β : SL k, ¬ (β = α ∧ β = α') := fun β h => hαα (h.1.symm.trans h.2)
    simp only [h0, if_false, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq, hαα,
      false_and]

end ops

/-! ### Grover rotation (Eq. (3)) on the search register -/

section grover

lemma outer_mulVec {κ : Type} [Fintype κ] (u v w : κ → ℂ) :
    outer u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [outer, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma refl_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (v w : κ → ℂ) :
    reflAbout v *ᵥ w = (2 * (star v ⬝ᵥ w)) • v - w := by
  unfold reflAbout
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

lemma mark_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    markRefl s *ᵥ w = w - (2 * (star (ket s) ⬝ᵥ w)) • ket s := by
  unfold markRefl
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec, smul_smul]

lemma ket_dot {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star (ket s) ⬝ᵥ w = w s := by
  simp [ket, dotProduct]

lemma dot_ket {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ) (w : κ → ℂ) :
    star w ⬝ᵥ ket s = star (w s) := by
  simp [ket, dotProduct]

lemma grover (k : ℕ) (s : Fin k → ZMod 2) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hN : (2 : ℝ) ^ k * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    (RInit k θ * Rmark k s) ^ q *ᵥ initVec k θ =
      (Real.sin ((2 * q + 1) * θ) : ℂ) • ket (some s) +
        (Real.cos ((2 * q + 1) * θ) : ℂ) • badVec (Fin k → ZMod 2) θ s := by
  have hc : Real.cos θ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩).ne'
  have hcC : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hc
  unfold RInit Rmark
  set I := initVec k θ with hI
  have hI' : initState (Fin k → ZMod 2) θ = I := rfl
  set S : SL k → ℂ := ket (some s) with hS
  have hII : star I ⬝ᵥ I = 1 := init_unit k θ hN
  have hSI : star S ⬝ᵥ I = (Real.sin θ : ℂ) := by rw [hS, ket_dot]; rfl
  have hIS : star I ⬝ᵥ S = (Real.sin θ : ℂ) := by
    rw [hS, dot_ket]; show (starRingEnd ℂ) ((Real.sin θ : ℂ)) = _; exact Complex.conj_ofReal _
  have hSS : star S ⬝ᵥ S = 1 := by rw [hS, ket_dot]; simp [ket]
  have GI : (reflAbout I * markRefl (some s)) *ᵥ I =
      (1 - 4 * (Real.sin θ : ℂ) ^ 2) • I + (2 * (Real.sin θ : ℂ)) • S := by
    rw [← Matrix.mulVec_mulVec, mark_mulVec, ← hS, hSI, refl_mulVec, dotProduct_sub,
      dotProduct_smul, hII, hIS]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have GS : (reflAbout I * markRefl (some s)) *ᵥ S =
      (-2 * (Real.sin θ : ℂ)) • I + S := by
    rw [← Matrix.mulVec_mulVec, mark_mulVec, ← hS, hSS, refl_mulVec, dotProduct_sub,
      dotProduct_smul, hIS]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  induction q with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    unfold badVec
    rw [hI']
    ext z
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, ← hS]
    field_simp
    ring
  | succ q ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    unfold badVec
    rw [hI', ← hS, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, GI, GS]
    set α : ℝ := (2 * (q : ℝ) + 1) * θ with hα
    have hα' : (2 * ((q + 1 : ℕ) : ℝ) + 1) * θ = α + 2 * θ := by rw [hα]; push_cast; ring
    rw [hα']
    have hcos' : Real.cos (α + 2 * θ) =
        Real.cos α * (1 - 2 * Real.sin θ ^ 2) - 2 * Real.sin θ * Real.cos θ * Real.sin α := by
      rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.cos α) * Real.sin_sq_add_cos_sq θ
    have hsin' : Real.sin (α + 2 * θ) =
        Real.sin α * (1 - 2 * Real.sin θ ^ 2) + 2 * Real.sin θ * Real.cos θ * Real.cos α := by
      rw [Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination (2 * Real.sin α) * Real.sin_sq_add_cos_sq θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hk : Real.cos θ * (Real.cos θ)⁻¹ = 1 := mul_inv_cancel₀ hc
    have E1 : -2 * Real.sin θ * Real.sin α +
        Real.cos α * (Real.cos θ)⁻¹ * (1 - 2 * Real.sin θ ^ 2) =
        Real.cos (α + 2 * θ) * (Real.cos θ)⁻¹ := by
      linear_combination (-(Real.cos θ)⁻¹) * hcos' + (2 * Real.sin θ * Real.sin α) * hk
    have E2 : Real.sin α + Real.cos α * (Real.cos θ)⁻¹ * Real.sin θ =
        Real.sin (α + 2 * θ) - Real.cos (α + 2 * θ) * (Real.cos θ)⁻¹ * Real.sin θ := by
      linear_combination (-1 : ℝ) * hsin' + ((Real.cos θ)⁻¹ * Real.sin θ) * hcos' +
        (2 * Real.sin θ * Real.cos θ * Real.cos α - 2 * Real.sin θ ^ 2 * Real.sin α) * hk +
        (-2 * (Real.cos θ)⁻¹ * Real.sin θ * Real.cos α) * hsc
    have E1c : -2 * (Real.sin θ : ℂ) * (Real.sin α : ℂ) +
        (Real.cos α : ℂ) * (Real.cos θ : ℂ)⁻¹ * (1 - 2 * (Real.sin θ : ℂ) ^ 2) =
        (Real.cos (α + 2 * θ) : ℂ) * (Real.cos θ : ℂ)⁻¹ := by exact_mod_cast E1
    have E2c : (Real.sin α : ℂ) + (Real.cos α : ℂ) * (Real.cos θ : ℂ)⁻¹ * (Real.sin θ : ℂ) =
        (Real.sin (α + 2 * θ) : ℂ) -
          (Real.cos (α + 2 * θ) : ℂ) * (Real.cos θ : ℂ)⁻¹ * (Real.sin θ : ℂ) := by
      exact_mod_cast E2
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (I z) * E1c + (S z) * E2c

/-- The amplitude of the Grover state on a non-marked element. -/
lemma grover_off (k : ℕ) (s b : Fin k → ZMod 2) (hb : b ≠ s) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ1 : θ < Real.pi / 2) (hN : (2 : ℝ) ^ k * Real.sin θ ^ 2 ≤ 1) (q : ℕ) :
    ((RInit k θ * Rmark k s) ^ q *ᵥ initVec k θ) (some b) =
      ((Real.cos ((2 * q + 1) * θ) * (Real.sin θ / Real.cos θ) : ℝ) : ℂ) := by
  rw [grover k s θ hθ0 hθ1 hN q]
  have hne : (some b : SL k) ≠ some s := fun h => hb (Option.some_injective _ h)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, badVec, ket, if_neg hne, mul_zero,
    zero_add, Pi.sub_apply, initState]
  push_cast
  ring

end grover

/-! ### Product vectors and the two iterations -/

section actions

/-- `u ⊗ ψ`. -/
def pv {k m : ℕ} (u : SL k → ℂ) (ψ : Qb (Fin m) → ℂ) : SL k × Qb (Fin m) → ℂ :=
  fun p => u p.1 * ψ p.2

lemma kron_one_pv {k m : ℕ} (A : Matrix (SL k) (SL k) ℂ) (u : SL k → ℂ) (ψ : Qb (Fin m) → ℂ) :
    (A ⊗ₖ (1 : Matrix (Qb (Fin m)) (Qb (Fin m)) ℂ)) *ᵥ pv u ψ = pv (A *ᵥ u) ψ := by
  ext ⟨α, y⟩
  simp only [pv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro β _
  rw [Finset.sum_eq_single y]
  · simp only [if_true]; ring
  · intro w _ hw
    rw [if_neg (Ne.symm hw)]; ring
  · intro h; exact absurd (Finset.mem_univ y) h

lemma Gideal_pow_pv {k m : ℕ} (θ : ℝ) (s : Fin k → ZMod 2) (u : SL k → ℂ)
    (ψ : Qb (Fin m) → ℂ) (t : ℕ) :
    Gideal k m θ s ^ t *ᵥ pv u ψ = pv ((RInit k θ * Rmark k s) ^ t *ᵥ u) ψ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Gideal, kron_one_pv, Matrix.mulVec_mulVec,
      ← pow_succ']

lemma Ractual_pv {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) (u : SL k → ℂ)
    (ψ : Qb (Fin (lam * k)) → ℂ) :
    Ractual enc H i z *ᵥ pv u ψ = fun p => u p.1 * (blk enc H i z p.1 *ᵥ ψ) p.2 := by
  rw [Ractual_eq]
  ext ⟨α, y⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, pv]
  rw [Finset.sum_eq_single α]
  · simp only [if_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  · intro β _ hβ
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg (Ne.symm hβ), zero_mul]
  · intro h; exact absurd (Finset.mem_univ α) h

lemma Rmark_apply {k : ℕ} (s : Fin k → ZMod 2) (u : SL k → ℂ) (α : SL k) :
    (Rmark k s *ᵥ u) α = if α = some s then -u α else u α := by
  unfold Rmark
  rw [mark_mulVec, ket_dot]
  simp only [Pi.sub_apply, Pi.smul_apply, ket, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · ring

lemma diff_eq {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (θ : ℝ) (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2)
    (s : Fin k → ZMod 2) (v : SL k × Qb (Fin (lam * k)) → ℂ) :
    (Gactual enc θ H i z - Gideal k (lam * k) θ s) *ᵥ v =
      (RInit k θ ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) *ᵥ
        (Ractual enc H i z *ᵥ v -
          (Rmark k s ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) *ᵥ v) := by
  have hG : Gideal k (lam * k) θ s =
      (RInit k θ ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) *
        (Rmark k s ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) := by
    rw [Gideal, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hG, Gactual, ← Matrix.mul_sub, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec]

end actions

/-! ### The defect of the actual reflection -/

section defect

variable {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
  (H : OracleFn (constrSpec lam k)) (i : Fin lam)

lemma hadU_left (c : Fin (lam * k) → ZMod 2) : (hadU c)ᴴ * hadU c = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').mp (hadU_unitary c)
  rwa [Matrix.star_eq_conjTranspose] at h

lemma hadU_right (c : Fin (lam * k) → ZMod 2) : hadU c * (hadU c)ᴴ = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff).mp (hadU_unitary c)
  rwa [Matrix.star_eq_conjTranspose] at h

lemma tag_ket (a : Fin k → ZMod 2) (x : Fin (lam * k) → ZMod 2) :
    tagProj H i (Hcall H i a x) a *ᵥ ket x = ket x := by
  ext y
  simp only [tagProj, Matrix.mulVec_diagonal, ket]
  split_ifs with h1 h2 <;> simp_all

lemma blk_marked (a : Fin k → ZMod 2) (x : Fin (lam * k) → ZMod 2) :
    blk enc H i (Hcall H i a x) (some a) *ᵥ token enc a x = -token enc a x := by
  show (hadU (enc a) * (1 - (2 : ℂ) • tagProj H i (Hcall H i a x) a) * (hadU (enc a))ᴴ) *ᵥ
      (hadU (enc a) *ᵥ ket x) = -(hadU (enc a) *ᵥ ket x)
  have h1 : (hadU (enc a))ᴴ *ᵥ (hadU (enc a) *ᵥ ket x) = ket x := by
    rw [Matrix.mulVec_mulVec, hadU_left, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, tag_ket, ← Matrix.mulVec_neg]
  congr 1
  ext y
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma blk_other (z : Fin lam → ZMod 2) (b : Fin k → ZMod 2) (ψ : Qb (Fin (lam * k)) → ℂ) :
    blk enc H i z (some b) *ᵥ ψ =
      ψ - (2 : ℂ) • (hadU (enc b) *ᵥ (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ))) := by
  show (hadU (enc b) * (1 - (2 : ℂ) • tagProj H i z b) * (hadU (enc b))ᴴ) *ᵥ ψ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hadU_right,
    Matrix.one_mulVec]

/-- The defect vector `(R_{i,z} − R_{aᵢ} ⊗ I)(u ⊗ ψ)`. -/
noncomputable def defect (z : Fin lam → ZMod 2) (a : Fin k → ZMod 2) (u : SL k → ℂ)
    (ψ : Qb (Fin (lam * k)) → ℂ) : SL k × Qb (Fin (lam * k)) → ℂ := fun p =>
  match p.1 with
  | none => 0
  | some b => if b = a then 0 else
      u (some b) * (-2 * (hadU (enc b) *ᵥ (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ))) p.2)

lemma defect_eq (a : Fin k → ZMod 2) (x : Fin (lam * k) → ZMod 2) (u : SL k → ℂ) :
    Ractual enc H i (Hcall H i a x) *ᵥ pv u (token enc a x) -
        (Rmark k a ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) *ᵥ
          pv u (token enc a x) = defect enc H i (Hcall H i a x) a u (token enc a x) := by
  rw [Ractual_pv, kron_one_pv]
  ext ⟨α, y⟩
  cases α with
  | none =>
    have hne : (none : SL k) ≠ some a := by simp
    simp only [Pi.sub_apply, pv, Rmark_apply, if_neg hne, defect]
    show u none * ((1 : Matrix _ _ ℂ) *ᵥ token enc a x) y - u none * token enc a x y = 0
    rw [Matrix.one_mulVec]; ring
  | some b =>
    by_cases hb : b = a
    · subst hb
      simp only [Pi.sub_apply, pv, Rmark_apply, defect, blk_marked, Pi.neg_apply, if_true,
        ite_true]
      ring
    · have hne : (some b : SL k) ≠ some a := fun h => hb (Option.some_injective _ h)
      simp only [Pi.sub_apply, pv, Rmark_apply, if_neg hne, defect, if_neg hb, blk_other,
        Pi.smul_apply, smul_eq_mul]
      ring

lemma defect_norm (z : Fin lam → ZMod 2) (a : Fin k → ZMod 2) (u : SL k → ℂ) (c : ℂ)
    (hc : ∀ b, b ≠ a → u (some b) = c) (ψ : Qb (Fin (lam * k)) → ℂ) :
    vnorm (defect enc H i z a u ψ) = 2 * ‖c‖ * Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a),
      vnorm (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ)) ^ 2) := by
  have hsq : vnorm (defect enc H i z a u ψ) ^ 2 = (2 * ‖c‖) ^ 2 *
      ∑ b ∈ Finset.univ.filter (fun b => b ≠ a),
        vnorm (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ)) ^ 2 := by
    rw [vnorm_sq, Fintype.sum_prod_type, Fintype.sum_option]
    simp only [defect, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b = a
    · simp [hb]
    · simp only [hb, if_false, not_false_eq_true, if_true]
      rw [hc b hb]
      have hw : ∑ y, ‖c * (-2 * (hadU (enc b) *ᵥ (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ))) y)‖ ^ 2
          = (2 * ‖c‖) ^ 2 * vnorm (hadU (enc b) *ᵥ (tagProj H i z b *ᵥ ((hadU (enc b))ᴴ *ᵥ ψ))) ^ 2 := by
        rw [vnorm_sq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [norm_mul, norm_mul, norm_neg]
        simp only [Complex.norm_ofNat]
        ring
      rw [hw, vnorm_unitary _ (hadU_unitary _)]
  have h0 : 0 ≤ vnorm (defect enc H i z a u ψ) := vnorm_nonneg _
  rw [← Real.sqrt_sq h0, hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end defect

/-! ### The sum of the Grover amplitudes -/

lemma trig_sum (g : ℕ) :
    ∑ t ∈ Finset.range g, 2 * |Real.cos ((2 * (t : ℝ) + 1) * (Real.pi / (4 * g + 2))) *
      (Real.sin (Real.pi / (4 * g + 2)) / Real.cos (Real.pi / (4 * g + 2)))| ≤ 1 := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp
  set θ := Real.pi / (4 * (g : ℝ) + 2) with hθ
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hpi := Real.pi_pos
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < Real.pi / 2 := by
    rw [hθ, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hterm : ∀ t ∈ Finset.range g, 2 * |Real.cos ((2 * (t : ℝ) + 1) * θ) *
      (Real.sin θ / Real.cos θ)| =
      (Real.sin ((2 * ((t + 1 : ℕ) : ℝ)) * θ) - Real.sin ((2 * (t : ℝ)) * θ)) / Real.cos θ := by
    intro t ht
    have htg : (t : ℝ) + 1 ≤ g := by
      have := Finset.mem_range.mp ht; exact_mod_cast this
    have hpos : 0 < Real.cos ((2 * (t : ℝ) + 1) * θ) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : 0 ≤ (2 * (t : ℝ) + 1) * θ := by positivity
        linarith
      · have h1 : (2 * (t : ℝ) + 1) * θ ≤ (2 * (g : ℝ) - 1) * θ := by
          apply mul_le_mul_of_nonneg_right _ hθ0.le; linarith
        have h2 : (2 * (g : ℝ) - 1) * θ < Real.pi / 2 := by
          rw [hθ, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
    rw [abs_of_pos (mul_pos hpos (div_pos hsin hcos))]
    have hss : Real.sin ((2 * ((t + 1 : ℕ) : ℝ)) * θ) - Real.sin ((2 * (t : ℝ)) * θ) =
        2 * Real.sin θ * Real.cos ((2 * (t : ℝ) + 1) * θ) := by
      rw [Real.sin_sub_sin]
      push_cast
      ring_nf
    rw [hss]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    Finset.sum_range_sub (fun t : ℕ => Real.sin ((2 * (t : ℝ)) * θ))]
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero]
  have h2g : 2 * (g : ℝ) * θ = Real.pi / 2 - θ := by
    rw [hθ]; field_simp; ring
  rw [h2g, Real.sin_pi_div_two_sub, div_self hcos.ne']

/-! ### Inner products -/

section braket

lemma braket_pv {k m : ℕ} (u u' : SL k → ℂ) (ψ ψ' : Qb (Fin m) → ℂ) :
    braket (pv u ψ) (pv u' ψ') = braket u u' * braket ψ ψ' := by
  simp only [braket, dotProduct, pv, Pi.star_apply, Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma braket_unitary {κ : Type} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ)
    (hU : U ∈ Matrix.unitaryGroup κ ℂ) (v w : κ → ℂ) :
    braket (U *ᵥ v) (U *ᵥ w) = braket v w := by
  have hU' : Uᴴ * U = 1 := by
    rw [Matrix.mem_unitaryGroup_iff'] at hU
    exact hU
  unfold braket
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU', Matrix.vecMul_one]

lemma braket_ket {κ : Type} [Fintype κ] [DecidableEq κ] (y : κ) : braket (ket y) (ket y) = 1 := by
  simp [braket, dotProduct, ket]

lemma token_unit {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (a : Fin k → ZMod 2) (x : Fin (lam * k) → ZMod 2) :
    braket (token enc a x) (token enc a x) = 1 := by
  unfold token
  rw [braket_unitary _ (hadU_unitary _), braket_ket]

lemma vnorm_sq_braket {κ : Type} [Fintype κ] (v : κ → ℂ) : vnorm v ^ 2 = (braket v v).re :=
  vnorm_sq_eq_re v

/-- `|⟨t|v⟩|² ≥ 1 − ‖v − t‖²` for unit vectors. -/
lemma amp_bound {κ : Type} [Fintype κ] (t v : κ → ℂ) (ht : braket t t = 1) (hv : braket v v = 1) :
    1 - vnorm (v - t) ^ 2 ≤ ‖braket t v‖ ^ 2 := by
  have hsym : braket v t = (starRingEnd ℂ) (braket t v) := by
    simp only [braket, dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
      Complex.conj_conj]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he : vnorm (v - t) ^ 2 = 2 - 2 * (braket t v).re := by
    rw [vnorm_sq_braket]
    have : braket (v - t) (v - t) = braket v v - braket v t - braket t v + braket t t := by
      simp only [braket, star_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [this, hv, ht, hsym]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.conj_re]
    ring
  have hre : (braket t v).re ^ 2 ≤ ‖braket t v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (braket t v).im]
  rw [he]
  nlinarith [sq_nonneg (1 - (braket t v).re)]

end braket

/-! ### Products of success probabilities -/

lemma prod_ge {ι : Type} (s : Finset ι) (p W : ι → ℝ) (hp0 : ∀ i ∈ s, 0 ≤ p i)
    (hW0 : ∀ i ∈ s, 0 ≤ W i) (hpW : ∀ i ∈ s, 1 - W i ≤ p i) :
    1 - ∑ i ∈ s, W i ≤ ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have ih' := ih (fun i hi => hp0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hW0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hpW i (Finset.mem_insert_of_mem hi))
    have hpj := hp0 j (Finset.mem_insert_self j s)
    have hWj := hW0 j (Finset.mem_insert_self j s)
    have hpWj := hpW j (Finset.mem_insert_self j s)
    have hprod0 : 0 ≤ ∏ i ∈ s, p i := Finset.prod_nonneg fun i hi => hp0 i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, W i := Finset.sum_nonneg fun i hi => hW0 i (Finset.mem_insert_of_mem hi)
    by_cases h1 : 1 - ∑ i ∈ s, W i ≤ 0
    · nlinarith [mul_nonneg hpj hprod0]
    · push_neg at h1
      by_cases h2 : p j ≤ 1
      · nlinarith [mul_le_mul_of_nonneg_left ih' hpj]
      · push_neg at h2
        nlinarith [mul_le_mul_of_nonneg_left ih' hpj]

lemma claim42 (lam T : ℕ)
    (enc : (Fin (kOf T) → ZMod 2) →ₗ[ZMod 2] (Fin (lam * kOf T) → ZMod 2))
    (H : OracleFn (constrSpec lam (kOf T)))
    (a : Fin lam → Fin (kOf T) → ZMod 2) (x : Fin lam → Fin (lam * kOf T) → ZMod 2) (i : Fin lam) :
    vnorm ((Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T -
          Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i) ^ gOf T) *ᵥ
        PhiVec (thetaOf T) (token enc (a i) (x i))) ≤
      Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
        vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
          ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := by
  have hN : (2 : ℝ) ^ kOf T * Real.sin (thetaOf T) ^ 2 ≤ 1 := footnote_5 T
  have hpi := Real.pi_pos
  have hθ0 : 0 < thetaOf T := by unfold thetaOf; positivity
  have hRk : (RInit (kOf T) (thetaOf T) ⊗ₖ
      (1 : Matrix (Qb (Fin (lam * kOf T))) (Qb (Fin (lam * kOf T))) ℂ)) ∈
        Matrix.unitaryGroup (SL (kOf T) × Qb (Fin (lam * kOf T))) ℂ :=
    Matrix.kronecker_mem_unitary (refl_unitary _ (init_unit (kOf T) (thetaOf T) hN))
      (Submonoid.one_mem _)
  have hGu : Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ∈
      Matrix.unitaryGroup (SL (kOf T) × Qb (Fin (lam * kOf T))) ℂ := by
    unfold Gactual
    exact Submonoid.mul_mem _ hRk (Ractual_unitary enc H i _)
  rw [telescope]
  have hterm : ∀ t ∈ Finset.range (gOf T),
      vnorm (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ (gOf T - 1 - t) *ᵥ
        ((Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) -
            Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i)) *ᵥ
          (Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i) ^ t *ᵥ
            PhiVec (thetaOf T) (token enc (a i) (x i))))) =
      2 * |Real.cos ((2 * (t : ℝ) + 1) * thetaOf T) *
        (Real.sin (thetaOf T) / Real.cos (thetaOf T))| *
        Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
          vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
            ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := by
    intro t ht
    have htg : t < gOf T := Finset.mem_range.mp ht
    have hgR : (1 : ℝ) ≤ gOf T := by exact_mod_cast (show 1 ≤ gOf T by omega)
    have hθ1 : thetaOf T < Real.pi / 2 := by
      unfold thetaOf
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [vnorm_unitary _ (pow_mem hGu _)]
    rw [show PhiVec (thetaOf T) (token enc (a i) (x i)) =
        pv (initVec (kOf T) (thetaOf T)) (token enc (a i) (x i)) from rfl,
      Gideal_pow_pv, diff_eq, vnorm_unitary _ hRk, defect_eq]
    rw [defect_norm enc H i _ (a i) _
      ((Real.cos ((2 * (t : ℝ) + 1) * thetaOf T) *
        (Real.sin (thetaOf T) / Real.cos (thetaOf T)) : ℝ) : ℂ)
      (fun b hb => grover_off (kOf T) (a i) b hb (thetaOf T) hθ0 hθ1 hN t)]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have htrig := trig_sum (gOf T)
  calc _ ≤ ∑ t ∈ Finset.range (gOf T),
        vnorm (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ (gOf T - 1 - t) *ᵥ
          ((Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) -
              Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i)) *ᵥ
            (Gideal (kOf T) (lam * kOf T) (thetaOf T) (a i) ^ t *ᵥ
              PhiVec (thetaOf T) (token enc (a i) (x i))))) := vnorm_sum_le _ _
    _ = ∑ t ∈ Finset.range (gOf T), 2 * |Real.cos ((2 * (t : ℝ) + 1) * thetaOf T) *
          (Real.sin (thetaOf T) / Real.cos (thetaOf T))| *
          Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
            vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
              ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := Finset.sum_congr rfl hterm
    _ = (∑ t ∈ Finset.range (gOf T), 2 * |Real.cos ((2 * (t : ℝ) + 1) * thetaOf T) *
          (Real.sin (thetaOf T) / Real.cos (thetaOf T))|) *
          Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
            vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
              ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) := by rw [Finset.sum_mul]
    _ ≤ 1 * Real.sqrt (∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
            vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
              ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2) :=
        mul_le_mul_of_nonneg_right htrig (Real.sqrt_nonneg _)
    _ = _ := one_mul _


/-! ### One register succeeds with probability at least `1 − Wᵢ` -/

lemma ideal_hit (lam T : ℕ) (a : Fin (kOf T) → ZMod 2) (ψ : Qb (Fin (lam * kOf T)) → ℂ)
    (hg : 1 ≤ gOf T) :
    Gideal (kOf T) (lam * kOf T) (thetaOf T) a ^ gOf T *ᵥ PhiVec (thetaOf T) ψ =
      pv (ket (some a)) ψ := by
  have hN : (2 : ℝ) ^ kOf T * Real.sin (thetaOf T) ^ 2 ≤ 1 := footnote_5 T
  have hpi := Real.pi_pos
  have hgR : (1 : ℝ) ≤ gOf T := by exact_mod_cast hg
  have hθ0 : 0 < thetaOf T := by unfold thetaOf; positivity
  have hθ1 : thetaOf T < Real.pi / 2 := by
    unfold thetaOf
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [show PhiVec (thetaOf T) ψ = pv (initVec (kOf T) (thetaOf T)) ψ from rfl, Gideal_pow_pv,
    grover (kOf T) a (thetaOf T) hθ0 hθ1 hN (gOf T)]
  have hang : (2 * (gOf T : ℝ) + 1) * thetaOf T = Real.pi / 2 := by
    unfold thetaOf; field_simp; ring
  rw [hang, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp

lemma reg_bound (lam T : ℕ) (enc : (Fin (kOf T) → ZMod 2) →ₗ[ZMod 2] (Fin (lam * kOf T) → ZMod 2))
    (H : OracleFn (constrSpec lam (kOf T))) (a : Fin lam → Fin (kOf T) → ZMod 2)
    (x : Fin lam → Fin (lam * kOf T) → ZMod 2) (i : Fin lam) :
    1 - ∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
        vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
          ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2 ≤
      ‖braket (pv (ket (some (a i))) (token enc (a i) (x i)))
        (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T *ᵥ
          PhiVec (thetaOf T) (token enc (a i) (x i)))‖ ^ 2 := by
  have hN : (2 : ℝ) ^ kOf T * Real.sin (thetaOf T) ^ 2 ≤ 1 := footnote_5 T
  set W := ∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
        vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
          ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun b _ => by positivity
  have hinit : braket (initVec (kOf T) (thetaOf T)) (initVec (kOf T) (thetaOf T)) = 1 :=
    init_unit (kOf T) (thetaOf T) hN
  rcases Nat.eq_zero_or_pos (gOf T) with hg | hg
  · -- no iteration: the initial state already points to `aᵢ`
    rw [hg, pow_zero, Matrix.one_mulVec,
      show PhiVec (thetaOf T) (token enc (a i) (x i)) =
        pv (initVec (kOf T) (thetaOf T)) (token enc (a i) (x i)) from rfl,
      braket_pv, token_unit, mul_one]
    have hθ : thetaOf T = Real.pi / 2 := by unfold thetaOf; rw [hg]; norm_num
    have h1 : braket (ket (some (a i))) (initVec (kOf T) (thetaOf T)) = 1 := by
      simp only [braket, dotProduct, ket, Pi.star_apply]
      rw [Fintype.sum_option]
      simp [initVec, initState, hθ]
    rw [h1, norm_one]
    linarith
  · have hGu : Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ∈
        Matrix.unitaryGroup (SL (kOf T) × Qb (Fin (lam * kOf T))) ℂ := by
      unfold Gactual
      exact Submonoid.mul_mem _ (Matrix.kronecker_mem_unitary
        (refl_unitary _ (init_unit (kOf T) (thetaOf T) hN)) (Submonoid.one_mem _))
        (Ractual_unitary enc H i _)
    have ht : braket (pv (ket (some (a i))) (token enc (a i) (x i)))
        (pv (ket (some (a i))) (token enc (a i) (x i))) = 1 := by
      rw [braket_pv, braket_ket, token_unit, mul_one]
    have hv : braket (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T *ᵥ
          PhiVec (thetaOf T) (token enc (a i) (x i)))
        (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T *ᵥ
          PhiVec (thetaOf T) (token enc (a i) (x i))) = 1 := by
      rw [braket_unitary _ (pow_mem hGu _),
        show PhiVec (thetaOf T) (token enc (a i) (x i)) =
          pv (initVec (kOf T) (thetaOf T)) (token enc (a i) (x i)) from rfl,
        braket_pv, hinit, token_unit, mul_one]
    have hc := claim42 lam T enc H a x i
    rw [← hW, Matrix.sub_mulVec, ideal_hit lam T (a i) _ hg] at hc
    have hc2 : vnorm (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T *ᵥ
          PhiVec (thetaOf T) (token enc (a i) (x i)) -
          pv (ket (some (a i))) (token enc (a i) (x i))) ^ 2 ≤ W := by
      have h0 := vnorm_nonneg (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T *ᵥ
          PhiVec (thetaOf T) (token enc (a i) (x i)) -
          pv (ket (some (a i))) (token enc (a i) (x i)))
      calc _ ≤ Real.sqrt W ^ 2 := pow_le_pow_left₀ h0 hc 2
        _ = W := Real.sq_sqrt hW0
    have := amp_bound _ _ ht hv
    linarith


/-! ### The success probability of the solver -/

section psolve

variable {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))

/-- The tags `zᵢ = H_i(aᵢ, xᵢ)`. -/
def zH (H : OracleFn (constrSpec lam k)) (a : Fin lam → Fin k → ZMod 2)
    (x : Fin lam → Fin (lam * k) → ZMod 2) : Fin lam → Fin lam → ZMod 2 :=
  fun i => Hcall H i (a i) (x i)

lemma puzzleVec_assemble (H : OracleFn (constrSpec lam k)) (s : ZMod 2)
    (a : Fin lam → Fin k → ZMod 2) (x : Fin lam → Fin (lam * k) → ZMod 2)
    (z : Fin lam → Fin lam → ZMod 2) (β : Fin lam → Qb (Fin (lam * k))) (c : ZMod 2) :
    puzzleVec enc H s a x (pzAssemble z β c) =
      (if z = zH H a x ∧ c = s + Fcall H a x then 1 else 0) *
        ∏ i, token enc (a i) (x i) (β i) := by
  simp only [puzzleVec]
  have h1 : ∀ i, pzTag (pzAssemble z β c) i = z i := fun i => rfl
  have h2 : ∀ i, pzTok (pzAssemble z β c) i = β i := fun i => rfl
  have h3 : pzC (pzAssemble z β c) = c := rfl
  simp only [h1, h2, h3]
  rw [Finset.prod_mul_distrib, Finset.prod_boole]
  by_cases hz : z = zH H a x
  · have hz' : ∀ i, z i = Hcall H i (a i) (x i) := fun i => congrFun hz i
    by_cases hc : c = s + Fcall H a x
    · simp [hc, hz, zH]
    · simp [hz', hc]
  · have hz' : ¬ ∀ i, z i = Hcall H i (a i) (x i) := fun h => hz (funext h)
    simp [hz', hz]

/-- The joint input `|Init⟩^{⊗λ} ⊗ (⊗ᵢ |ψᵢ⟩)`. -/
noncomputable def phiAll (θ : ℝ) (a : Fin lam → Fin k → ZMod 2)
    (x : Fin lam → Fin (lam * k) → ZMod 2) : SolveReg lam k → ℂ :=
  piKet fun i => PhiVec θ (token enc (a i) (x i))

lemma solveStart_puzzle (θ : ℝ) (H : OracleFn (constrSpec lam k)) (s : ZMod 2)
    (z : Fin lam → Fin lam → ZMod 2) (c : ZMod 2) :
    solveStart θ (puzzleState enc H s) z c =
      ((Fintype.card ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) : ℂ)⁻¹) •
        ∑ ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2),
          (if z = zH H ax.1 ax.2 ∧ c = s + Fcall H ax.1 ax.2 then
            outer (phiAll enc θ ax.1 ax.2) (phiAll enc θ ax.1 ax.2) else 0) := by
  ext j j'
  simp only [solveStart, puzzleState, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
    outer, Matrix.vecMulVec_apply, smul_eq_mul, puzzleVec_assemble, Pi.star_apply]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ax _
  by_cases hcond : z = zH H ax.1 ax.2 ∧ c = s + Fcall H ax.1 ax.2
  · simp only [hcond, and_self, if_true, one_mul, star_one]
    simp only [phiAll, piKet, PhiVec, Matrix.vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, map_prod, map_mul, Finset.prod_mul_distrib]
    ring
  · simp only [hcond, if_false, zero_mul, star_zero, mul_zero, Matrix.zero_apply]

lemma braket_conj_outer {κ : Type} [Fintype κ] (o u : κ → ℂ) (S : Matrix κ κ ℂ) :
    braket o ((S * outer u u * Sᴴ) *ᵥ o) =
      ((‖braket o (S *ᵥ u)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : S * outer u u * Sᴴ = outer (S *ᵥ u) (S *ᵥ u) := by
    unfold outer
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  have hs : star (S *ᵥ u) ⬝ᵥ o = (starRingEnd ℂ) (braket o (S *ᵥ u)) := by
    simp only [braket, dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
      Complex.conj_conj]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1, outer_mulVec, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  unfold braket
  rw [dotProduct_smul, smul_eq_mul, hs]
  rfl


lemma braket_piKron {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ]
    (t φ : κ → ι → ℂ) (M : κ → Matrix ι ι ℂ) :
    braket (piKet t) (piKron M *ᵥ piKet φ) = ∏ i, braket (t i) (M i *ᵥ φ i) := by
  have hM : piKron M *ᵥ piKet φ = piKet (fun i => M i *ᵥ φ i) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, piKron, piKet, Matrix.of_apply]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro j' _
    rw [← Finset.prod_mul_distrib]
  rw [hM]
  simp only [braket, dotProduct, piKet, Pi.star_apply, RCLike.star_def, map_prod]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.prod_mul_distrib]

lemma solveOutVec_eq (a : Fin lam → Fin k → ZMod 2) (x : Fin lam → Fin (lam * k) → ZMod 2) :
    solveOutVec enc a x = piKet (fun i => pv (ket (some (a i))) (token enc (a i) (x i))) := by
  funext j
  simp only [solveOutVec, piKet, pv, ket]

lemma sum4_ge {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (F : A → B → C → D → ℝ) (hF : ∀ a b c d, 0 ≤ F a b c d) (e : E → A × B × C × D)
    (he : Function.Injective e) (G : E → ℝ)
    (hG : ∀ y, G y ≤ F (e y).1 (e y).2.1 (e y).2.2.1 (e y).2.2.2) :
    ∑ y, G y ≤ ∑ a, ∑ b, ∑ c, ∑ d, F a b c d := by
  classical
  set F' : A × B × C × D → ℝ := fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2 with hF'
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ p, F' p := by
    simp only [hF', Fintype.sum_prod_type]
  rw [h1]
  calc ∑ y, G y ≤ ∑ y, F' (e y) := Finset.sum_le_sum fun y _ => hG y
    _ = ∑ p ∈ Finset.univ.image e, F' p := by
        rw [Finset.sum_image (fun y _ y' _ h => he h)]
    _ ≤ ∑ p, F' p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => hF _ _ _ _)


lemma inner_term (T : ℕ) (H : OracleFn (constrSpec lam k)) (s : ZMod 2)
    (z : Fin lam → Fin lam → ZMod 2) (c : ZMod 2) (o : SolveReg lam k → ℂ) :
    (braket o ((solveSearch enc T H z * solveStart (thetaOf T) (puzzleState enc H s) z c *
        (solveSearch enc T H z)ᴴ) *ᵥ o)).re =
      ((Fintype.card ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) : ℝ)⁻¹) *
        ∑ ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2),
          (if z = zH H ax.1 ax.2 ∧ c = s + Fcall H ax.1 ax.2 then
            ‖braket o (solveSearch enc T H z *ᵥ phiAll enc (thetaOf T) ax.1 ax.2)‖ ^ 2 else 0) := by
  rw [solveStart_puzzle]
  set S := solveSearch enc T H z
  set κ : ℂ := ((Fintype.card ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) : ℂ)⁻¹)
  have hκ : κ = (((Fintype.card ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp [κ]
  have hexp : (S * (κ • ∑ ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2),
        (if z = zH H ax.1 ax.2 ∧ c = s + Fcall H ax.1 ax.2 then
          outer (phiAll enc (thetaOf T) ax.1 ax.2) (phiAll enc (thetaOf T) ax.1 ax.2) else 0)) * Sᴴ) =
      κ • ∑ ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2),
        (if z = zH H ax.1 ax.2 ∧ c = s + Fcall H ax.1 ax.2 then
          S * outer (phiAll enc (thetaOf T) ax.1 ax.2) (phiAll enc (thetaOf T) ax.1 ax.2) * Sᴴ
          else 0) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro ax _
    split_ifs <;> simp
  rw [hexp, Matrix.smul_mulVec, Matrix.sum_mulVec]
  unfold braket
  rw [dotProduct_smul, dotProduct_sum, smul_eq_mul, hκ, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ax _
  split_ifs with hcond
  · have := braket_conj_outer o (phiAll enc (thetaOf T) ax.1 ax.2) S
    unfold braket at this
    rw [this, Complex.ofReal_re]
  · simp

lemma psolve_ge (T : ℕ) (H : OracleFn (constrSpec lam k)) (s : ZMod 2) :
    ((Fintype.card ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) : ℝ)⁻¹) *
      ∑ ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2),
        ‖braket (solveOutVec enc ax.1 ax.2)
          (solveSearch enc T H (zH H ax.1 ax.2) *ᵥ phiAll enc (thetaOf T) ax.1 ax.2)‖ ^ 2 ≤
      psolveProb enc T H (puzzleState enc H s) s := by
  set κ' : ℝ := ((Fintype.card ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) : ℝ)⁻¹) with hκ'
  have hκ0 : 0 ≤ κ' := by positivity
  set F : (Fin lam → Fin lam → ZMod 2) → ZMod 2 → (Fin lam → Fin k → ZMod 2) →
      (Fin lam → Fin (lam * k) → ZMod 2) → ℝ := fun z c a' x' =>
    if c + Fcall H a' x' = s then κ' *
      ∑ ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2),
        (if z = zH H ax.1 ax.2 ∧ c = s + Fcall H ax.1 ax.2 then
          ‖braket (solveOutVec enc a' x')
            (solveSearch enc T H z *ᵥ phiAll enc (thetaOf T) ax.1 ax.2)‖ ^ 2 else 0) else 0
    with hFdef
  have hF0 : ∀ z c a' x', 0 ≤ F z c a' x' := by
    intro z c a' x'
    simp only [hFdef]
    split_ifs
    · apply mul_nonneg hκ0
      apply Finset.sum_nonneg
      intro ax _
      split_ifs <;> positivity
    · exact le_refl 0
  have hP : psolveProb enc T H (puzzleState enc H s) s = ∑ z, ∑ c, ∑ a', ∑ x', F z c a' x' := by
    unfold psolveProb
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro x' _
    simp only [hFdef]
    split_ifs
    · rw [inner_term]
    · rfl
  rw [hP, Finset.mul_sum]
  apply sum4_ge F hF0 (fun ax => (zH H ax.1 ax.2, s + Fcall H ax.1 ax.2, ax.1, ax.2))
  · intro ax ax' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.2.1 h.2.2.2
  · intro ax
    simp only [hFdef]
    have hcond : s + Fcall H ax.1 ax.2 + Fcall H ax.1 ax.2 = s := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [if_pos hcond]
    apply mul_le_mul_of_nonneg_left _ hκ0
    have hsingle := Finset.single_le_sum (f := fun ax' : (Fin lam → Fin k → ZMod 2) ×
        (Fin lam → Fin (lam * k) → ZMod 2) =>
      (if zH H ax.1 ax.2 = zH H ax'.1 ax'.2 ∧ s + Fcall H ax.1 ax.2 = s + Fcall H ax'.1 ax'.2 then
        ‖braket (solveOutVec enc ax.1 ax.2)
          (solveSearch enc T H (zH H ax.1 ax.2) *ᵥ phiAll enc (thetaOf T) ax'.1 ax'.2)‖ ^ 2
        else 0))
      (fun ax' _ => by split_ifs <;> positivity) (Finset.mem_univ ax)
    simp only [and_self, if_true] at hsingle
    exact hsingle

end psolve


/-! ### Per-oracle bound -/

lemma amp_prod (lam T : ℕ) (enc : (Fin (kOf T) → ZMod 2) →ₗ[ZMod 2] (Fin (lam * kOf T) → ZMod 2))
    (H : OracleFn (constrSpec lam (kOf T))) (a : Fin lam → Fin (kOf T) → ZMod 2)
    (x : Fin lam → Fin (lam * kOf T) → ZMod 2) :
    ‖braket (solveOutVec enc a x) (solveSearch enc T H (zH H a x) *ᵥ phiAll enc (thetaOf T) a x)‖ ^ 2 =
      ∏ i, ‖braket (pv (ket (some (a i))) (token enc (a i) (x i)))
        (Gactual enc (thetaOf T) H i (Hcall H i (a i) (x i)) ^ gOf T *ᵥ
          PhiVec (thetaOf T) (token enc (a i) (x i)))‖ ^ 2 := by
  rw [solveOutVec_eq, solveSearch, phiAll, braket_piKron, norm_prod, Finset.prod_pow]
  rfl

lemma psolve_ge2 (lam T : ℕ) (enc : (Fin (kOf T) → ZMod 2) →ₗ[ZMod 2] (Fin (lam * kOf T) → ZMod 2))
    (H : OracleFn (constrSpec lam (kOf T))) (s : ZMod 2) :
    ((Fintype.card ((Fin lam → Fin (kOf T) → ZMod 2) × (Fin lam → Fin (lam * kOf T) → ZMod 2)) : ℝ)⁻¹) *
      ∑ ax : (Fin lam → Fin (kOf T) → ZMod 2) × (Fin lam → Fin (lam * kOf T) → ZMod 2),
        (1 - ∑ i, ∑ b ∈ Finset.univ.filter (fun b => b ≠ ax.1 i),
          vnorm (tagProj H i (Hcall H i (ax.1 i) (ax.2 i)) b *ᵥ
            ((hadU (enc b))ᴴ *ᵥ token enc (ax.1 i) (ax.2 i))) ^ 2) ≤
      psolveProb enc T H (puzzleState enc H s) s := by
  refine le_trans ?_ (psolve_ge enc T H s)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro ax _
  rw [amp_prod]
  apply prod_ge
  · intro i _; positivity
  · intro i _; exact Finset.sum_nonneg fun b _ => by positivity
  · intro i _; exact reg_bound lam T enc H ax.1 ax.2 i

/-! ### Averages over the random oracle -/

lemma count_eq {S : OracleSpec} (o : S.O) (p q : S.In o → ZMod 2) (hpq : p ≠ q) :
    (∑ H : OracleFn S, (if H o p = H o q then (1 : ℝ) else 0)) *
      (Fintype.card (S.Out o → ZMod 2) : ℝ) = (Fintype.card (OracleFn S) : ℝ) := by
  classical
  -- shifting `H` at `(o, p)` by `d` shows every difference value is equally likely
  have hshift : ∀ d : S.Out o → ZMod 2,
      (∑ H : OracleFn S, (if H o p = H o q + d then (1 : ℝ) else 0)) =
        ∑ H : OracleFn S, (if H o p = H o q then (1 : ℝ) else 0) := by
    intro d
    set D : OracleFn S := Function.update (0 : OracleFn S) o (Function.update 0 p d) with hD
    have hDp : D o p = d := by simp [hD]
    have hDq : D o q = 0 := by
      simp only [hD, Function.update_self]
      rw [Function.update_of_ne (Ne.symm hpq)]
      rfl
    rw [← Equiv.sum_comp (Equiv.addRight D)]
    apply Finset.sum_congr rfl
    intro H _
    simp only [Equiv.coe_addRight, Pi.add_apply, hDp, hDq, add_zero]
    congr 1
    apply propext
    constructor
    · intro h; exact add_right_cancel h
    · intro h; rw [h]
  have htot : ∑ d : S.Out o → ZMod 2,
      (∑ H : OracleFn S, (if H o p = H o q + d then (1 : ℝ) else 0)) =
        (Fintype.card (OracleFn S) : ℝ) := by
    rw [Finset.sum_comm]
    have : ∀ H : OracleFn S, ∑ d : S.Out o → ZMod 2,
        (if H o p = H o q + d then (1 : ℝ) else 0) = 1 := by
      intro H
      have hiff : ∀ d : S.Out o → ZMod 2, (H o p = H o q + d) ↔ (d = H o p - H o q) := by
        intro d
        constructor
        · intro h; rw [h]; abel
        · intro h; rw [h]; abel
      simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← htot]
  simp only [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma tag_norm_sq {lam k : ℕ} (H : OracleFn (constrSpec lam k)) (i : Fin lam)
    (z : Fin lam → ZMod 2) (b : Fin k → ZMod 2) (w : Qb (Fin (lam * k)) → ℂ) :
    vnorm (tagProj H i z b *ᵥ w) ^ 2 = ∑ y, (if Hcall H i b y = z then ‖w y‖ ^ 2 else 0) := by
  rw [vnorm_sq]
  apply Finset.sum_congr rfl
  intro y _
  simp only [tagProj, Matrix.mulVec_diagonal]
  split_ifs <;> simp

lemma avg_W (lam k : ℕ) (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (a : Fin lam → Fin k → ZMod 2) (x : Fin lam → Fin (lam * k) → ZMod 2) (i : Fin lam) :
    ∑ H : OracleFn (constrSpec lam k), ∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
        vnorm (tagProj H i (Hcall H i (a i) (x i)) b *ᵥ
          ((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i))) ^ 2 =
      (Fintype.card (OracleFn (constrSpec lam k)) : ℝ) / 2 ^ lam * ((2 : ℝ) ^ k - 1) := by
  rw [Finset.sum_comm]
  simp only [tag_norm_sq]
  have hcount : ∀ b : Fin k → ZMod 2, b ≠ a i → ∀ y : Qb (Fin (lam * k)),
      ∑ H : OracleFn (constrSpec lam k),
        (if Hcall H i b y = Hcall H i (a i) (x i) then (1 : ℝ) else 0) =
        (Fintype.card (OracleFn (constrSpec lam k)) : ℝ) / 2 ^ lam := by
    intro b hb y
    have hne : (Sum.elim b y : (constrSpec lam k).In (some i) → ZMod 2) ≠ Sum.elim (a i) (x i) := by
      intro h
      apply hb
      funext j
      have := congrFun h (Sum.inl j)
      simpa using this
    have h := count_eq (S := constrSpec lam k) (some i) _ _ hne
    letI hFO : Fintype ((constrSpec lam k).Out (some i)) := (constrSpec lam k).fOut (some i)
    letI hDO : DecidableEq ((constrSpec lam k).Out (some i)) := (constrSpec lam k).dOut (some i)
    rw [Fintype.card_fun, ZMod.card] at h
    have hlam : Fintype.card ((constrSpec lam k).Out (some i)) = lam := Fintype.card_fin lam
    rw [hlam] at h
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h
  have hunit : ∀ b : Fin k → ZMod 2,
      ∑ y, ‖((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i)) y‖ ^ 2 = 1 := by
    intro b
    rw [← vnorm_sq, ← Matrix.star_eq_conjTranspose,
      vnorm_unitary _ (Unitary.star_mem (hadU_unitary _)), vnorm_sq_braket, token_unit,
      Complex.one_re]
  calc ∑ b ∈ Finset.univ.filter (fun b => b ≠ a i), ∑ H : OracleFn (constrSpec lam k),
        ∑ y, (if Hcall H i b y = Hcall H i (a i) (x i) then
          ‖((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i)) y‖ ^ 2 else 0)
      = ∑ b ∈ Finset.univ.filter (fun b => b ≠ a i),
          (Fintype.card (OracleFn (constrSpec lam k)) : ℝ) / 2 ^ lam := by
        apply Finset.sum_congr rfl
        intro b hb
        have hb' : b ≠ a i := (Finset.mem_filter.mp hb).2
        rw [Finset.sum_comm]
        calc ∑ y, ∑ H : OracleFn (constrSpec lam k),
              (if Hcall H i b y = Hcall H i (a i) (x i) then
                ‖((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i)) y‖ ^ 2 else 0)
            = ∑ y, ‖((hadU (enc b))ᴴ *ᵥ token enc (a i) (x i)) y‖ ^ 2 *
                ((Fintype.card (OracleFn (constrSpec lam k)) : ℝ) / 2 ^ lam) := by
              apply Finset.sum_congr rfl
              intro y _
              rw [← hcount b hb' y, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro H _
              split_ifs <;> ring
          _ = _ := by rw [← Finset.sum_mul, hunit, one_mul]
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : ((Finset.univ.filter (fun b : Fin k → ZMod 2 => b ≠ a i)).card : ℝ) =
            2 ^ k - 1 := by
          rw [Finset.filter_ne' Finset.univ (a i), Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          push_cast [this]
          ring
        rw [hc]
        ring


/-! ### Correctness bound -/

lemma part1 (lam T : ℕ) (enc : (Fin (kOf T) → ZMod 2) →ₗ[ZMod 2] (Fin (lam * kOf T) → ZMod 2))
    (s : ZMod 2) :
    1 - (lam : ℝ) * ((2 : ℝ) ^ kOf T - 1) / (2 : ℝ) ^ lam ≤ corrProb enc T s := by
  set NH := (Fintype.card (OracleFn (constrSpec lam (kOf T))) : ℝ) with hNH
  set NA := (Fintype.card ((Fin lam → Fin (kOf T) → ZMod 2) × (Fin lam → Fin (lam * kOf T) → ZMod 2)) : ℝ) with hNA
  have hNH0 : 0 < NH := by rw [hNH]; exact_mod_cast Fintype.card_pos
  have hNA0 : 0 < NA := by rw [hNA]; exact_mod_cast Fintype.card_pos
  set W : OracleFn (constrSpec lam (kOf T)) →
      ((Fin lam → Fin (kOf T) → ZMod 2) × (Fin lam → Fin (lam * kOf T) → ZMod 2)) → Fin lam → ℝ :=
    fun H ax i => ∑ b ∈ Finset.univ.filter (fun b => b ≠ ax.1 i),
      vnorm (tagProj H i (Hcall H i (ax.1 i) (ax.2 i)) b *ᵥ
        ((hadU (enc b))ᴴ *ᵥ token enc (ax.1 i) (ax.2 i))) ^ 2 with hWdef
  have hsumW : ∀ ax i, ∑ H, W H ax i = NH / 2 ^ lam * ((2 : ℝ) ^ kOf T - 1) := by
    intro ax i
    exact avg_W lam (kOf T) enc ax.1 ax.2 i
  unfold corrProb oracleAvg avg
  rw [← hNH, le_div_iff₀ hNH0]
  calc (1 - (lam : ℝ) * ((2 : ℝ) ^ kOf T - 1) / (2 : ℝ) ^ lam) * NH
      = ∑ H : OracleFn (constrSpec lam (kOf T)), NA⁻¹ * ∑ ax, (1 - ∑ i, W H ax i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one]
        rw [show (∑ ax : (Fin lam → Fin (kOf T) → ZMod 2) × (Fin lam → Fin (lam * kOf T) → ZMod 2),
            ∑ H : OracleFn (constrSpec lam (kOf T)), ∑ i, W H ax i) =
            ∑ ax : (Fin lam → Fin (kOf T) → ZMod 2) × (Fin lam → Fin (lam * kOf T) → ZMod 2),
              ∑ i, ∑ H : OracleFn (constrSpec lam (kOf T)), W H ax i by
          apply Finset.sum_congr rfl; intro ax _; rw [Finset.sum_comm]]
        simp only [hsumW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
        rw [← hNH, ← hNA]
        field_simp
    _ ≤ ∑ H : OracleFn (constrSpec lam (kOf T)), psolveProb enc T H (puzzleState enc H s) s := by
        apply Finset.sum_le_sum
        intro H _
        exact psolve_ge2 lam T enc H s

/-! ### Negligibility -/

lemma two_pow_kOf_le (T : ℕ) : (2 : ℝ) ^ kOf T ≤ ((T : ℝ) + 1) ^ 2 := by
  have h1 : 2 ^ kOf T ≤ (T + 1) ^ 2 := by
    have hk : kOf T ≤ 2 * Nat.log 2 (T + 1) := by unfold kOf; omega
    calc 2 ^ kOf T ≤ 2 ^ (2 * Nat.log 2 (T + 1)) := Nat.pow_le_pow_right (by norm_num) hk
      _ = (2 ^ Nat.log 2 (T + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (T + 1) ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
  exact_mod_cast h1

lemma negl_poly (T : ℕ → ℕ) (hT : PolyBounded T) :
    Negligible fun lam => (lam : ℝ) * ((2 : ℝ) ^ kOf (T lam) - 1) / (2 : ℝ) ^ lam := by
  obtain ⟨d, hd⟩ := hT
  refine ⟨fun lam => ?_, fun c hc => ?_⟩
  · have : (1 : ℝ) ≤ 2 ^ kOf (T lam) := one_le_pow₀ (by norm_num)
    have : 0 ≤ (lam : ℝ) * ((2 : ℝ) ^ kOf (T lam) - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    positivity
  · -- the bound `(λ+2)^m λ^n ≤ 2^λ` eventually
    set m := 2 * d + 3 with hm
    obtain ⟨n, hn⟩ : ∃ n : ℕ, c ≤ n := ⟨⌈c⌉₊, Nat.le_ceil c⟩
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt (m + n) (by norm_num : (1 : ℝ) < 2)
    have hev : ∀ᶠ lam : ℕ in Filter.atTop, (lam : ℝ) ^ (m + n) / 2 ^ lam ≤ (2 : ℝ)⁻¹ ^ m := by
      exact (hlim.eventually (ge_mem_nhds (by positivity)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max N 2, fun lam hlam => ?_⟩
    have hlamN : N ≤ lam := le_trans (le_max_left _ _) hlam
    have hlam2 : (2 : ℝ) ≤ lam := by exact_mod_cast le_trans (le_max_right _ _) hlam
    have hlam1 : (1 : ℝ) ≤ lam := by linarith
    have hl0 : (0 : ℝ) < lam := by linarith
    have hb := hN lam hlamN
    -- 2^k ≤ (λ+2)^(2d+2)
    have hTl : ((T lam : ℕ) : ℝ) + 1 ≤ ((lam : ℝ) + 2) ^ (d + 1) := by
      have h1 : ((T lam : ℕ) : ℝ) ≤ ((lam : ℝ) + 2) ^ d := by exact_mod_cast hd lam
      have h2 : (1 : ℝ) ≤ ((lam : ℝ) + 2) ^ d := one_le_pow₀ (by linarith)
      rw [pow_succ]
      nlinarith
    have h2k : (2 : ℝ) ^ kOf (T lam) ≤ ((lam : ℝ) + 2) ^ (2 * d + 2) := by
      calc (2 : ℝ) ^ kOf (T lam) ≤ (((T lam : ℕ) : ℝ) + 1) ^ 2 := two_pow_kOf_le (T lam)
        _ ≤ (((lam : ℝ) + 2) ^ (d + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hTl 2
        _ = ((lam : ℝ) + 2) ^ (2 * d + 2) := by rw [← pow_mul]; ring_nf
    have h2k1 : (1 : ℝ) ≤ 2 ^ kOf (T lam) := one_le_pow₀ (by norm_num)
    have hnum : (lam : ℝ) * ((2 : ℝ) ^ kOf (T lam) - 1) ≤ ((lam : ℝ) + 2) ^ m := by
      have h3 : (lam : ℝ) ≤ (lam : ℝ) + 2 := by linarith
      calc (lam : ℝ) * ((2 : ℝ) ^ kOf (T lam) - 1) ≤ ((lam : ℝ) + 2) * ((lam : ℝ) + 2) ^ (2 * d + 2) := by
            apply mul_le_mul h3 (by linarith) (by linarith) (by linarith)
        _ = ((lam : ℝ) + 2) ^ m := by rw [hm]; ring
    have hsum : ((lam : ℝ) + 2) ^ m ≤ 2 ^ m * (lam : ℝ) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    -- `λ^(-c) ≥ λ^(-n)`
    have hrpow : (lam : ℝ) ^ (-(n : ℝ)) ≤ (lam : ℝ) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
    have hpow_n : (lam : ℝ) ^ (-(n : ℝ)) = ((lam : ℝ) ^ n)⁻¹ := by
      rw [Real.rpow_neg hl0.le, Real.rpow_natCast]
    refine le_trans ?_ hrpow
    rw [hpow_n]
    have h2pos : (0 : ℝ) < 2 ^ lam := by positivity
    rw [div_le_iff₀ h2pos]
    have hb' : (lam : ℝ) ^ (m + n) ≤ (2 : ℝ)⁻¹ ^ m * 2 ^ lam := by
      rwa [div_le_iff₀ h2pos] at hb
    have hln : (0 : ℝ) < (lam : ℝ) ^ n := by positivity
    calc (lam : ℝ) * ((2 : ℝ) ^ kOf (T lam) - 1) ≤ 2 ^ m * (lam : ℝ) ^ m := le_trans hnum hsum
      _ = 2 ^ m * ((lam : ℝ) ^ (m + n)) * ((lam : ℝ) ^ n)⁻¹ := by
          rw [pow_add (lam : ℝ) m n]
          field_simp
      _ ≤ 2 ^ m * ((2 : ℝ)⁻¹ ^ m * 2 ^ lam) * ((lam : ℝ) ^ n)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = ((lam : ℝ) ^ n)⁻¹ * 2 ^ lam := by
          rw [inv_pow]; field_simp

end L41

open L41 in
theorem solution
    (Enc : (lam k : ℕ) → (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (hEnc : ∀ lam k, 1 ≤ lam → IsCodeEncoder (Enc lam k) lam) :
    (∀ (lam T : ℕ) (s : ZMod 2),
      1 - (lam : ℝ) * ((2 : ℝ) ^ kOf T - 1) / (2 : ℝ) ^ lam ≤
        corrProb (Enc lam (kOf T)) T s) ∧
    ∀ T : ℕ → ℕ, PolyBounded T → ∀ s : ZMod 2, ∃ negl : ℕ → ℝ, Negligible negl ∧
      ∀ lam : ℕ, 1 - negl lam ≤ corrProb (Enc lam (kOf (T lam))) (T lam) s := by
  refine ⟨fun lam T s => part1 lam T (Enc lam (kOf T)) s, fun T hT s => ?_⟩
  exact ⟨_, negl_poly T hT, fun lam => part1 lam (T lam) (Enc lam (kOf (T lam))) s⟩

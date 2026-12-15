-- Prove2me | solution 1 for QRepeaterBench.Dephasing.eq_95_flux_meets_coherent_information
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:14:41.377904+00:00
-- url     : https://prove2.me/submissions/4d8e64e2-5098-441f-8651-6ae9af979d6c

import Mathlib
import Definitions.hex_54.hex_ab.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal ComplexOrder ComplexConjugate

noncomputable section

namespace QRepeaterBench.Dephasing

lemma unit_L {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma unit_R {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

def conjAlg {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ where
  toFun M := U * M * Uᴴ
  map_one' := by simp [unit_R hU]
  map_mul' a b := by
    have h2 : U * a * Uᴴ * (U * b * Uᴴ) = U * a * (Uᴴ * U) * b * Uᴴ := by
      simp [Matrix.mul_assoc]
    rw [h2, unit_L hU]; simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, unit_R hU]

lemma spec_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (s : ι → ℝ) (x : ℝ)
    (hx : x ∈ spectrum ℝ (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ)) : ∃ i, s i = x := by
  by_contra hne
  push Not at hne
  refine hx ?_
  show IsUnit (algebraMap ℝ (Matrix ι ι ℂ) x - _)
  have hUu : IsUnit U := ⟨⟨U, Uᴴ, unit_R hU, unit_L hU⟩, rfl⟩
  have hUu' : IsUnit Uᴴ := ⟨⟨Uᴴ, U, unit_L hU, unit_R hU⟩, rfl⟩
  have : algebraMap ℝ (Matrix ι ι ℂ) x - U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i => ((x : ℂ) - (s i : ℂ))) * Uᴴ := by
    have h1 : algebraMap ℝ (Matrix ι ι ℂ) x = U * Matrix.diagonal (fun _ => (x : ℂ)) * Uᴴ := by
      have : Matrix.diagonal (fun _ : ι => (x : ℂ)) = algebraMap ℝ (Matrix ι ι ℂ) x := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Algebra.algebraMap_eq_smul_one]
        · simp [Matrix.diagonal_apply, hij, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
      rw [this, Algebra.algebraMap_eq_smul_one]; simp [unit_R hU]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [this]
  refine (hUu.mul ?_).mul hUu'
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  refine IsUnit.mk0 _ ?_
  intro h0
  apply hne i
  have : (x : ℂ) = (s i : ℂ) := sub_eq_zero.mp h0
  exact_mod_cast this.symm

lemma cfc_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (s : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (s i) : ℂ)) * Uᴴ := by
  set A := U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ with hA
  have hAh : IsSelfAdjoint A := by
    show star A = A
    have : (Matrix.diagonal (fun i => (s i : ℂ)))ᴴ = Matrix.diagonal (fun i => (s i : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
    simp [hA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc, this]
  classical
  let S : Finset ℝ := Finset.univ.image s
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ i, p.eval (s i) = f (s i) := by
    intro i
    have := Lagrange.eval_interpolate_at_node (s := S) (v := id) f Function.injective_id.injOn
      (Finset.mem_image_of_mem s (Finset.mem_univ i))
    simpa [p] using this
  have h1 : cfc f A = cfc (fun x => p.eval x) A := by
    apply cfc_congr
    intro x hx
    obtain ⟨i, hi⟩ := spec_sub U hU s x hx
    subst hi; exact (hp i).symm
  rw [h1, cfc_polynomial p A hAh]
  have h2 : A = conjAlg U hU ((Matrix.diagonalAlgHom ℝ : (ι → ℂ) →ₐ[ℝ] Matrix ι ι ℂ) (fun i => (s i : ℂ))) := by
    simp [conjAlg, hA]
  rw [h2, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]
  have h3 : ∀ j, Polynomial.aeval ((s j : ℝ) : ℂ) p = ((f (s j) : ℝ) : ℂ) := fun j => by
    rw [← hp j]; exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (s j) p
  simp [conjAlg, h3]


lemma psd_col_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (j : ι)
    (hj : M j j = 0) : M *ᵥ (Pi.single j 1) = 0 := by
  rw [← hM.dotProduct_mulVec_zero_iff]
  simp [Matrix.mulVec_single_one, dotProduct, Pi.single_apply, hj]

lemma ker_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef)
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℝ)
    (hsupp : ∀ i, s i = 0 → (Uᴴ * ρ * U) i i = 0) :
    LinearMap.ker (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  set w := Uᴴ *ᵥ v with hw
  have hv' : v = U *ᵥ w := by rw [hw, Matrix.mulVec_mulVec, unit_R hU, Matrix.one_mulVec]
  have hUs : Uᴴ * (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) = Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_L hU, Matrix.one_mul]
  have hD : Matrix.diagonal (fun i => (s i : ℂ)) *ᵥ w = 0 := by
    rw [hw, Matrix.mulVec_mulVec, ← hUs, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hρ' : (Uᴴ * ρ * U).PosSemidef := hρ.conjTranspose_mul_mul_same U
  have h1 : (Uᴴ * ρ * U) *ᵥ w = 0 := by
    have hw' : w = ∑ j, w j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
      ext k; simp [Pi.single_apply]
    rw [hw', Matrix.mulVec_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.mulVec_smul]
    by_cases hwj : w j = 0
    · simp [hwj]
    · have : (s j : ℂ) * w j = 0 := by
        have := congrFun hD j
        simpa [Matrix.mulVec_diagonal] using this
      have hsj : s j = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exact_mod_cast h
        · exact absurd h hwj
      rw [psd_col_zero hρ' j (hsupp j hsj)]; simp
  have h2 : ρ *ᵥ v = U *ᵥ ((Uᴴ * ρ * U) *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unit_R hU, Matrix.one_mul]
    rw [hv', Matrix.mulVec_mulVec]
  rw [h2, h1, Matrix.mulVec_zero]


lemma vn_eq_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) :
    (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re = -Real.log 2 * QAlgorithms.vnEntropy ρ := by
  have h : (fun x : ℝ => x * Real.logb 2 x) = fun x => (Real.log 2)⁻¹ * (x * Real.log x) := by
    funext x; show x * (Real.log x / Real.log 2) = _; ring
  have hl : Real.log 2 ≠ 0 := by positivity
  unfold QAlgorithms.vnEntropy
  have hρ' : IsSelfAdjoint ρ := hρ
  rw [h, cfc_const_mul (Real.log 2)⁻¹ (fun x : ℝ => x * Real.log x) ρ (Real.continuous_mul_log.continuousOn)]
  simp only [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  field_simp


lemma omega_prim (d : ℕ) [NeZero d] : IsPrimitiveRoot (omega d) d :=
  Complex.isPrimitiveRoot_exp d (NeZero.ne d)

lemma omega_norm (d : ℕ) [NeZero d] : ‖omega d‖ = 1 := (omega_prim d).norm'_eq_one (NeZero.ne d)

lemma omega_pow_mul_conj (d : ℕ) [NeZero d] (n : ℕ) : omega d ^ n * (starRingEnd ℂ) (omega d ^ n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, omega_norm]; simp

lemma omega_orth (d : ℕ) [NeZero d] (x y : Fin d) :
    ∑ i : Fin d, (omega d ^ (x : ℕ)) ^ (i : ℕ) * (starRingEnd ℂ) ((omega d ^ (y : ℕ)) ^ (i : ℕ)) =
      if x = y then (d : ℂ) else 0 := by
  set r : ℂ := omega d ^ (x : ℕ) * (starRingEnd ℂ) (omega d ^ (y : ℕ)) with hr
  have h1 : ∀ i : Fin d, (omega d ^ (x : ℕ)) ^ (i : ℕ) * (starRingEnd ℂ) ((omega d ^ (y : ℕ)) ^ (i : ℕ)) = r ^ (i : ℕ) := by
    intro i; rw [hr, mul_pow, map_pow]
  simp_rw [h1]
  have hrd : r ^ d = 1 := by
    rw [hr, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm (x : ℕ), mul_comm (y : ℕ), pow_mul, pow_mul,
      (omega_prim d).pow_eq_one]; simp
  by_cases hxy : x = y
  · subst hxy
    have : r = 1 := omega_pow_mul_conj d x
    simp [this]
  · rw [if_neg hxy]
    have hr1 : r ≠ 1 := by
      intro h
      apply hxy
      have h2 : omega d ^ (x : ℕ) = omega d ^ (y : ℕ) := by
        have := congrArg (· * omega d ^ (y : ℕ)) h
        simp only [hr, one_mul] at this
        calc omega d ^ (x : ℕ) = omega d ^ (x : ℕ) * ((starRingEnd ℂ) (omega d ^ (y : ℕ)) * omega d ^ (y : ℕ)) := by
              rw [mul_comm ((starRingEnd ℂ) _), omega_pow_mul_conj]; simp
          _ = _ := by rw [← mul_assoc]; exact this
      exact Fin.ext ((omega_prim d).pow_inj x.2 y.2 h2)
    rw [Fin.sum_univ_eq_sum_range (fun i => r ^ i) d, geom_sum_eq hr1, hrd]
    simp


/-- coefficient of the Fourier-shift basis -/
def Wm (d : ℕ) [NeZero d] : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun r c => if r.2 = r.1 + c.2 then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * omega d ^ ((c.1 : ℕ) * (r.1 : ℕ)) else 0

lemma Wm_unit_L (d : ℕ) [NeZero d] : (Wm d)ᴴ * Wm d = 1 := by
  ext ⟨m, k⟩ ⟨m', k'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Wm, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hsq : ((Real.sqrt d)⁻¹ : ℝ) * ((Real.sqrt d)⁻¹ : ℝ) = (d : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd.le]
  have inner : ∀ x : Fin d, ∑ x_1 : Fin d, star (if x_1 = x + k then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * omega d ^ ((m : ℕ) * (x : ℕ)) else 0) *
          (if x_1 = x + k' then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * omega d ^ ((m' : ℕ) * (x : ℕ)) else 0)
        = if k = k' then ((d : ℂ)⁻¹) * ((omega d ^ (m' : ℕ)) ^ (x : ℕ) * (starRingEnd ℂ) ((omega d ^ (m : ℕ)) ^ (x : ℕ))) else 0 := by
    intro x
    rw [Finset.sum_eq_single (x + k)]
    · by_cases hk : k = k'
      · subst hk
        simp only [if_true, star_mul', Complex.star_def, Complex.conj_ofReal, ← pow_mul]
        have : ((((Real.sqrt d)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
          have := congrArg (fun z : ℝ => (z : ℂ)) hsq
          simpa using this
        rw [← this]; ring
      · have : ¬ (x + k = x + k') := fun h => hk (add_left_cancel h)
        simp [this, hk]
    · intro b _ hb; simp [hb]
    · simp
  simp_rw [inner]
  by_cases hk : k = k'
  · simp only [hk, if_true, true_and]
    rw [← Finset.mul_sum, omega_orth d m' m]
    by_cases hm : m = m'
    · subst hm; simp
    · have : ¬ (m' = m) := fun h => hm h.symm
      simp [hm, this]
  · simp [hk]


lemma Wm_mem (d : ℕ) [NeZero d] : Wm d ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simpa [Matrix.star_eq_conjTranspose] using Wm_unit_L d

lemma weight_nonneg (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : Fin d) : 0 ≤ weight d p m := by
  unfold weight
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma weight_sum (d : ℕ) [NeZero d] (p : ℝ) : ∑ m : Fin d, weight d p m = 1 := by
  have hd : d = (d - 1) + 1 := by have := NeZero.ne d; omega
  have h := add_pow p (1 - p) (d - 1)
  rw [add_sub_cancel, one_pow] at h
  have h1 : ∑ m : Fin d, weight d p m = ∑ m ∈ Finset.range d, ((d - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (d - 1 - m) :=
    Fin.sum_univ_eq_sum_range (fun m => ((d - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (d - 1 - m)) d
  have hr : Finset.range d = Finset.range (d - 1 + 1) := by rw [← hd]
  rw [h1, hr]
  exact (Finset.sum_congr rfl (fun m _ => by ring)).trans h.symm

lemma krausOp_eq (d : ℕ) [NeZero d] (p : ℝ) (m : Fin d) :
    krausOp d p m = Matrix.diagonal (fun j : Fin d => ((Real.sqrt (weight d p m) : ℝ) : ℂ) * (omega d ^ (j : ℕ)) ^ (m : ℕ)) := by
  unfold krausOp Zop
  rw [Matrix.diagonal_pow]
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply, h]

lemma kraus_entry (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : Fin d) (X : Matrix (Fin d) (Fin d) ℂ) (k l : Fin d) :
    (krausOp d p m * X * (krausOp d p m)ᴴ) k l =
      (weight d p m : ℂ) * ((omega d ^ (k : ℕ)) ^ (m : ℕ) * X k l * (starRingEnd ℂ) ((omega d ^ (l : ℕ)) ^ (m : ℕ))) := by
  rw [krausOp_eq, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hw := weight_nonneg d p hp0 hp1 m
  have : ((Real.sqrt (weight d p m) : ℝ) : ℂ) * ((Real.sqrt (weight d p m) : ℝ) : ℂ) = (weight d p m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw]
  simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← this]; ring

lemma dephasing_apply (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Matrix (Fin d) (Fin d) ℂ) (k l : Fin d) :
    dephasing d p X k l = ∑ m : Fin d, (weight d p m : ℂ) * ((omega d ^ (k : ℕ)) ^ (m : ℕ) * X k l * (starRingEnd ℂ) ((omega d ^ (l : ℕ)) ^ (m : ℕ))) := by
  unfold dephasing QAlgorithms.krausApply
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun m _ => kraus_entry d p hp0 hp1 m X k l

lemma choi_apply (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : Fin d × Fin d) :
    choi d (dephasing d p) a b = if a.1 = a.2 ∧ b.1 = b.2 then
      (d : ℂ)⁻¹ * ∑ m : Fin d, (weight d p m : ℂ) * (omega d ^ ((m : ℕ) * (a.1 : ℕ)) * (starRingEnd ℂ) (omega d ^ ((m : ℕ) * (b.1 : ℕ)))) else 0 := by
  obtain ⟨i, k⟩ := a
  obtain ⟨j, l⟩ := b
  unfold choi QAlgorithms.idTensorSuperop
  simp only [Matrix.of_apply]
  rw [dephasing_apply d p hp0 hp1]
  simp only [QAlgorithms.Papers.Independent.Information100.P54.maximallyEntangledProjector, Matrix.of_apply]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    simp only [if_true, and_self]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (i : ℕ) (m : ℕ), Nat.mul_comm (j : ℕ) (m : ℕ)]
    ring
  · simp [h]


def sP (d : ℕ) [NeZero d] (p : ℝ) : Fin d × Fin d → ℝ := fun c => if c.2 = 0 then weight d p c.1 else 0

def sT (d : ℕ) [NeZero d] : Fin d × Fin d → ℝ := fun c => if c.2 = 0 then (d : ℝ)⁻¹ else 0

lemma Wm_diag_entry (d : ℕ) [NeZero d] (v : Fin d → ℝ) (i k j l : Fin d) :
    (Wm d * Matrix.diagonal (fun c : Fin d × Fin d => (((if c.2 = 0 then v c.1 else 0 : ℝ)) : ℂ)) * (Wm d)ᴴ) (i, k) (j, l) =
      if i = k ∧ j = l then (d : ℂ)⁻¹ * ∑ m : Fin d, (v m : ℂ) * (omega d ^ ((m : ℕ) * (i : ℕ)) * (starRingEnd ℂ) (omega d ^ ((m : ℕ) * (j : ℕ)))) else 0 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hsq : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
    have : ((Real.sqrt d)⁻¹ : ℝ) * ((Real.sqrt d)⁻¹ : ℝ) = (d : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hd.le]
    have := congrArg (fun z : ℝ => (z : ℂ)) this
    simpa using this
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Wm]
  have hm : ∀ m : Fin d, ∑ n : Fin d, (if k = i + n then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * omega d ^ ((m : ℕ) * (i : ℕ)) else 0) *
      (((if n = 0 then v m else 0 : ℝ)) : ℂ) * star (if l = j + n then (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * omega d ^ ((m : ℕ) * (j : ℕ)) else 0)
      = if i = k ∧ j = l then (d : ℂ)⁻¹ * ((v m : ℂ) * (omega d ^ ((m : ℕ) * (i : ℕ)) * (starRingEnd ℂ) (omega d ^ ((m : ℕ) * (j : ℕ))))) else 0 := by
    intro m
    rw [Finset.sum_eq_single 0]
    · by_cases h : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := h
        simp only [add_zero, if_true, and_self, star_mul', Complex.star_def, Complex.conj_ofReal]
        rw [← hsq]; ring
      · rw [if_neg h]
        simp only [add_zero]
        by_cases h1 : k = i
        · have h2 : ¬ l = j := fun h2 => h ⟨h1.symm, h2.symm⟩
          simp [h2]
        · simp [h1]
    · intro n _ hn; simp [hn]
    · simp
  simp_rw [hm]
  by_cases h : i = k ∧ j = l
  · simp only [h, and_self, if_true]
    rw [Finset.mul_sum]
  · simp [h]

lemma choi_eq (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    choi d (dephasing d p) = Wm d * Matrix.diagonal (fun c => ((sP d p c : ℝ) : ℂ)) * (Wm d)ᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [choi_apply d p hp0 hp1]
  have := Wm_diag_entry d (weight d p) i k j l
  simp only [sP] 
  rw [this]


lemma vn_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (s : ι → ℝ) :
    QAlgorithms.vnEntropy (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) = -∑ i, s i * Real.logb 2 (s i) := by
  unfold QAlgorithms.vnEntropy
  rw [cfc_conj U hU s (fun x => x * Real.logb 2 x)]
  have : (U * Matrix.diagonal (fun i => ((s i * Real.logb 2 (s i) : ℝ) : ℂ)) * Uᴴ).trace =
      ∑ i, ((s i * Real.logb 2 (s i) : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unit_L hU, Matrix.one_mul]
    simp [Matrix.trace]
  rw [this]
  simp

lemma vn_choi (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QAlgorithms.vnEntropy (choi d (dephasing d p)) = shannonEntropy (weight d p) := by
  rw [choi_eq d p hp0 hp1, vn_conj _ (Wm_mem d)]
  unfold shannonEntropy sP
  rw [← Finset.sum_neg_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp only [if_true]
    rw [Real.negMulLog, Real.logb]
    ring
  · intro n _ hn; simp [hn]
  · simp


lemma dephasing_single (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin d) :
    dephasing d p (Matrix.single i i (1 : ℂ)) = Matrix.single i i (1 : ℂ) := by
  ext k l
  rw [dephasing_apply d p hp0 hp1]
  by_cases h : i = k ∧ i = l
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Matrix.single_apply, and_self, if_true]
    have : ∀ m : Fin d, (weight d p m : ℂ) * ((omega d ^ (i : ℕ)) ^ (m : ℕ) * 1 * (starRingEnd ℂ) ((omega d ^ (i : ℕ)) ^ (m : ℕ))) = (weight d p m : ℂ) := by
      intro m
      rw [mul_one, ← pow_mul, omega_pow_mul_conj]; simp
    simp_rw [this]
    rw [← Complex.ofReal_sum, weight_sum]; simp
  · simp [Matrix.single_apply, h]

lemma single_density {d : ℕ} (i : Fin d) : QAlgorithms.IsDensityMatrix (Matrix.single i i (1 : ℂ)) := by
  have h : Matrix.single i i (1 : ℂ) = Matrix.diagonal (Pi.single i (1 : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.single_apply, Pi.single_apply, Matrix.diagonal_apply, eq_comm]
    · simp [Matrix.single_apply, Matrix.diagonal_apply, hab]
      intro h1 h2; exact hab (h1.symm.trans h2)
  refine ⟨?_, by simp⟩
  rw [h, Matrix.posSemidef_diagonal_iff]
  intro a
  by_cases ha : a = i
  · subst ha; simp
  · simp [Pi.single_apply, ha]

lemma sigmaTilde_eq (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sigmaTilde d p = Wm d * Matrix.diagonal (fun c => ((sT d c : ℝ) : ℂ)) * (Wm d)ᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have h1 := Wm_diag_entry d (fun _ => (d : ℝ)⁻¹) i k j l
  simp only [sT]
  rw [h1]
  unfold sigmaTilde
  simp only [Matrix.sum_apply, Matrix.smul_apply, dephasing_single d p hp0 hp1, smul_eq_mul]
  have hS : ∑ x : Fin d, (d : ℂ)⁻¹ * (Matrix.kronecker (Matrix.single x x (1 : ℂ)) (Matrix.single x x (1 : ℂ))) (i, k) (j, l)
      = if i = k ∧ j = l ∧ i = j then (d : ℂ)⁻¹ else 0 := by
    by_cases hc : i = k ∧ j = l ∧ i = j
    · obtain ⟨rfl, rfl, rfl⟩ := hc
      rw [Finset.sum_eq_single i]
      · simp [Matrix.kronecker_apply, Matrix.single_apply]
      · intro x _ hx; simp [Matrix.kronecker_apply, Matrix.single_apply, hx]
      · simp
    · rw [if_neg hc]
      apply Finset.sum_eq_zero
      intro x _
      simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.single_apply]
      split_ifs <;> first | (exfalso; apply hc; grind) | simp
  rw [hS]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    have horth := omega_orth d i j
    have : ∑ m : Fin d, (((d : ℝ)⁻¹ : ℝ) : ℂ) * (omega d ^ ((m : ℕ) * (i : ℕ)) * (starRingEnd ℂ) (omega d ^ ((m : ℕ) * (j : ℕ)))) = if i = j then 1 else 0 := by
      rw [← Finset.mul_sum]
      have e : ∀ m : Fin d, omega d ^ ((m : ℕ) * (i : ℕ)) * (starRingEnd ℂ) (omega d ^ ((m : ℕ) * (j : ℕ))) =
          (omega d ^ (i : ℕ)) ^ (m : ℕ) * (starRingEnd ℂ) ((omega d ^ (j : ℕ)) ^ (m : ℕ)) := by
        intro m; rw [← pow_mul, ← pow_mul, Nat.mul_comm (m : ℕ) (i : ℕ), Nat.mul_comm (m : ℕ) (j : ℕ)]
      simp_rw [e]
      rw [horth]
      have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
      by_cases hij : i = j
      · simp [hij, hd]
      · simp [hij]
    rw [this]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2, _⟩
    exact h ⟨h1, h2⟩


lemma density_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (h1 : ∑ i, s i = 1) :
    QAlgorithms.IsDensityMatrix (U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) := by
  constructor
  · have hD : (Matrix.diagonal (fun i => (s i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast hs i
    have := hD.conjTranspose_mul_mul_same Uᴴ
    simpa using this
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unit_L hU, Matrix.one_mul]
    simp [Matrix.trace]
    exact_mod_cast h1

lemma sP_nonneg (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin d × Fin d) : 0 ≤ sP d p c := by
  unfold sP; split_ifs
  · exact weight_nonneg d p hp0 hp1 _
  · exact le_rfl

lemma sP_sum (d : ℕ) [NeZero d] (p : ℝ) : ∑ c : Fin d × Fin d, sP d p c = 1 := by
  unfold sP
  rw [Fintype.sum_prod_type]
  rw [← weight_sum d p]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [hn]
  · simp

lemma sT_nonneg (d : ℕ) [NeZero d] (c : Fin d × Fin d) : 0 ≤ sT d c := by
  unfold sT; split_ifs
  · positivity
  · exact le_rfl

lemma sT_sum (d : ℕ) [NeZero d] : ∑ c : Fin d × Fin d, sT d c = 1 := by
  unfold sT
  rw [Fintype.sum_prod_type]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp [hd]

lemma choi_density (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QAlgorithms.IsDensityMatrix (choi d (dephasing d p)) := by
  rw [choi_eq d p hp0 hp1]
  exact density_conj _ (Wm_mem d) _ (sP_nonneg d p hp0 hp1) (sP_sum d p)

lemma sigmaTilde_density (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QAlgorithms.IsDensityMatrix (sigmaTilde d p) := by
  rw [sigmaTilde_eq d p hp0 hp1]
  exact density_conj _ (Wm_mem d) _ (sT_nonneg d) (sT_sum d)

lemma sigmaTilde_sep (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QAlgorithms.Entanglement.IsSeparableDensity (sigmaTilde d p) := by
  refine ⟨d, fun _ => (d : ℝ)⁻¹, fun j => Matrix.single j j (1 : ℂ), fun j => Matrix.single j j (1 : ℂ), ?_, ?_, ?_, ?_⟩
  · intro j; positivity
  · simp
  · intro j; exact ⟨single_density j, single_density j⟩
  · unfold sigmaTilde
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dephasing_single d p hp0 hp1]
    simp


theorem eq_68_proof {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) (hσ : QAlgorithms.IsDensityMatrix σ) (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℝ) (hσU : σ = U * Matrix.diagonal (fun i => (s i : ℂ)) * Uᴴ) (hsupp : ∀ i, s i = 0 → (Uᴴ * ρ * U) i i = 0) : QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits ρ σ = ENNReal.ofReal (-QAlgorithms.vnEntropy ρ - ∑ i, ((Uᴴ * ρ * U) i i).re * Real.logb 2 (s i)) := by
  unfold QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits
  rw [dif_pos ⟨hρ, hσ⟩]
  unfold QAlgorithms.QuantumLoss.umegakiEntropy
  rw [if_pos (hσU ▸ ker_le ρ hρ.1 U hU s hsupp)]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← ENNReal.ofReal_div_of_pos hl]
  congr 1
  rw [hσU, cfc_conj U hU s Real.log]
  have htr : (ρ * (U * Matrix.diagonal (fun i => ((Real.log (s i) : ℝ) : ℂ)) * Uᴴ)).trace
      = ∑ i, (Uᴴ * ρ * U) i i * ((Real.log (s i) : ℝ) : ℂ) := by
    have : ρ * (U * Matrix.diagonal (fun i => ((Real.log (s i) : ℝ) : ℂ)) * Uᴴ)
        = (ρ * U * Matrix.diagonal (fun i => ((Real.log (s i) : ℝ) : ℂ))) * Uᴴ := by
      simp [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Matrix.trace_sub, Complex.sub_re, vn_eq_cfc ρ hρ.1.isHermitian, htr, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [sub_div, Finset.sum_div]
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl; intro i _; rw [Real.logb]; ring


lemma conj_choi (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Wm d)ᴴ * choi d (dephasing d p) * Wm d = Matrix.diagonal (fun c => ((sP d p c : ℝ) : ℂ)) := by
  rw [choi_eq d p hp0 hp1]
  have h1 := unit_L (Wm_mem d)
  have h2 := unit_R (Wm_mem d)
  calc (Wm d)ᴴ * (Wm d * Matrix.diagonal (fun c => ((sP d p c : ℝ) : ℂ)) * (Wm d)ᴴ) * Wm d
      = ((Wm d)ᴴ * Wm d) * Matrix.diagonal (fun c => ((sP d p c : ℝ) : ℂ)) * ((Wm d)ᴴ * Wm d) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1]; simp

lemma relEnt_choi (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits (choi d (dephasing d p)) (sigmaTilde d p)
      = ENNReal.ofReal (Real.logb 2 (d : ℝ) - shannonEntropy (weight d p)) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hc := conj_choi d p hp0 hp1
  rw [eq_68_proof (choi d (dephasing d p)) (sigmaTilde d p) (choi_density d p hp0 hp1) (sigmaTilde_density d p hp0 hp1)
    (Wm d) (Wm_mem d) (sT d) (sigmaTilde_eq d p hp0 hp1) (by
      intro c hc0
      rw [hc]
      have : c.2 ≠ 0 := by
        intro h; simp [sT, h, hd] at hc0
      simp [sP, this])]
  congr 1
  rw [vn_choi d p hp0 hp1, hc]
  have : ∑ c : Fin d × Fin d, ((Matrix.diagonal (fun c => ((sP d p c : ℝ) : ℂ))) c c).re * Real.logb 2 (sT d c) = - Real.logb 2 (d : ℝ) := by
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re]
    rw [Fintype.sum_prod_type]
    have : ∀ m : Fin d, ∑ n : Fin d, sP d p (m, n) * Real.logb 2 (sT d (m, n)) = weight d p m * (- Real.logb 2 (d : ℝ)) := by
      intro m
      rw [Finset.sum_eq_single 0]
      · simp [sP, sT, Real.logb_inv]
      · intro n _ hn; simp [sP, hn]
      · simp
    simp_rw [this]
    rw [← Finset.sum_mul, weight_sum]; ring
  rw [this]; ring


lemma vn_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) :
    QAlgorithms.vnEntropy (Matrix.diagonal (fun i => (s i : ℂ))) = -∑ i, s i * Real.logb 2 (s i) := by
  have := vn_conj (1 : Matrix ι ι ℂ) (Submonoid.one_mem _) s
  simpa using this

lemma choi_diag_term (d : ℕ) [NeZero d] (p : ℝ) (a b : Fin d) (hab : a = b) :
    (d : ℂ)⁻¹ * ∑ m : Fin d, (weight d p m : ℂ) * (omega d ^ ((m : ℕ) * (a : ℕ)) * (starRingEnd ℂ) (omega d ^ ((m : ℕ) * (b : ℕ)))) = ((d : ℝ)⁻¹ : ℝ) := by
  subst hab
  have : ∀ m : Fin d, (weight d p m : ℂ) * (omega d ^ ((m : ℕ) * (a : ℕ)) * (starRingEnd ℂ) (omega d ^ ((m : ℕ) * (a : ℕ)))) = (weight d p m : ℂ) := by
    intro m; rw [omega_pow_mul_conj]; simp
  simp_rw [this]
  rw [← Complex.ofReal_sum, weight_sum]; simp

lemma traceLeft_choi (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QAlgorithms.traceLeft (choi d (dephasing d p)) = Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) := by
  ext k l
  simp only [QAlgorithms.traceLeft, Matrix.of_apply]
  simp_rw [choi_apply d p hp0 hp1]
  by_cases h : k = l
  · subst h
    rw [Finset.sum_eq_single k]
    · simp only [and_self, if_true]
      rw [choi_diag_term d p k k rfl]; simp
    · intro a _ ha; simp [ha]
    · simp
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro a _
    simp only [ite_eq_right_iff]
    intro ⟨h1, h2⟩
    exact absurd (h1.symm.trans h2) h

lemma traceRight_choi (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QAlgorithms.traceRight (choi d (dephasing d p)) = Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) := by
  ext i j
  simp only [QAlgorithms.traceRight, Matrix.of_apply]
  simp_rw [choi_apply d p hp0 hp1]
  by_cases h : i = j
  · subst h
    rw [Finset.sum_eq_single i]
    · simp only [and_self, if_true]
      rw [choi_diag_term d p i i rfl]; simp
    · intro a _ ha; simp [ha.symm]
    · simp
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro a _
    simp only [ite_eq_right_iff]
    intro ⟨h1, h2⟩
    exact absurd (h1.trans h2.symm) h

lemma vn_scalar (d : ℕ) [NeZero d] :
    QAlgorithms.vnEntropy (Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ))) = Real.logb 2 (d : ℝ) := by
  rw [vn_diag]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp [Real.logb_inv, hd]

lemma coherent_eq (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    coherentInfo d (dephasing d p) = Real.logb 2 (d : ℝ) - shannonEntropy (weight d p) := by
  unfold coherentInfo
  rw [traceLeft_choi d p hp0 hp1, vn_scalar, vn_choi d p hp0 hp1]

lemma reverse_eq (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    reverseCoherentInfo d (dephasing d p) = Real.logb 2 (d : ℝ) - shannonEntropy (weight d p) := by
  unfold reverseCoherentInfo
  rw [traceRight_choi d p hp0 hp1, vn_scalar, vn_choi d p hp0 hp1]

end QRepeaterBench.Dephasing

open QRepeaterBench.Dephasing

lemma flux_le (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    flux d (dephasing d p) ≤ QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits (choi d (dephasing d p)) (sigmaTilde d p) := by
  unfold flux QAlgorithms.Papers.Independent.Information100.P54.relativeEntanglement
  exact sInf_le ⟨sigmaTilde d p, sigmaTilde_sep d p hp0 hp1, rfl⟩

theorem solution (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : coherentInfo d (dephasing d p) = Real.logb 2 (d : ℝ) - shannonEntropy (weight d p) ∧ reverseCoherentInfo d (dephasing d p) = coherentInfo d (dephasing d p) ∧ flux d (dephasing d p) ≤ ENNReal.ofReal (Real.logb 2 (d : ℝ) - shannonEntropy (weight d p)) := by
  refine ⟨coherent_eq d p hp0 hp1, ?_, ?_⟩
  · rw [reverse_eq d p hp0 hp1, coherent_eq d p hp0 hp1]
  · rw [← relEnt_choi d p hp0 hp1]
    exact flux_le d p hp0 hp1

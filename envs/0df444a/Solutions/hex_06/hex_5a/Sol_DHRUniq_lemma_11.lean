-- Prove2me | solution 1 for DHRUniq.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T18:44:34.304794+00:00
-- url     : https://prove2.me/submissions/c58462cb-f576-478f-9ce9-f92c92b2850b

import Mathlib
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional
import Definitions.hex_90.hex_d4.Def_DHRUniq_P0
import Definitions.hex_ca.hex_70.Def_DHRUniq_P1
import Definitions.hex_a1.hex_ec.Def_DHRUniq_P1prime
import Definitions.hex_af.hex_ad.Def_DHRUniq_P2
import Definitions.hex_bd.hex_74.Def_DHRUniq_P4
import Definitions.hex_c8.hex_80.Def_DHRUniq_E0
import Definitions.hex_84.hex_01.Def_DHRUniq_E2
import Definitions.hex_9e.hex_21.Def_DHRUniq_E6prime
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_0a.hex_63.Thm_DHRUniq_lemma_15

open Matrix Kronecker Filter Topology
open scoped ComplexOrder
open ObliviousRSP (pureState)
open WildeQIT (IsDensityOperator)
open DHRUniq

private lemma isUnitVec_sum_star_mul {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    ∑ x, star (v x) * v x = 1 := by
  have h1 : ∀ x : ι, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum]
  rw [hv, Complex.ofReal_one]

private lemma isUnitVec_prod {a b : Type} [Fintype a] [Fintype b] {u : a → ℂ} {v : b → ℂ}
    (hu : IsUnitVec u) (hv : IsUnitVec v) : IsUnitVec (fun z : a × b => u z.1 * v z.2) := by
  unfold IsUnitVec
  rw [Fintype.sum_prod_type]
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  rw [hv]
  simp only [mul_one]
  exact hu

private lemma pureState_trace_of_unit {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    (pureState v).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
  have h1 : ∀ x : ι, v x * star (v x) = star (v x) * v x := fun x => mul_comm _ _
  simp_rw [h1]
  exact isUnitVec_sum_star_mul hv

private lemma pureState_isDensityOperator {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    IsDensityOperator (pureState v) := by
  refine ⟨?_, pureState_trace_of_unit hv⟩
  have h : pureState v = (Matrix.of (fun (_ : Unit) (x : ι) => star (v x)))ᴴ *
      Matrix.of (fun (_ : Unit) (x : ι) => star (v x)) := by
    ext x y
    simp [pureState, Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma spectral_decomp_density {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) :
    ∃ (lam : ι → ℝ) (ψ : ι → ι → ℂ),
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, IsUnitVec (ψ k)) ∧
        ρ = ∑ k, (lam k : ℂ) • pureState (ψ k) := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  refine ⟨hH.eigenvalues, fun k x => U x k, ?_, ?_, ?_, ?_⟩
  · exact hρ.1.eigenvalues_nonneg
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  · intro k
    have hU : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hkk := congr_fun (congr_fun hU k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
    have h1 : ∀ x : ι, star (U x k) * U x k = ((‖U x k‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum] at hkk
    exact_mod_cast hkk
  · have hspec : ρ = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hH.spectral_theorem
    ext x y
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, Matrix.vecMulVec_apply,
      Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

private lemma exists_LQCC_const_prod_any {a b a' b' : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (φA : a' → ℂ) (φB : b' → ℂ) (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
    ∃ Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ,
      IsLQCC Λ ∧ ∀ σ, σ.trace = 1 → Λ σ = pureState (fun z => φA z.1 * φB z.2) := by
  let KA := Fintype.card a
  let KB := Fintype.card b
  let eqA : Fin KA ≃ a := (Fintype.equivFin a).symm
  let eqB : Fin KB ≃ b := (Fintype.equivFin b).symm
  let V : Unit → Fin KA → Matrix a' a ℂ := fun _ i =>
    Matrix.of (fun x y => if y = eqA i then φA x else 0)
  let W : Unit × Fin KA → Fin KB → Matrix b' b ℂ := fun _ j =>
    Matrix.of (fun x y => if y = eqB j then φB x else 0)
  have hV : ∀ h : Unit, ∑ i : Fin KA, (V h i)ᴴ * V h i = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, V]
    have hterm : ∀ i : Fin KA,
        ∑ x : a', star (if y₁ = eqA i then φA x else 0) * (if y₂ = eqA i then φA x else 0) =
          if y₁ = eqA i ∧ y₂ = eqA i then 1 else 0 := by
      intro i
      by_cases h1 : y₁ = eqA i <;> by_cases h2 : y₂ = eqA i
      · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul hφA
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [eqA.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
    by_cases h12 : y₁ = y₂
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  have hW : ∀ h : Unit × Fin KA, ∑ j : Fin KB, (W h j)ᴴ * W h j = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, W]
    have hterm : ∀ j : Fin KB,
        ∑ x : b', star (if y₁ = eqB j then φB x else 0) * (if y₂ = eqB j then φB x else 0) =
          if y₁ = eqB j ∧ y₂ = eqB j then 1 else 0 := by
      intro j
      by_cases h1 : y₁ = eqB j <;> by_cases h2 : y₂ = eqB j
      · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul hφB
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [eqB.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
    by_cases h12 : y₁ = y₂
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  let K : (Unit × Fin KA) × Fin KB → Matrix (a' × b') (a × b) ℂ :=
    fun t => ((1 : Matrix a' a' ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
  have hFam : LQCCFamily a b 1 a' b' ((Unit × Fin KA) × Fin KB) K :=
    LQCCFamily.round LQCCFamily.start KA KB V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin KA) × Fin KB, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  have hK_entry : ∀ (t : (Unit × Fin KA) × Fin KB) (x : a' × b') (y : a × b),
      K t x y = if y = (eqA t.1.2, eqB t.2) then φA x.1 * φB x.2 else 0 := by
    intro t x y
    simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, V, W, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    by_cases h1 : y.1 = eqA t.1.2 <;> by_cases h2 : y.2 = eqB t.2 <;>
      simp [Prod.ext_iff, h1, h2, mul_comm]
  intro σ hσ_tr
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pureState, Matrix.vecMulVec_apply, Pi.star_apply, hK_entry]
  have hterm : ∀ t : (Unit × Fin KA) × Fin KB,
      ∑ z₂ : a × b,
        (∑ z₁ : a × b, (if z₁ = (eqA t.1.2, eqB t.2) then φA x.1 * φB x.2 else 0) * σ z₁ z₂) *
          star (if z₂ = (eqA t.1.2, eqB t.2) then φA y.1 * φB y.2 else 0) =
        σ (eqA t.1.2, eqB t.2) (eqA t.1.2, eqB t.2) *
          ((φA x.1 * φB x.2) * star (φA y.1 * φB y.2)) := by
    intro t
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hstar : ∀ z₂ : a × b,
        star (if z₂ = (eqA t.1.2, eqB t.2) then φA y.1 * φB y.2 else 0) =
          if z₂ = (eqA t.1.2, eqB t.2) then star (φA y.1 * φB y.2) else 0 := by
      intro z₂; split_ifs <;> simp
    simp_rw [hstar]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have htr : ∑ t : (Unit × Fin KA) × Fin KB, σ (eqA t.1.2, eqB t.2) (eqA t.1.2, eqB t.2) = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    have h1 : ∀ i : Fin KA,
        ∑ j : Fin KB, σ (eqA i, eqB j) (eqA i, eqB j) = ∑ y0 : b, σ (eqA i, y0) (eqA i, y0) :=
      fun i => eqB.sum_comp (fun y0 => σ (eqA i, y0) (eqA i, y0))
    simp_rw [h1]
    rw [eqA.sum_comp (fun x0 => ∑ y0 : b, σ (x0, y0) (x0, y0))]
    have hprod : ∑ x0 : a, ∑ y0 : b, σ (x0, y0) (x0, y0) = ∑ z : a × b, σ z z :=
      (Fintype.sum_prod_type (fun z : a × b => σ z z)).symm
    rw [hprod]
    simpa [Matrix.trace, Matrix.diag] using hσ_tr
  rw [htr, one_mul]

private lemma quad_form_pureState {ι : Type} [Fintype ι] (ξ w : ι → ℂ) :
    (star w ⬝ᵥ (pureState ξ *ᵥ w)).re = ‖∑ z, star (ξ z) * w z‖ ^ 2 := by
  have h : star w ⬝ᵥ (pureState ξ *ᵥ w) =
      star (∑ z, star (ξ z) * w z) * (∑ z, star (ξ z) * w z) := by
    simp only [dotProduct, Matrix.mulVec, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    conv_rhs => rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    simp only [star_mul', star_star]
    ring
  rw [h, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma pureState_prod_eq_kronecker {a b : Type} (u : a → ℂ) (v : b → ℂ) :
    pureState (fun z : a × b => u z.1 * v z.2) = pureState u ⊗ₖ pureState v := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp only [pureState, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply, Pi.star_apply,
    star_mul']
  ring

private lemma pureState_prod_isSeparable {a b : Type} [Fintype a] [Fintype b]
    (u : a → ℂ) (v : b → ℂ) (hu : IsUnitVec u) (hv : IsUnitVec v) :
    IsSeparable (pureState (fun z : a × b => u z.1 * v z.2)) := by
  refine ⟨pureState_isDensityOperator (isUnitVec_prod hu hv),
    Unit, inferInstance, fun _ => 1, fun _ => pureState u, fun _ => pureState v,
    fun _ => zero_lt_one, fun _ => pureState_isDensityOperator hu,
    fun _ => pureState_isDensityOperator hv, ?_⟩
  rw [pureState_prod_eq_kronecker]
  simp [hasSum_unique]

private lemma quad_form_kronecker_density {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρA : Matrix a a ℂ} {ρB : Matrix b b ℂ}
    (hA : IsDensityOperator ρA) (hB : IsDensityOperator ρB) (w : a × b → ℂ) :
    0 ≤ (star w ⬝ᵥ ((ρA ⊗ₖ ρB) *ᵥ w)).re := by
  rcases spectral_decomp_density hA with ⟨α, u, hα_nn, _, _, hA_eq⟩
  rcases spectral_decomp_density hB with ⟨β, v, hβ_nn, _, _, hB_eq⟩
  have hkron : ρA ⊗ₖ ρB = ∑ x : a, ∑ y : b, ((α x * β y : ℝ) : ℂ) •
      pureState (fun z : a × b => u x z.1 * v y z.2) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    rw [hA_eq, hB_eq]
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pureState, Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [star_mul']
    ring
  rw [hkron]
  have hlin : (star w ⬝ᵥ ((∑ x : a, ∑ y : b, ((α x * β y : ℝ) : ℂ) •
      pureState (fun z : a × b => u x z.1 * v y z.2)) *ᵥ w)).re =
      ∑ x : a, ∑ y : b, (α x * β y) * ‖∑ z, star (u x z.1 * v y z.2) * w z‖ ^ 2 := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, quad_form_pureState]
  rw [hlin]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hα_nn x) (hβ_nn y)) (sq_nonneg _)

private lemma pureState_separable_eq_prod {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ψ : a × b → ℂ} (hψ : IsUnitVec ψ)
    (hsep : IsSeparable (pureState ψ)) :
    ∃ (u : a → ℂ) (v : b → ℂ),
      IsUnitVec u ∧ IsUnitVec v ∧ pureState ψ = pureState (fun z => u z.1 * v z.2) := by
  rcases hsep with ⟨_, ι, _, r, ρA, ρB, hr_pos, hρA, hρB, hsum⟩
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : pureState ψ = 0 := by
      have hz : (fun i : ι => (r i : ℂ) • (ρA i ⊗ₖ ρB i)) = 0 := funext fun i => h.elim i
      rw [hz] at hsum
      exact hsum.unique hasSum_zero
    have htr := pureState_trace_of_unit hψ
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  obtain ⟨i₀⟩ := hne
  rcases spectral_decomp_density (hρA i₀) with ⟨α, u, hα_nn, hα_sum, hu_unit, hA_eq⟩
  rcases spectral_decomp_density (hρB i₀) with ⟨β, v, hβ_nn, hβ_sum, hv_unit, hB_eq⟩
  have hx₀ : ∃ x₀ : a, 0 < α x₀ := by
    by_contra hall
    push Not at hall
    have : ∑ x : a, α x ≤ 0 := Finset.sum_nonpos fun x _ => hall x
    linarith
  have hy₀ : ∃ y₀ : b, 0 < β y₀ := by
    by_contra hall
    push Not at hall
    have : ∑ y : b, β y ≤ 0 := Finset.sum_nonpos fun y _ => hall y
    linarith
  rcases hx₀ with ⟨x₀, hα0⟩
  rcases hy₀ with ⟨y₀, hβ0⟩
  let φ : a × b → ℂ := fun z => u x₀ z.1 * v y₀ z.2
  have hφ_unit : IsUnitVec φ := isUnitVec_prod (hu_unit x₀) (hv_unit y₀)
  let c : ℂ := ∑ z, star (ψ z) * φ z
  let w : a × b → ℂ := fun z => φ z - c * ψ z
  have hψw : ∑ z, star (ψ z) * w z = 0 := by
    have h1 : ∀ z, star (ψ z) * w z = star (ψ z) * φ z - c * (star (ψ z) * ψ z) := by
      intro z; simp only [w]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, isUnitVec_sum_star_mul hψ, mul_one, c,
      sub_self]
  let L : Matrix (a × b) (a × b) ℂ →L[ℝ] ℝ :=
    { toFun := fun M => (star w ⬝ᵥ (M *ᵥ w)).re
      map_add' := fun M N => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun t M => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsmul : (t • M) *ᵥ w = (t : ℂ) • (M *ᵥ w) := by
          ext z
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
            Complex.real_smul, Finset.mul_sum, mul_assoc]
        rw [hsmul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      cont := by
        apply Complex.continuous_re.comp
        simp only [dotProduct, Matrix.mulVec]
        refine continuous_finsetSum _ fun z₁ _ => continuous_const.mul ?_
        refine continuous_finsetSum _ fun z₂ _ => ?_
        have hentry : Continuous (fun M : Matrix (a × b) (a × b) ℂ => M z₁ z₂) :=
          (continuous_apply z₂).comp (continuous_apply z₁)
        exact hentry.mul continuous_const }
  have hsum_L : HasSum (fun i => L ((r i : ℂ) • (ρA i ⊗ₖ ρB i))) (L (pureState ψ)) :=
    hsum.map L L.continuous
  have hL_pure : L (pureState ψ) = 0 := by
    change (star w ⬝ᵥ (pureState ψ *ᵥ w)).re = 0
    rw [quad_form_pureState, hψw, norm_zero, zero_pow two_ne_zero]
  rw [hL_pure] at hsum_L
  have hL_term : ∀ i, L ((r i : ℂ) • (ρA i ⊗ₖ ρB i)) =
      r i * (star w ⬝ᵥ ((ρA i ⊗ₖ ρB i) *ᵥ w)).re := by
    intro i
    change L ((r i) • (ρA i ⊗ₖ ρB i)) = _
    rw [map_smul, smul_eq_mul]
    rfl
  simp_rw [hL_term] at hsum_L
  have hnn : ∀ i, 0 ≤ r i * (star w ⬝ᵥ ((ρA i ⊗ₖ ρB i) *ᵥ w)).re := fun i =>
    mul_nonneg (le_of_lt (hr_pos i)) (quad_form_kronecker_density (hρA i) (hρB i) w)
  have hle0 : r i₀ * (star w ⬝ᵥ ((ρA i₀ ⊗ₖ ρB i₀) *ᵥ w)).re ≤ 0 :=
    le_hasSum hsum_L i₀ (fun j _ => hnn j)
  have hq0 : (star w ⬝ᵥ ((ρA i₀ ⊗ₖ ρB i₀) *ᵥ w)).re = 0 := by
    have hge := quad_form_kronecker_density (hρA i₀) (hρB i₀) w
    have : r i₀ * (star w ⬝ᵥ ((ρA i₀ ⊗ₖ ρB i₀) *ᵥ w)).re = 0 :=
      le_antisymm hle0 (hnn i₀)
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (hr_pos i₀))
  have hkron_eq : (star w ⬝ᵥ ((ρA i₀ ⊗ₖ ρB i₀) *ᵥ w)).re =
      ∑ x : a, ∑ y : b, (α x * β y) * ‖∑ z, star (u x z.1 * v y z.2) * w z‖ ^ 2 := by
    have hkron : ρA i₀ ⊗ₖ ρB i₀ = ∑ x : a, ∑ y : b, ((α x * β y : ℝ) : ℂ) •
        pureState (fun z : a × b => u x z.1 * v y z.2) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      rw [hA_eq, hB_eq]
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        pureState, Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [star_mul']
      ring
    rw [hkron]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, quad_form_pureState]
  rw [hkron_eq] at hq0
  have hterm_le : (α x₀ * β y₀) * ‖∑ z, star (φ z) * w z‖ ^ 2 ≤ 0 := by
    have h1 : (α x₀ * β y₀) * ‖∑ z, star (φ z) * w z‖ ^ 2 ≤
        ∑ y : b, (α x₀ * β y) * ‖∑ z, star (u x₀ z.1 * v y z.2) * w z‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun y : b => (α x₀ * β y) * ‖∑ z, star (u x₀ z.1 * v y z.2) * w z‖ ^ 2)
        (fun y _ => mul_nonneg (mul_nonneg (hα_nn x₀) (hβ_nn y)) (sq_nonneg _))
        (Finset.mem_univ y₀)
    have h2 : ∑ y : b, (α x₀ * β y) * ‖∑ z, star (u x₀ z.1 * v y z.2) * w z‖ ^ 2 ≤
        ∑ x : a, ∑ y : b, (α x * β y) * ‖∑ z, star (u x z.1 * v y z.2) * w z‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun x : a => ∑ y : b, (α x * β y) * ‖∑ z, star (u x z.1 * v y z.2) * w z‖ ^ 2)
        (fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hα_nn x) (hβ_nn y)) (sq_nonneg _))
        (Finset.mem_univ x₀)
    linarith
  have hφw : ∑ z, star (φ z) * w z = 0 := by
    have hsq0 : ‖∑ z, star (φ z) * w z‖ ^ 2 = 0 := by
      have hpos : 0 < α x₀ * β y₀ := mul_pos hα0 hβ0
      nlinarith [sq_nonneg ‖∑ z, star (φ z) * w z‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hww : ∑ z, ‖w z‖ ^ 2 = 0 := by
    have hsum_w : ∑ z, star (w z) * w z = 0 := by
      have h1 : ∀ z, star (w z) * w z = star (φ z) * w z - star c * (star (ψ z) * w z) := by
        intro z; simp only [w, star_sub, star_mul']; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hφw, hψw, mul_zero, sub_zero]
    have h2 : ∀ z, star (w z) * w z = ((‖w z‖ ^ 2 : ℝ) : ℂ) := by
      intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h2, ← Complex.ofReal_sum] at hsum_w
    exact_mod_cast hsum_w
  have hw0 : ∀ z, w z = 0 := fun z => by
    have hle : ‖w z‖ ^ 2 ≤ 0 := by
      calc ‖w z‖ ^ 2 ≤ ∑ z', ‖w z'‖ ^ 2 :=
            Finset.single_le_sum (f := fun z' => ‖w z'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
        _ = 0 := hww
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hφ_eq : ∀ z, φ z = c * ψ z := fun z => sub_eq_zero.mp (hw0 z)
  have hc_norm : c * star c = 1 := by
    have h1 : ∑ z, star (φ z) * φ z = (c * star c) * ∑ z, star (ψ z) * ψ z := by
      simp_rw [hφ_eq, star_mul']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [isUnitVec_sum_star_mul hφ_unit, isUnitVec_sum_star_mul hψ, mul_one] at h1
    exact h1.symm
  refine ⟨u x₀, v y₀, hu_unit x₀, hv_unit y₀, ?_⟩
  ext z₁ z₂
  simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply]
  change ψ z₁ * star (ψ z₂) = φ z₁ * star (φ z₂)
  rw [hφ_eq z₁, hφ_eq z₂, star_mul']
  calc ψ z₁ * star (ψ z₂)
    _ = 1 * (ψ z₁ * star (ψ z₂)) := (one_mul _).symm
    _ = (c * star c) * (ψ z₁ * star (ψ z₂)) := by rw [hc_norm]
    _ = c * ψ z₁ * (star c * star (ψ z₂)) := by ring

private lemma proof_P0 (E : BipartiteFunctional) (h2 : P2 E) (h4 : P4 E) : P0 E := by
  intro a b _ _ _ _ ψ hψ hsep
  rcases pureState_separable_eq_prod hψ hsep with ⟨u, v, hu, hv, hψ_eq⟩
  let u2 : (Fin 2 → a) → ℂ := fun x => u (x 0) * u (x 1)
  let v2 : (Fin 2 → b) → ℂ := fun y => v (y 0) * v (y 1)
  have hu2 : IsUnitVec u2 := by
    unfold IsUnitVec u2
    let heqv : (Fin 2 → a) ≃ a × a :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun f => by ext i; fin_cases i <;> simp
        right_inv := fun p => by simp }
    rw [← heqv.symm.sum_comp]
    have hsimp : ∀ p : a × a, ‖u (heqv.symm p 0) * u (heqv.symm p 1)‖ ^ 2 =
        ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 := fun p => by
      simp [heqv, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [hsimp, ← Finset.mul_sum]
    rw [hu]; simp only [mul_one]; exact hu
  have hv2 : IsUnitVec v2 := by
    unfold IsUnitVec v2
    let heqv : (Fin 2 → b) ≃ b × b :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun f => by ext i; fin_cases i <;> simp
        right_inv := fun p => by simp }
    rw [← heqv.symm.sum_comp]
    have hsimp : ∀ p : b × b, ‖v (heqv.symm p 0) * v (heqv.symm p 1)‖ ^ 2 =
        ‖v p.1‖ ^ 2 * ‖v p.2‖ ^ 2 := fun p => by
      simp [heqv, mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [hsimp, ← Finset.mul_sum]
    rw [hv]; simp only [mul_one]; exact hv
  have hpeq : pureState (WildeQIT.EntManip.tensorPowVec ψ 2) =
      pureState (fun z : (Fin 2 → a) × (Fin 2 → b) => u2 z.1 * v2 z.2) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      WildeQIT.EntManip.tensorPowVec, Fin.prod_univ_two, u2, v2, star_mul']
    have h0 := congr_fun (congr_fun hψ_eq (x₁ 0, y₁ 0)) (x₂ 0, y₂ 0)
    have h1 := congr_fun (congr_fun hψ_eq (x₁ 1, y₁ 1)) (x₂ 1, y₂ 1)
    simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply, star_mul'] at h0 h1
    calc ψ (x₁ 0, y₁ 0) * ψ (x₁ 1, y₁ 1) * (star (ψ (x₂ 0, y₂ 0)) * star (ψ (x₂ 1, y₂ 1)))
      _ = (ψ (x₁ 0, y₁ 0) * star (ψ (x₂ 0, y₂ 0))) *
            (ψ (x₁ 1, y₁ 1) * star (ψ (x₂ 1, y₂ 1))) := by ring
      _ = (u (x₁ 0) * v (y₁ 0) * (star (u (x₂ 0)) * star (v (y₂ 0)))) *
            (u (x₁ 1) * v (y₁ 1) * (star (u (x₂ 1)) * star (v (y₂ 1)))) := by rw [h0, h1]
      _ = u (x₁ 0) * u (x₁ 1) * (v (y₁ 0) * v (y₁ 1)) *
            (star (u (x₂ 0)) * star (u (x₂ 1)) * (star (v (y₂ 0)) * star (v (y₂ 1)))) := by ring
  have hpow_unit : IsUnitVec (WildeQIT.EntManip.tensorPowVec ψ 2) := by
    have htr : (pureState (WildeQIT.EntManip.tensorPowVec ψ 2)).trace = 1 := by
      rw [hpeq]
      exact pureState_trace_of_unit (isUnitVec_prod hu2 hv2)
    unfold IsUnitVec
    simp only [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply, Pi.star_apply] at htr
    have h1 : ∀ z : (Fin 2 → a) × (Fin 2 → b),
        WildeQIT.EntManip.tensorPowVec ψ 2 z * star (WildeQIT.EntManip.tensorPowVec ψ 2 z) =
          ((‖WildeQIT.EntManip.tensorPowVec ψ 2 z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum] at htr
    exact_mod_cast htr
  rcases exists_LQCC_const_prod_any (a := a) (b := b) u2 v2 hu2 hv2 with ⟨Λ₁, hΛ₁, hΛ₁_eq⟩
  rcases exists_LQCC_const_prod_any (a := Fin 2 → a) (b := Fin 2 → b) u v hu hv with
    ⟨Λ₂, hΛ₂, hΛ₂_eq⟩
  have hle1 : E (pureState (WildeQIT.EntManip.tensorPowVec ψ 2)) ≤ E (pureState ψ) :=
    h2 Λ₁ ψ (WildeQIT.EntManip.tensorPowVec ψ 2) hΛ₁ hψ hpow_unit
      ((hΛ₁_eq (pureState ψ) (pureState_trace_of_unit hψ)).trans hpeq.symm)
  have hle2 : E (pureState ψ) ≤ E (pureState (WildeQIT.EntManip.tensorPowVec ψ 2)) :=
    h2 Λ₂ (WildeQIT.EntManip.tensorPowVec ψ 2) ψ hΛ₂ hpow_unit hψ
      ((hΛ₂_eq (pureState (WildeQIT.EntManip.tensorPowVec ψ 2))
        (pureState_trace_of_unit hpow_unit)).trans hψ_eq.symm)
  have heq : E (pureState (WildeQIT.EntManip.tensorPowVec ψ 2)) = E (pureState ψ) :=
    le_antisymm hle1 hle2
  have hadd := h4 ψ 2 (by norm_num) hψ
  rw [heq] at hadd
  norm_num at hadd
  linarith

private lemma psiPlus_isMaxEntRep {d : ℕ} (hd : 0 < d) : IsMaxEntRep d (psiPlus d) := by
  refine ⟨hd, fun i x => if x = i then 1 else 0, fun i y => if y = i then 1 else 0,
    fun _ => by positivity, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro x y
    simp only [psiPlus, mul_ite, mul_one, mul_zero, one_div, Real.sqrt_inv]
    by_cases h : x = y
    · subst h; simp
    · simp [h]

private lemma isMaxEntRep_isUnitVec {a b : Type} [Fintype a] [Fintype b] {d : ℕ} {ψ : a × b → ℂ}
    (hψ : IsMaxEntRep d ψ) : IsUnitVec ψ := by
  rcases hψ with ⟨hd, e, f, _, he, hf, hψ_eq⟩
  have hsum : ∑ z : a × b, star (ψ z) * ψ z = 1 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x y, star (ψ (x, y)) * ψ (x, y) =
        ∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) *
          (star (e i x) * e j x) * (star (f i y) * f j y) := by
      intro x y
      rw [hψ_eq x y, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : star ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity)]
      simp only [star_mul']
      calc star (Real.sqrt (1 / (d : ℝ)) : ℂ) * star (e i x) * star (f i y) *
            ((Real.sqrt (1 / (d : ℝ)) : ℂ) * e j x * f j y)
        _ = (star (Real.sqrt (1 / (d : ℝ)) : ℂ) * (Real.sqrt (1 / (d : ℝ)) : ℂ)) *
              (star (e i x) * e j x) * (star (f i y) * f j y) := by ring
        _ = ((1 / (d : ℝ) : ℝ) : ℂ) * (star (e i x) * e j x) * (star (f i y) * f j y) := by
              rw [hsq]
    simp_rw [hterm]
    trans ∑ i : Fin d, ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) *
        (∑ x : a, star (e i x) * e j x) * (∑ y : b, star (f i y) * f j y)
    · trans ∑ x : a, ∑ i : Fin d, ∑ j : Fin d, ∑ y : b,
          ((1 / (d : ℝ) : ℝ) : ℂ) * (star (e i x) * e j x) * (star (f i y) * f j y)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    · simp_rw [he _ _, hf _ _]
      have hdiag : ∀ i : Fin d,
          ∑ j : Fin d, ((1 / (d : ℝ) : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) *
              (if i = j then (1 : ℂ) else 0) = ((1 / (d : ℝ) : ℝ) : ℂ) := by
        intro i
        have hterm2 : ∀ j : Fin d,
            ((1 / (d : ℝ) : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) *
              (if i = j then (1 : ℂ) else 0) =
              if j = i then ((1 / (d : ℝ) : ℝ) : ℂ) else 0 := by
          intro j; by_cases h : j = i
          · subst h; simp
          · simp [h, Ne.symm h]
        simp_rw [hterm2]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      field_simp [hd0]
  unfold IsUnitVec
  have h1 : ∀ z : a × b, star (ψ z) * ψ z = ((‖ψ z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum] at hsum
  exact_mod_cast hsum

private lemma maxEnt_eq_psiPlus (E : BipartiteFunctional) (h2 : P2 E)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {d : ℕ} {ψ : a × b → ℂ} (hψ : IsMaxEntRep d ψ) :
    E (pureState ψ) = E (pureState (psiPlus d)) := by
  have hψ_unit : IsUnitVec ψ := isMaxEntRep_isUnitVec hψ
  rcases hψ with ⟨hd, e, f, _, he, hf, hψ_eq⟩
  have hpd_unit : IsUnitVec (psiPlus d) := isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep hd)
  -- Direction 1: psiPlus d -> ψ via isometric embedding
  let V₁ : Unit → Fin 1 → Matrix a (Fin d) ℂ := fun _ _ => Matrix.of (fun x i => e i x)
  let W₁ : Unit × Fin 1 → Fin 1 → Matrix b (Fin d) ℂ := fun _ _ => Matrix.of (fun y j => f j y)
  have hV₁ : ∀ h : Unit, ∑ i : Fin 1, (V₁ h i)ᴴ * V₁ h i = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, V₁]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he i j
  have hW₁ : ∀ h : Unit × Fin 1, ∑ j : Fin 1, (W₁ h j)ᴴ * W₁ h j = 1 := by
    intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W₁]
    ext i j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hf i j
  let K₁ : (Unit × Fin 1) × Fin 1 → Matrix (a × b) (Fin d × Fin d) ℂ :=
    fun t => ((1 : Matrix a a ℂ) ⊗ₖ W₁ t.1 t.2) *
      ((V₁ t.1.1 t.1.2 ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))
  have hFam₁ : LQCCFamily (Fin d) (Fin d) 1 a b ((Unit × Fin 1) × Fin 1) K₁ :=
    LQCCFamily.round LQCCFamily.start 1 1 V₁ W₁ hV₁ hW₁
  have hK₁_vec : K₁ (((), 0), 0) *ᵥ psiPlus d = ψ := by
    ext ⟨x, y⟩
    have hK₁_e : ∀ p : Fin d × Fin d, K₁ (((), 0), 0) (x, y) p = e p.1 x * f p.2 y := by
      intro p
      simp only [K₁, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V₁, W₁, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    simp only [Matrix.mulVec, dotProduct, hK₁_e]
    rw [Fintype.sum_prod_type, hψ_eq x y]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [psiPlus, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      one_div, Real.sqrt_inv]
    ring
  have hle1 : E (pureState ψ) ≤ E (pureState (psiPlus d)) := by
    refine h2 (fun σ => ∑ t, K₁ t * σ * (K₁ t)ᴴ) (psiPlus d) ψ
      ⟨1, (Unit × Fin 1) × Fin 1, inferInstance, K₁, Nat.zero_lt_one, hFam₁, fun _ => rfl⟩
      hpd_unit hψ_unit ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Fin.default_eq_zero]
    ext z₁ z₂
    have hmul : (K₁ (((), 0), 0) * pureState (psiPlus d) * (K₁ (((), 0), 0))ᴴ) z₁ z₂ =
        (K₁ (((), 0), 0) *ᵥ psiPlus d) z₁ * star ((K₁ (((), 0), 0) *ᵥ psiPlus d) z₂) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct]
      calc ∑ j, (∑ j₁, K₁ (((), 0), 0) z₁ j₁ * (psiPlus d j₁ * star (psiPlus d j))) *
              star (K₁ (((), 0), 0) z₂ j)
        _ = ∑ j, ∑ j₁, (K₁ (((), 0), 0) z₁ j₁ * psiPlus d j₁) *
              star (K₁ (((), 0), 0) z₂ j * psiPlus d j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
        _ = ∑ j₁, ∑ j, (K₁ (((), 0), 0) z₁ j₁ * psiPlus d j₁) *
              star (K₁ (((), 0), 0) z₂ j * psiPlus d j) := Finset.sum_comm
        _ = (∑ j₁, K₁ (((), 0), 0) z₁ j₁ * psiPlus d j₁) *
              star (∑ j, K₁ (((), 0), 0) z₂ j * psiPlus d j) := by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hmul, hK₁_vec]
    rfl
  -- Direction 2: ψ -> psiPlus d via projection + orthogonal complement
  let Pe : Matrix a a ℂ := Matrix.of (fun x₁ x₂ => ∑ i : Fin d, e i x₁ * star (e i x₂))
  let Qe : Matrix a a ℂ := 1 - Pe
  let Pf : Matrix b b ℂ := Matrix.of (fun y₁ y₂ => ∑ i : Fin d, f i y₁ * star (f i y₂))
  let Qf : Matrix b b ℂ := 1 - Pf
  have hPe_herm : Peᴴ = Pe := by
    ext x₁ x₂; simp [Pe, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hPe_idem : Pe * Pe = Pe := by
    ext x₁ x₂
    simp only [Matrix.mul_apply, Pe, Matrix.of_apply]
    have h1 : ∀ x : a, (∑ i : Fin d, e i x₁ * star (e i x)) * (∑ j : Fin d, e j x * star (e j x₂)) =
        ∑ i : Fin d, ∑ j : Fin d, e i x₁ * star (e j x₂) * (star (e i x) * e j x) := by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin d, ∑ x : a, e i x₁ * star (e j x₂) * (star (e i x) * e j x) =
        e i x₁ * star (e j x₂) * (if i = j then 1 else 0) := by
      intro j; rw [← Finset.mul_sum, he i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hQe_sq : Qeᴴ * Qe = Qe := by
    have hQh : Qeᴴ = Qe := by simp [Qe, hPe_herm]
    rw [hQh]
    simp only [Qe, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPe_idem, sub_self, sub_zero]
  have hQe_ann : ∀ (x₀ : a) (j : Fin d), ∑ x : a, Qe x₀ x * e j x = 0 := by
    intro x₀ j
    simp only [Qe, Matrix.sub_apply, Matrix.one_apply, Pe, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∀ x : a, (∑ i : Fin d, e i x₀ * star (e i x)) * e j x =
        ∑ i : Fin d, e i x₀ * (star (e i x) * e j x) := by
      intro x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin d, ∑ x : a, e i x₀ * (star (e i x) * e j x) =
        e i x₀ * (if i = j then 1 else 0) := by
      intro i; rw [← Finset.mul_sum, he i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self]
  have hPf_herm : Pfᴴ = Pf := by
    ext y₁ y₂; simp [Pf, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  have hPf_idem : Pf * Pf = Pf := by
    ext y₁ y₂
    simp only [Matrix.mul_apply, Pf, Matrix.of_apply]
    have h1 : ∀ y : b, (∑ i : Fin d, f i y₁ * star (f i y)) * (∑ j : Fin d, f j y * star (f j y₂)) =
        ∑ i : Fin d, ∑ j : Fin d, f i y₁ * star (f j y₂) * (star (f i y) * f j y) := by
      intro y
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin d, ∑ y : b, f i y₁ * star (f j y₂) * (star (f i y) * f j y) =
        f i y₁ * star (f j y₂) * (if i = j then 1 else 0) := by
      intro j; rw [← Finset.mul_sum, hf i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hQf_sq : Qfᴴ * Qf = Qf := by
    have hQh : Qfᴴ = Qf := by simp [Qf, hPf_herm]
    rw [hQh]
    simp only [Qf, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPf_idem, sub_self, sub_zero]
  have hQf_ann : ∀ (y₀ : b) (j : Fin d), ∑ y : b, Qf y₀ y * f j y = 0 := by
    intro y₀ j
    simp only [Qf, Matrix.sub_apply, Matrix.one_apply, Pf, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    have h1 : ∀ y : b, (∑ i : Fin d, f i y₀ * star (f i y)) * f j y =
        ∑ i : Fin d, f i y₀ * (star (f i y) * f j y) := by
      intro y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : Fin d, ∑ y : b, f i y₀ * (star (f i y) * f j y) =
        f i y₀ * (if i = j then 1 else 0) := by
      intro i; rw [← Finset.mul_sum, hf i j]
    simp_rw [h2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_self]
  let i0 : Fin d := ⟨0, hd⟩
  let KA := Fintype.card (Option a)
  let KB := Fintype.card (Option b)
  let eqA : Fin KA ≃ Option a := (Fintype.equivFin (Option a)).symm
  let eqB : Fin KB ≃ Option b := (Fintype.equivFin (Option b)).symm
  let Vopt : Option a → Matrix (Fin d) a ℂ
    | none => Matrix.of (fun i x => star (e i x))
    | some x₀ => Matrix.of (fun i x => if i = i0 then Qe x₀ x else 0)
  let Wopt : Option b → Matrix (Fin d) b ℂ
    | none => Matrix.of (fun j y => star (f j y))
    | some y₀ => Matrix.of (fun j y => if j = i0 then Qf y₀ y else 0)
  let V₂ : Unit → Fin KA → Matrix (Fin d) a ℂ := fun _ k => Vopt (eqA k)
  let W₂ : Unit × Fin KA → Fin KB → Matrix (Fin d) b ℂ := fun _ l => Wopt (eqB l)
  have hV₂ : ∀ h : Unit, ∑ k : Fin KA, (V₂ h k)ᴴ * V₂ h k = 1 := by
    intro _
    simp only [V₂]
    rw [eqA.sum_comp (fun o => (Vopt o)ᴴ * Vopt o), Fintype.sum_option]
    ext x₁ x₂
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Vopt, Matrix.of_apply, star_star]
    have hcomp : ∑ x₀ : a, ∑ i : Fin d,
        star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
        (Qeᴴ * Qe) x₁ x₂ := by
      have hterm : ∀ x₀ : a, ∑ i : Fin d,
          star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
          star (Qe x₀ x₁) * Qe x₀ x₂ := by
        intro x₀
        have : ∀ i : Fin d,
            star (if i = i0 then Qe x₀ x₁ else 0) * (if i = i0 then Qe x₀ x₂ else 0) =
              if i = i0 then star (Qe x₀ x₁) * Qe x₀ x₂ else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]
      rfl
    rw [hcomp, hQe_sq]
    change Pe x₁ x₂ + (1 - Pe) x₁ x₂ = (1 : Matrix a a ℂ) x₁ x₂
    simp
  have hW₂ : ∀ h : Unit × Fin KA, ∑ l : Fin KB, (W₂ h l)ᴴ * W₂ h l = 1 := by
    intro _
    simp only [W₂]
    rw [eqB.sum_comp (fun o => (Wopt o)ᴴ * Wopt o), Fintype.sum_option]
    ext y₁ y₂
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Wopt, Matrix.of_apply, star_star]
    have hcomp : ∑ y₀ : b, ∑ j : Fin d,
        star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
        (Qfᴴ * Qf) y₁ y₂ := by
      have hterm : ∀ y₀ : b, ∑ j : Fin d,
          star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
          star (Qf y₀ y₁) * Qf y₀ y₂ := by
        intro y₀
        have : ∀ j : Fin d,
            star (if j = i0 then Qf y₀ y₁ else 0) * (if j = i0 then Qf y₀ y₂ else 0) =
              if j = i0 then star (Qf y₀ y₁) * Qf y₀ y₂ else 0 := by
          intro j; split_ifs <;> simp
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm]
      rfl
    rw [hcomp, hQf_sq]
    change Pf y₁ y₂ + (1 - Pf) y₁ y₂ = (1 : Matrix b b ℂ) y₁ y₂
    simp
  let K₂ : (Unit × Fin KA) × Fin KB → Matrix (Fin d × Fin d) (a × b) ℂ :=
    fun t => ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W₂ t.1 t.2) *
      ((V₂ t.1.1 t.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
  have hFam₂ : LQCCFamily a b 1 (Fin d) (Fin d) ((Unit × Fin KA) × Fin KB) K₂ :=
    LQCCFamily.round LQCCFamily.start KA KB V₂ W₂ hV₂ hW₂
  have hK₂_vec : ∀ (k : Fin KA) (l : Fin KB),
      K₂ (((), k), l) *ᵥ ψ =
        if eqA k = none ∧ eqB l = none then psiPlus d else 0 := by
    intro k l
    have hK₂_e : ∀ (p : Fin d × Fin d) (z : a × b),
        K₂ (((), k), l) p z = Vopt (eqA k) p.1 z.1 * Wopt (eqB l) p.2 z.2 := by
      intro p z
      simp only [K₂, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V₂, W₂]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, hK₂_e]
    rw [Fintype.sum_prod_type]
    have hfact : ∑ x : a, ∑ y : b, Vopt (eqA k) i x * Wopt (eqB l) j y * ψ (x, y) =
        ∑ m : Fin d, ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
          (∑ x : a, Vopt (eqA k) i x * e m x) * (∑ y : b, Wopt (eqB l) j y * f m y) := by
      have h1 : ∀ x y, Vopt (eqA k) i x * Wopt (eqB l) j y * ψ (x, y) =
          ∑ m : Fin d, ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
            (Vopt (eqA k) i x * e m x) * (Wopt (eqB l) j y * f m y) := by
        intro x y; rw [hψ_eq x y, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [h1]
      trans ∑ x : a, ∑ m : Fin d, ∑ y : b,
          ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) * (Vopt (eqA k) i x * e m x) *
            (Wopt (eqB l) j y * f m y)
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hfact]
    cases hA : eqA k with
    | some x₀ =>
      simp only [reduceCtorEq, false_and, ↓reduceIte, Pi.zero_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : ∑ x : a, Vopt (some x₀) i x * e m x = 0 := by
        simp only [Vopt, Matrix.of_apply]
        by_cases hi : i = i0
        · simp [hi, hQe_ann x₀ m]
        · simp [hi]
      rw [h0, mul_zero, zero_mul]
    | none =>
      cases hB : eqB l with
      | some y₀ =>
        simp only [reduceCtorEq, and_false, ↓reduceIte, Pi.zero_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        have h0 : ∑ y : b, Wopt (some y₀) j y * f m y = 0 := by
          simp only [Wopt, Matrix.of_apply]
          by_cases hj : j = i0
          · simp [hj, hQf_ann y₀ m]
          · simp [hj]
        rw [h0, mul_zero]
      | none =>
        simp only [and_self, ↓reduceIte]
        have hA' : ∀ m : Fin d, ∑ x : a, Vopt none i x * e m x = if i = m then 1 else 0 :=
          fun m => by simpa [Vopt] using he i m
        have hB' : ∀ m : Fin d, ∑ y : b, Wopt none j y * f m y = if j = m then 1 else 0 :=
          fun m => by simpa [Wopt] using hf j m
        simp_rw [hA', hB']
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, psiPlus, one_div, Real.sqrt_inv]
  have hle2 : E (pureState (psiPlus d)) ≤ E (pureState ψ) := by
    refine h2 (fun σ => ∑ t, K₂ t * σ * (K₂ t)ᴴ) ψ (psiPlus d)
      ⟨1, (Unit × Fin KA) × Fin KB, inferInstance, K₂, Nat.zero_lt_one, hFam₂, fun _ => rfl⟩
      hψ_unit hpd_unit ?_
    have hK₂_pure : ∀ (k : Fin KA) (l : Fin KB),
        K₂ (((), k), l) * pureState ψ * (K₂ (((), k), l))ᴴ =
          if eqA k = none ∧ eqB l = none then pureState (psiPlus d) else 0 := by
      intro k l
      ext p₁ p₂
      have hmul : (K₂ (((), k), l) * pureState ψ * (K₂ (((), k), l))ᴴ) p₁ p₂ =
          (K₂ (((), k), l) *ᵥ ψ) p₁ * star ((K₂ (((), k), l) *ᵥ ψ) p₂) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
          Pi.star_apply, Matrix.mulVec, dotProduct]
        calc ∑ j, (∑ j₁, K₂ (((), k), l) p₁ j₁ * (ψ j₁ * star (ψ j))) *
                star (K₂ (((), k), l) p₂ j)
          _ = ∑ j, ∑ j₁, (K₂ (((), k), l) p₁ j₁ * ψ j₁) *
                star (K₂ (((), k), l) p₂ j * ψ j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
          _ = ∑ j₁, ∑ j, (K₂ (((), k), l) p₁ j₁ * ψ j₁) *
                star (K₂ (((), k), l) p₂ j * ψ j) := Finset.sum_comm
          _ = (∑ j₁, K₂ (((), k), l) p₁ j₁ * ψ j₁) *
                star (∑ j, K₂ (((), k), l) p₂ j * ψ j) := by
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
      rw [hmul, hK₂_vec k l]
      split_ifs <;> simp [pureState, Matrix.vecMulVec_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    simp_rw [hK₂_pure]
    have hinner : ∀ k : Fin KA,
        ∑ l : Fin KB, (if eqA k = none ∧ eqB l = none then pureState (psiPlus d) else 0) =
          if eqA k = none then pureState (psiPlus d) else 0 := by
      intro k
      rw [eqB.sum_comp (fun o => if eqA k = none ∧ o = none then pureState (psiPlus d) else 0),
        Fintype.sum_option]
      simp
    simp_rw [hinner]
    rw [eqA.sum_comp (fun o => if o = none then pureState (psiPlus d) else 0), Fintype.sum_option]
    simp
  exact le_antisymm hle1 hle2

private lemma maxEnt_mono (E : BipartiteFunctional) (h2 : P2 E) {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂) :
    E (pureState (psiPlus d₁)) ≤ E (pureState (psiPlus d₂)) := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hle
  let ψ_emb : Fin d₂ × Fin d₂ → ℂ := fun z =>
    if z.1 = z.2 ∧ z.1.val < d₁ then ((Real.sqrt d₁)⁻¹ : ℝ) else 0
  have hrep : IsMaxEntRep d₁ ψ_emb := by
    refine ⟨hd₁, fun k x => if x.val = k.val then 1 else 0,
      fun k y => if y.val = k.val then 1 else 0, fun _ => by positivity, ?_, ?_, ?_⟩
    · intro i j
      have : ∀ x : Fin d₂, star (if x.val = i.val then (1 : ℂ) else 0) *
          (if x.val = j.val then 1 else 0) =
          if x = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ then (if i = j then 1 else 0) else 0 := by
        intro x
        by_cases hx : x = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
        · subst hx; by_cases hij : i = j
          · subst hij; simp
          · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp [hij, hne]
        · have hne : x.val ≠ i.val := fun h => hx (Fin.ext h)
          simp [hx, hne]
      simp_rw [this]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro i j
      have : ∀ y : Fin d₂, star (if y.val = i.val then (1 : ℂ) else 0) *
          (if y.val = j.val then 1 else 0) =
          if y = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ then (if i = j then 1 else 0) else 0 := by
        intro y
        by_cases hy : y = ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
        · subst hy; by_cases hij : i = j
          · subst hij; simp
          · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp [hij, hne]
        · have hne : y.val ≠ i.val := fun h => hy (Fin.ext h)
          simp [hy, hne]
      simp_rw [this]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · intro x y
      simp only [ψ_emb, one_div, Real.sqrt_inv]
      by_cases hxy : x = y
      · subst hxy
        by_cases hlt : x.val < d₁
        · simp only [true_and, hlt, ↓reduceIte]
          have : ∀ k : Fin d₁, (((Real.sqrt d₁)⁻¹ : ℝ) : ℂ) * (if x.val = k.val then 1 else 0) *
              (if x.val = k.val then 1 else 0) =
              if k = ⟨x.val, hlt⟩ then (((Real.sqrt d₁)⁻¹ : ℝ) : ℂ) else 0 := by
            intro k
            by_cases hk : k = ⟨x.val, hlt⟩
            · subst hk; simp
            · have hne : x.val ≠ k.val := fun h => hk (Fin.ext h.symm)
              simp [hk, hne]
          simp_rw [this]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [true_and, hlt, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : x.val ≠ k.val := fun h => hlt (h ▸ k.isLt)
          simp [hne]
      · simp only [hxy, false_and, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hx : x.val = k.val
        · have hy : y.val ≠ k.val := fun hy => hxy (Fin.ext (hx.trans hy.symm))
          simp [hx, hy]
        · simp [hx]
  have hunit_emb : IsUnitVec ψ_emb := isMaxEntRep_isUnitVec hrep
  have hunit_d2 : IsUnitVec (psiPlus d₂) := isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep hd₂)
  let e0 : Fin d₂ → ℂ := fun i => if i = ⟨0, hd₂⟩ then 1 else 0
  have he0 : IsUnitVec e0 := by
    unfold IsUnitVec e0
    have : ∀ i : Fin d₂, ‖if i = (⟨0, hd₂⟩ : Fin d₂) then (1 : ℂ) else 0‖ ^ 2 =
        if i = ⟨0, hd₂⟩ then (1 : ℝ) else 0 := by
      intro i; split_ifs <;> simp
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases DHRUniq.lemma_15 d₂ (Fintype.card_fin d₂) (pureState ψ_emb)
    (pureState_isDensityOperator hunit_emb) e0 e0 he0 he0 (psiPlus d₂) (psiPlus_isMaxEntRep hd₂)
    with ⟨_, Λ₂, _, hΛ₂, _, hΛ₂_eq⟩
  have hle_emb : E (pureState ψ_emb) ≤ E (pureState (psiPlus d₂)) :=
    h2 Λ₂ (psiPlus d₂) ψ_emb hΛ₂ hunit_d2 hunit_emb hΛ₂_eq
  rw [maxEnt_eq_psiPlus E h2 hrep] at hle_emb
  exact hle_emb

private lemma tensorPowVec_psiPlus_isMaxEntRep {d n : ℕ} (hd : 0 < d) :
    IsMaxEntRep (d ^ n) (WildeQIT.EntManip.tensorPowVec (psiPlus d) n) := by
  have hdn : 0 < d ^ n := pow_pos hd n
  have hcard : Fintype.card (Fin n → Fin d) = d ^ n := by simp
  let eqv : Fin (d ^ n) ≃ (Fin n → Fin d) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨hdn, fun k x => if x = eqv k then 1 else 0, fun k y => if y = eqv k then 1 else 0,
    fun _ => by positivity, ?_, ?_, ?_⟩
  · intro i j
    have : ∀ x : Fin n → Fin d, star (if x = eqv i then (1 : ℂ) else 0) *
        (if x = eqv j then 1 else 0) = if x = eqv i then (if i = j then 1 else 0) else 0 := by
      intro x
      by_cases hx : x = eqv i
      · subst hx; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, eqv.injective.ne hij]
      · simp [hx]
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro i j
    have : ∀ y : Fin n → Fin d, star (if y = eqv i then (1 : ℂ) else 0) *
        (if y = eqv j then 1 else 0) = if y = eqv i then (if i = j then 1 else 0) else 0 := by
      intro y
      by_cases hy : y = eqv i
      · subst hy; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, eqv.injective.ne hij]
      · simp [hy]
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro x y
    simp only [WildeQIT.EntManip.tensorPowVec, psiPlus, one_div, Real.sqrt_inv]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsum : ∑ i : Fin (d ^ n), (((Real.sqrt ((d ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          (if x = eqv i then 1 else 0) * (if x = eqv i then 1 else 0) =
          (((Real.sqrt ((d ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
        have h1 : ∀ i : Fin (d ^ n), (((Real.sqrt ((d ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            (if x = eqv i then 1 else 0) * (if x = eqv i then 1 else 0) =
            if i = eqv.symm x then (((Real.sqrt ((d ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
          intro i
          by_cases hi : i = eqv.symm x
          · subst hi; simp
          · have hne : x ≠ eqv i := fun h => hi ((eqv.symm_apply_eq).mpr h).symm
            simp [hi, hne]
        simp_rw [h1]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      norm_cast
      rw [inv_pow]
      congr 1
      have hsq : ((Real.sqrt (d : ℝ)) ^ n) ^ 2 = ((d ^ n : ℕ) : ℝ) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d), Nat.cast_pow]
      exact (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)).mpr
        hsq.symm |>.symm
    · have hne : ∃ t : Fin n, x t ≠ y t := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hne with ⟨t, ht⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hx : x = eqv i
      · have hy : y ≠ eqv i := fun hy => hxy (hx.trans hy.symm)
        simp [hx, hy]
      · simp [hx]

private lemma proof_P1 (E : BipartiteFunctional) (h0 : P0 E) (h1 : P1prime E) (h2 : P2 E)
    (h4 : P4 E) : P1 E := by
  intro a b _ _ _ _ d ψ hψ
  rw [maxEnt_eq_psiPlus E h2 hψ]
  rcases hψ with ⟨hd, _⟩
  by_cases hd1 : d = 1
  · subst hd1
    have hsep : IsSeparable (pureState (psiPlus 1)) := by
      let u : Fin 1 → ℂ := fun _ => 1
      have hu : IsUnitVec u := by simp [IsUnitVec, u]
      have heq : psiPlus 1 = fun z : Fin 1 × Fin 1 => u z.1 * u z.2 := by
        ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [psiPlus, u]
      rw [heq]
      exact pureState_prod_isSeparable u u hu hu
    rw [h0 (psiPlus 1) (isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep hd)) hsep]
    simp
  · have hd2 : 2 ≤ d := by omega
    let w : ℕ → ℝ := fun m => E (pureState (psiPlus m))
    have hw_pow : ∀ (m n : ℕ), 0 < m → 1 ≤ n → w (m ^ n) = (n : ℝ) * w m := by
      intro m n hm hn
      have hrep := tensorPowVec_psiPlus_isMaxEntRep (n := n) hm
      have heq := maxEnt_eq_psiPlus E h2 hrep
      have hadd := h4 (psiPlus m) n hn (isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep hm))
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change E (pureState (psiPlus (m ^ n))) = (n : ℝ) * E (pureState (psiPlus m))
      rw [← heq]
      exact (div_eq_iff hn0).mp hadd |>.trans (mul_comm _ _)
    have hw2 : w 2 = 1 := h1
    have hw2_pow : ∀ k : ℕ, w (2 ^ k) = (k : ℝ) := by
      intro k
      rcases k with _ | k
      · simp only [pow_zero, Nat.cast_zero]
        have hsep : IsSeparable (pureState (psiPlus 1)) := by
          let u : Fin 1 → ℂ := fun _ => 1
          have hu : IsUnitVec u := by simp [IsUnitVec, u]
          have heq : psiPlus 1 = fun z : Fin 1 × Fin 1 => u z.1 * u z.2 := by
            ext ⟨i, j⟩; fin_cases i; fin_cases j; simp [psiPlus, u]
          rw [heq]
          exact pureState_prod_isSeparable u u hu hu
        exact h0 (psiPlus 1) (isMaxEntRep_isUnitVec (psiPlus_isMaxEntRep zero_lt_one)) hsep
      · rw [hw_pow 2 (k + 1) (by norm_num) (Nat.succ_pos k), hw2, mul_one]
    have hdiff : ∀ ε : ℝ, 0 < ε → |w d - Real.logb 2 (d : ℝ)| ≤ ε := by
      intro ε hε
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / ε)
      have hn₁_pos : 0 < n₁ := by
        by_contra h0; push Not at h0
        have : n₁ = 0 := Nat.eq_zero_of_le_zero h0
        subst this; simp at hn₁; linarith [div_pos zero_lt_one hε]
      have hlog_nn : 0 ≤ Real.logb 2 (d : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ d by omega))
      let n₂ : ℕ := Nat.floor ((n₁ : ℝ) * Real.logb 2 (d : ℝ))
      have hn₂_le : (n₂ : ℝ) ≤ (n₁ : ℝ) * Real.logb 2 (d : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hlog_nn)
      have hn₂_lt : (n₁ : ℝ) * Real.logb 2 (d : ℝ) < (n₂ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hpow_le : 2 ^ n₂ ≤ d ^ n₁ := by
        have h1 : (2 : ℝ) ^ (n₂ : ℝ) ≤ (2 : ℝ) ^ ((n₁ : ℝ) * Real.logb 2 (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hn₂_le
        have h2 : (2 : ℝ) ^ ((n₁ : ℝ) * Real.logb 2 (d : ℝ)) = ((d : ℝ) ^ n₁) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd), Real.rpow_natCast]
        rw [Real.rpow_natCast, h2] at h1
        exact_mod_cast h1
      have hpow_lt : d ^ n₁ ≤ 2 ^ (n₂ + 1) := by
        have h1 : (2 : ℝ) ^ ((n₁ : ℝ) * Real.logb 2 (d : ℝ)) ≤ (2 : ℝ) ^ ((n₂ : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hn₂_lt)
        have h2 : (2 : ℝ) ^ ((n₁ : ℝ) * Real.logb 2 (d : ℝ)) = ((d : ℝ) ^ n₁) := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd), Real.rpow_natCast]
        have h3 : (2 : ℝ) ^ ((n₂ : ℝ) + 1) = (2 : ℝ) ^ (n₂ + 1) := by
          rw [← Nat.cast_add_one, Real.rpow_natCast]
        rw [h2, h3] at h1
        exact_mod_cast h1
      have hmono1 : (n₂ : ℝ) ≤ (n₁ : ℝ) * w d := by
        have := maxEnt_mono E h2 (pow_pos (by norm_num) n₂) hpow_le
        change w (2 ^ n₂) ≤ w (d ^ n₁) at this
        rwa [hw2_pow n₂, hw_pow d n₁ hd hn₁_pos] at this
      have hmono2 : (n₁ : ℝ) * w d ≤ (n₂ : ℝ) + 1 := by
        have := maxEnt_mono E h2 (pow_pos hd n₁) hpow_lt
        change w (d ^ n₁) ≤ w (2 ^ (n₂ + 1)) at this
        rw [hw_pow d n₁ hd hn₁_pos, hw2_pow (n₂ + 1)] at this
        simpa using this
      have hn₁_real : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁_pos
      have habs : |(n₁ : ℝ) * w d - (n₁ : ℝ) * Real.logb 2 (d : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have habs2 : |w d - Real.logb 2 (d : ℝ)| ≤ 1 / (n₁ : ℝ) := by
        rw [le_div_iff₀ hn₁_real, mul_comm, ← abs_of_pos hn₁_real, ← abs_mul, mul_sub]
        exact habs
      have hinv : 1 / (n₁ : ℝ) ≤ ε := by
        rw [div_le_iff₀ hn₁_real]
        have := (div_lt_iff₀ hε).mp hn₁
        linarith
      exact le_trans habs2 hinv
    by_contra hne
    have hpos : 0 < |w d - Real.logb 2 (d : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have := hdiff (|w d - Real.logb 2 (d : ℝ)| / 2) (half_pos hpos)
    linarith

private lemma separable_finite_convex_comb {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {σ : Matrix (a × b) (a × b) ℂ} (hsep : IsSeparable σ) :
    ∃ (M : ℕ) (p : Fin M → ℝ) (u : Fin M → a → ℂ) (v : Fin M → b → ℂ),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k, IsUnitVec (u k)) ∧ (∀ k, IsUnitVec (v k)) ∧
        σ = ∑ k, (p k : ℂ) • pureState (fun z => u k z.1 * v k z.2) := by
  rcases hsep with ⟨hσ_dens, ι, _, r, ρA, ρB, hr_pos, hρA, hρB, hsum⟩
  let Ua : Set (a → ℂ) := { u | IsUnitVec u }
  let Ub : Set (b → ℂ) := { v | IsUnitVec v }
  have hUa_compact : IsCompact Ua := by
    have hclosed : IsClosed Ua := by
      have hcont : Continuous (fun u : a → ℂ => ∑ x : a, ‖u x‖ ^ 2) :=
        continuous_finsetSum _ fun x _ => (continuous_norm.comp (continuous_apply x)).pow 2
      exact isClosed_singleton.preimage hcont
    have hsub : Ua ⊆ Metric.closedBall (0 : a → ℂ) 1 := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      have hle : ‖u x‖ ^ 2 ≤ 1 := by
        calc ‖u x‖ ^ 2 ≤ ∑ x', ‖u x'‖ ^ 2 :=
              Finset.single_le_sum (f := fun x' => ‖u x'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
          _ = 1 := hu
      nlinarith [norm_nonneg (u x)]
    exact (isCompact_closedBall (0 : a → ℂ) 1).of_isClosed_subset hclosed hsub
  have hUb_compact : IsCompact Ub := by
    have hclosed : IsClosed Ub := by
      have hcont : Continuous (fun v : b → ℂ => ∑ y : b, ‖v y‖ ^ 2) :=
        continuous_finsetSum _ fun y _ => (continuous_norm.comp (continuous_apply y)).pow 2
      exact isClosed_singleton.preimage hcont
    have hsub : Ub ⊆ Metric.closedBall (0 : b → ℂ) 1 := by
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro y
      have hle : ‖v y‖ ^ 2 ≤ 1 := by
        calc ‖v y‖ ^ 2 ≤ ∑ y', ‖v y'‖ ^ 2 :=
              Finset.single_le_sum (f := fun y' => ‖v y'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
          _ = 1 := hv
      nlinarith [norm_nonneg (v y)]
    exact (isCompact_closedBall (0 : b → ℂ) 1).of_isClosed_subset hclosed hsub
  let F : (a → ℂ) × (b → ℂ) → Matrix (a × b) (a × b) ℂ :=
    fun p => pureState (fun z => p.1 z.1 * p.2 z.2)
  have hF_cont : Continuous F := by
    refine continuous_pi fun z₁ => continuous_pi fun z₂ => ?_
    simp only [F, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Continuous.mul ?_ ?_
    · exact ((continuous_apply z₁.1).comp continuous_fst).mul
        ((continuous_apply z₁.2).comp continuous_snd)
    · exact continuous_star.comp (((continuous_apply z₂.1).comp continuous_fst).mul
        ((continuous_apply z₂.2).comp continuous_snd))
  let S : Set (Matrix (a × b) (a × b) ℂ) := F '' (Ua ×ˢ Ub)
  have hS_compact : IsCompact S := (hUa_compact.prod hUb_compact).image hF_cont
  have hH_closed : IsClosed (convexHull ℝ S) := by
    by_cases hS_empty : S = ∅
    · rw [hS_empty, convexHull_empty]; exact isClosed_empty
    · obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      let N := Module.finrank ℝ (Matrix (a × b) (a × b) ℂ) + 1
      let Δ : Set (Fin N → ℝ) := { w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 }
      have hΔ_compact : IsCompact Δ := by
        have hclosed : IsClosed Δ := by
          have hΔeq : Δ = (⋂ k : Fin N, { w : Fin N → ℝ | 0 ≤ w k }) ∩ { w | ∑ k, w k = 1 } := by
            ext w; simp [Δ]
          rw [hΔeq]
          exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
            (isClosed_singleton.preimage (continuous_finsetSum _ fun k _ => continuous_apply k))
        have hsub : Δ ⊆ Metric.closedBall (0 : Fin N → ℝ) 1 := by
          intro w hw
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro k
          rw [Real.norm_of_nonneg (hw.1 k)]
          calc w k ≤ ∑ j, w j := Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ k)
            _ = 1 := hw.2
        exact (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset hclosed hsub
      let SN : Set (Fin N → Matrix (a × b) (a × b) ℂ) := Set.univ.pi (fun _ => S)
      have hSN_compact : IsCompact SN := isCompact_univ_pi (fun _ => hS_compact)
      let comb : (Fin N → ℝ) × (Fin N → Matrix (a × b) (a × b) ℂ) → Matrix (a × b) (a × b) ℂ :=
        fun p => ∑ k : Fin N, p.1 k • p.2 k
      have hcomb_cont : Continuous comb :=
        continuous_finsetSum _ fun k _ =>
          ((continuous_apply k).comp continuous_fst).smul ((continuous_apply k).comp continuous_snd)
      have hEq : convexHull ℝ S = comb '' (Δ ×ˢ SN) := by
        ext x
        constructor
        · intro hx
          rcases eq_pos_convex_span_of_mem_convexHull hx with
            ⟨ι', hFin', z', w', hz'_sub, haff, hw'_pos, hw'_sum, hx_eq⟩
          let : Fintype ι' := hFin'
          have hcard_le : Fintype.card ι' ≤ N :=
            le_trans haff.card_le_finrank_succ (Nat.add_le_add_right (Submodule.finrank_le _) 1)
          let eqI : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
          let wN : Fin N → ℝ := fun k =>
            if hk : k.val < Fintype.card ι' then w' (eqI ⟨k.val, hk⟩) else 0
          let zN : Fin N → Matrix (a × b) (a × b) ℂ := fun k =>
            if hk : k.val < Fintype.card ι' then z' (eqI ⟨k.val, hk⟩) else s₀
          refine ⟨(wN, zN), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro k; simp only [wN]; split_ifs with hk
            · exact le_of_lt (hw'_pos _)
            · exact le_refl 0
          · let f_emb : Fin (Fintype.card ι') ↪ Fin N :=
              ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩, fun a b h => Fin.ext (by simpa using h)⟩
            have hsum_split : ∑ k : Fin N, wN k =
                ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < Fintype.card ι'), wN k := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
              simp only [wN]; split_ifs <;> rfl
            have hfilt : Finset.univ.filter (fun k : Fin N => k.val < Fintype.card ι') =
                Finset.univ.map f_emb := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
              exact ⟨fun hk => ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
            rw [hsum_split, hfilt, Finset.sum_map]
            have hsimp : ∀ j : Fin (Fintype.card ι'), wN (f_emb j) = w' (eqI j) := fun j => by
              have hval : (f_emb j).val = j.val := rfl
              simp only [wN, hval, dif_pos j.isLt, Fin.eta]
            simp_rw [hsimp, eqI.sum_comp w']
            exact hw'_sum
          · intro k _; simp only [zN]; split_ifs with hk
            · exact hz'_sub ⟨eqI ⟨k.val, hk⟩, rfl⟩
            · exact hs₀
          · simp only [comb]
            let f_emb : Fin (Fintype.card ι') ↪ Fin N :=
              ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩, fun a b h => Fin.ext (by simpa using h)⟩
            have hsum_split : ∑ k : Fin N, wN k • zN k =
                ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < Fintype.card ι'), wN k • zN k := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_
              simp only [wN]; split_ifs <;> simp
            have hfilt : Finset.univ.filter (fun k : Fin N => k.val < Fintype.card ι') =
                Finset.univ.map f_emb := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f_emb]
              exact ⟨fun hk => ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
            rw [hsum_split, hfilt, Finset.sum_map]
            have hsimp : ∀ j : Fin (Fintype.card ι'), wN (f_emb j) • zN (f_emb j) =
                w' (eqI j) • z' (eqI j) := fun j => by
              have hval : (f_emb j).val = j.val := rfl
              simp only [wN, zN, hval, dif_pos j.isLt, Fin.eta]
            simp_rw [hsimp, eqI.sum_comp (fun i => w' i • z' i)]
            exact hx_eq
        · rintro ⟨⟨wN, zN⟩, ⟨hwN, hzN⟩, rfl⟩
          exact (convex_convexHull ℝ S).sum_mem (fun k _ => hwN.1 k) hwN.2
            (fun k _ => subset_convexHull ℝ S (hzN k (Set.mem_univ k)))
      rw [hEq]
      exact ((hΔ_compact.prod hSN_compact).image hcomb_cont).isClosed
  have hmem_kron : ∀ i : ι, ρA i ⊗ₖ ρB i ∈ convexHull ℝ S := by
    intro i
    rcases spectral_decomp_density (hρA i) with ⟨α, u, hα_nn, hα_sum, hu_unit, hA_eq⟩
    rcases spectral_decomp_density (hρB i) with ⟨β, v, hβ_nn, hβ_sum, hv_unit, hB_eq⟩
    have hkron : ρA i ⊗ₖ ρB i = ∑ p : a × b, (α p.1 * β p.2) • F (u p.1, v p.2) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      rw [hA_eq, hB_eq, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, F,
        pureState, Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul, Complex.ofReal_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [star_mul']; ring
    rw [hkron]
    refine (convex_convexHull ℝ S).sum_mem (fun p _ => mul_nonneg (hα_nn p.1) (hβ_nn p.2)) ?_ ?_
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hβ_sum, mul_one]
      exact hα_sum
    · intro p _
      exact subset_convexHull ℝ S ⟨(u p.1, v p.2), ⟨hu_unit p.1, hv_unit p.2⟩, rfl⟩
  -- Trace gives HasSum r 1
  let trRe : Matrix (a × b) (a × b) ℂ →L[ℝ] ℝ :=
    { toFun := fun M => (Matrix.trace M).re
      map_add' := fun M N => by simp [Matrix.trace_add]
      map_smul' := fun t M => by
        simp only [RingHom.id_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.smul_apply,
          Complex.real_smul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, ← Finset.mul_sum]
      cont := Complex.continuous_re.comp (continuous_finsetSum _ fun z _ =>
        (continuous_apply z).comp (continuous_apply z)) }
  have hsum_r : HasSum r 1 := by
    have h := hsum.map trRe trRe.continuous
    have htr_term : ∀ i, trRe ((r i : ℂ) • (ρA i ⊗ₖ ρB i)) = r i := by
      intro i
      have htr_k : (ρA i ⊗ₖ ρB i).trace = 1 := by
        rw [Matrix.trace_kronecker, (hρA i).2, (hρB i).2, mul_one]
      simp [trRe, htr_k]
    change HasSum (fun i => trRe ((r i : ℂ) • (ρA i ⊗ₖ ρB i))) (trRe σ) at h
    simp_rw [htr_term] at h
    have htr_σ : trRe σ = 1 := by
      change (Matrix.trace σ).re = 1
      rw [hσ_dens.2, Complex.one_re]
    rwa [htr_σ] at h
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h
    have h0 : (1 : ℝ) = 0 := by
      have hz : r = 0 := funext fun i => h.elim i
      rw [hz] at hsum_r
      exact hsum_r.unique hasSum_zero
    norm_num at h0
  obtain ⟨i₀⟩ := hne
  have hσ_mem : σ ∈ convexHull ℝ S := by
    let g : Finset ι → Matrix (a × b) (a × b) ℂ :=
      fun G => (∑ i ∈ G, r i)⁻¹ • ∑ i ∈ G, r i • (ρA i ⊗ₖ ρB i)
    have hsum_real : HasSum (fun i => r i • (ρA i ⊗ₖ ρB i)) σ := by
      have : (fun i => r i • (ρA i ⊗ₖ ρB i)) = fun i => (r i : ℂ) • (ρA i ⊗ₖ ρB i) := by
        ext i z₁ z₂; simp [Complex.real_smul]
      rwa [this]
    have htend : Tendsto g atTop (𝓝 σ) := by
      have h1 : Tendsto (fun G : Finset ι => (∑ i ∈ G, r i)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
        hsum_r.inv₀ one_ne_zero
      simpa using h1.smul hsum_real
    have hev : ∀ᶠ G : Finset ι in atTop, g G ∈ convexHull ℝ S := by
      filter_upwards [Filter.eventually_ge_atTop {i₀}] with G hG
      have hi₀ : i₀ ∈ G := hG (Finset.mem_singleton_self i₀)
      have hR_pos : 0 < ∑ i ∈ G, r i :=
        Finset.sum_pos (fun i _ => hr_pos i) ⟨i₀, hi₀⟩
      have heq : g G = ∑ i ∈ G, ((∑ j ∈ G, r j)⁻¹ * r i) • (ρA i ⊗ₖ ρB i) := by
        simp only [g, Finset.smul_sum, smul_smul]
      rw [heq]
      refine (convex_convexHull ℝ S).sum_mem
        (fun i _ => mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos)) (le_of_lt (hr_pos i))) ?_ ?_
      · rw [← Finset.mul_sum, inv_mul_cancel₀ (ne_of_gt hR_pos)]
      · intro i _; exact hmem_kron i
    exact hH_closed.mem_of_tendsto htend hev
  rw [convexHull_eq] at hσ_mem
  rcases hσ_mem with ⟨ι', t, w, z, hw_nn, hw_sum, hz_mem, hcenter⟩
  let M := t.card
  let eqM : Fin M ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have huv : ∀ k : Fin M, ∃ u : a → ℂ, ∃ v : b → ℂ,
      IsUnitVec u ∧ IsUnitVec v ∧ z (eqM k).1 = F (u, v) := by
    intro k
    rcases hz_mem (eqM k).1 (eqM k).2 with ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩
    exact ⟨u, v, hu, hv, hEq.symm⟩
  choose u v hu hv hz_eq using huv
  refine ⟨M, fun k => w (eqM k).1, u, v, fun k => hw_nn _ (eqM k).2, ?_, hu, hv, ?_⟩
  · rw [eqM.sum_comp (fun x : t => w x.1), Finset.sum_coe_sort t w]
    exact hw_sum
  · rw [← hcenter, t.centerMass_eq_of_sum_1 z hw_sum]
    rw [← Finset.sum_coe_sort t (fun i => w i • z i), ← eqM.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz_eq k]
    ext z₁ z₂; simp [F, Complex.real_smul]

theorem solution (E : BipartiteFunctional) (h1 : P1prime E) (h2 : P2 E) (h4 : P4 E) :
    (P0 E ∧ P1 E) ∧ (E2 E → E0 E) ∧
      ((∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
          (σ : Matrix (a × b) (a × b) ℂ), IsDensityOperator σ → 0 ≤ E σ) →
        E6prime E → E0 E) := by
  have h0 : P0 E := proof_P0 E h2 h4
  have hp1 : P1 E := proof_P1 E h0 h1 h2 h4
  refine ⟨⟨h0, hp1⟩, ?_, ?_⟩
  · -- E2 E → E0 E
    intro hE2 a b _ _ _ _ σ hsep
    rcases separable_finite_convex_comb hsep with ⟨M, p, u, v, hp_nn, hp_sum, hu, hv, hσ_eq⟩
    have hM_pos : 0 < M := by
      by_contra h0; push Not at h0
      have : M = 0 := Nat.eq_zero_of_le_zero h0
      subst this; simp at hp_sum
    let k0 : Fin M := ⟨0, hM_pos⟩
    let φ : a × b → ℂ := fun z => u k0 z.1 * v k0 z.2
    have hφ_unit : IsUnitVec φ := isUnitVec_prod (hu k0) (hv k0)
    have hφ_sep : IsSeparable (pureState φ) := pureState_prod_isSeparable (u k0) (v k0) (hu k0) (hv k0)
    have hEφ : E (pureState φ) = 0 := h0 φ hφ_unit hφ_sep
    -- Lower bound: 0 = E(pureState φ) ≤ E(σ)
    rcases exists_LQCC_const_prod_any (a := a) (b := b) (u k0) (v k0) (hu k0) (hv k0) with
      ⟨Λ_down, hΛ_down, hΛ_down_eq⟩
    have hlow : 0 ≤ E σ := by
      have := hE2 Λ_down σ hΛ_down hsep.1
      rwa [hΛ_down_eq σ hsep.1.2, hEφ] at this
    -- Upper bound: E(σ) ≤ E(pureState φ) = 0 via 1-round LQCC preparing σ from any state
    let KA := Fintype.card (Fin M × a)
    let KB := Fintype.card b
    let eqA : Fin KA ≃ Fin M × a := (Fintype.equivFin (Fin M × a)).symm
    let eqB : Fin KB ≃ b := (Fintype.equivFin b).symm
    let V : Unit → Fin KA → Matrix a a ℂ := fun _ idx =>
      Matrix.of (fun x y => if y = (eqA idx).2 then
        ((Real.sqrt (p (eqA idx).1) : ℝ) : ℂ) * u (eqA idx).1 x else 0)
    let W : Unit × Fin KA → Fin KB → Matrix b b ℂ := fun h j =>
      Matrix.of (fun x y => if y = eqB j then v (eqA h.2).1 x else 0)
    have hV : ∀ h : Unit, ∑ idx : Fin KA, (V h idx)ᴴ * V h idx = 1 := by
      intro _
      ext y₁ y₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, V]
      rw [eqA.sum_comp (fun t =>
        ∑ x : a, star (if y₁ = t.2 then ((Real.sqrt (p t.1) : ℝ) : ℂ) * u t.1 x else 0) *
          (if y₂ = t.2 then ((Real.sqrt (p t.1) : ℝ) : ℂ) * u t.1 x else 0))]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (k : Fin M) (x₀ : a),
          ∑ x : a, star (if y₁ = x₀ then ((Real.sqrt (p k) : ℝ) : ℂ) * u k x else 0) *
            (if y₂ = x₀ then ((Real.sqrt (p k) : ℝ) : ℂ) * u k x else 0) =
            if y₁ = x₀ ∧ y₂ = x₀ then (p k : ℂ) else 0 := by
        intro k x₀
        by_cases h1 : y₁ = x₀ <;> by_cases h2 : y₂ = x₀
        · simp only [h1, h2, ↓reduceIte, and_self, star_mul']
          have hsq : star ((Real.sqrt (p k) : ℝ) : ℂ) * ((Real.sqrt (p k) : ℝ) : ℂ) = (p k : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (hp_nn k)]
          have hpull : ∀ x : a,
              star ((Real.sqrt (p k) : ℝ) : ℂ) * star (u k x) *
                (((Real.sqrt (p k) : ℝ) : ℂ) * u k x) =
              (p k : ℂ) * (star (u k x) * u k x) := by
            intro x
            calc star ((Real.sqrt (p k) : ℝ) : ℂ) * star (u k x) *
                  (((Real.sqrt (p k) : ℝ) : ℂ) * u k x)
              _ = (star ((Real.sqrt (p k) : ℝ) : ℂ) * ((Real.sqrt (p k) : ℝ) : ℂ)) *
                    (star (u k x) * u k x) := by ring
              _ = (p k : ℂ) * (star (u k x) * u k x) := by rw [hsq]
          simp_rw [hpull, ← Finset.mul_sum]
          rw [isUnitVec_sum_star_mul (hu k), mul_one]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      by_cases h12 : y₁ = y₂
      · subst h12
        simp only [and_self, ↓reduceIte]
        have hinner : ∀ x₀ : a, ∑ k : Fin M, (if y₁ = x₀ then (p k : ℂ) else 0) =
            if y₁ = x₀ then ∑ k : Fin M, (p k : ℂ) else 0 := fun x₀ => by
          split_ifs <;> simp
        simp_rw [hinner]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
      · simp only [h12, ↓reduceIte]
        refine Finset.sum_eq_zero fun x₀ _ => Finset.sum_eq_zero fun k _ => ?_
        have : ¬ (y₁ = x₀ ∧ y₂ = x₀) := fun ⟨a1, a2⟩ => h12 (a1.trans a2.symm)
        simp [this]
    have hW : ∀ h : Unit × Fin KA, ∑ j : Fin KB, (W h j)ᴴ * W h j = 1 := by
      intro h
      ext y₁ y₂
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply, W]
      have hterm : ∀ j : Fin KB,
          ∑ x : b, star (if y₁ = eqB j then v (eqA h.2).1 x else 0) *
            (if y₂ = eqB j then v (eqA h.2).1 x else 0) =
            if y₁ = eqB j ∧ y₂ = eqB j then 1 else 0 := by
        intro j
        by_cases h1 : y₁ = eqB j <;> by_cases h2 : y₂ = eqB j
        · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul (hv (eqA h.2).1)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [hterm]
      rw [eqB.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
      by_cases h12 : y₁ = y₂
      · subst h12; simp
      · simp [h12, Ne.symm h12]
    let K : (Unit × Fin KA) × Fin KB → Matrix (a × b) (a × b) ℂ :=
      fun t => ((1 : Matrix a a ℂ) ⊗ₖ W t.1 t.2) *
        ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
    have hFam : LQCCFamily a b 1 a b ((Unit × Fin KA) × Fin KB) K :=
      LQCCFamily.round LQCCFamily.start KA KB V W hV hW
    let Λ_up : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ :=
      fun τ => ∑ t, K t * τ * (K t)ᴴ
    have hΛ_up_eq : Λ_up (pureState φ) = σ := by
      have hK_entry : ∀ (t : (Unit × Fin KA) × Fin KB) (x y : a × b),
          K t x y = if y = ((eqA t.1.2).2, eqB t.2) then
            ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) * (u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2)
          else 0 := by
        intro t x y
        simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, V, W, Matrix.of_apply]
        rw [Fintype.sum_prod_type]
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
        by_cases h1 : y.1 = (eqA t.1.2).2 <;> by_cases h2 : y.2 = eqB t.2 <;>
          simp [Prod.ext_iff, h1, h2]; ring
      rw [hσ_eq]
      ext x y
      simp only [Λ_up, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, pureState, Matrix.vecMulVec_apply, Pi.star_apply, hK_entry]
      have hterm : ∀ t : (Unit × Fin KA) × Fin KB,
          ∑ z₂ : a × b,
            (∑ z₁ : a × b,
              (if z₁ = ((eqA t.1.2).2, eqB t.2) then
                ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                  (u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2) else 0) *
                (φ z₁ * star (φ z₂))) *
              star (if z₂ = ((eqA t.1.2).2, eqB t.2) then
                ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                  (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2) else 0) =
            (φ ((eqA t.1.2).2, eqB t.2) * star (φ ((eqA t.1.2).2, eqB t.2))) *
              ((p (eqA t.1.2).1 : ℂ) *
                ((u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2) *
                  star (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2))) := by
        intro t
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hstar : ∀ z₂ : a × b,
            star (if z₂ = ((eqA t.1.2).2, eqB t.2) then
              ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2) else 0) =
            if z₂ = ((eqA t.1.2).2, eqB t.2) then
              ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                star (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2) else 0 := by
          intro z₂; split_ifs <;> simp [star_mul']
        simp_rw [hstar]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsq : ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
            ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) = (p (eqA t.1.2).1 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn _)]
        calc ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
              (u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2) *
              (φ ((eqA t.1.2).2, eqB t.2) * star (φ ((eqA t.1.2).2, eqB t.2))) *
              (((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                star (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2))
          _ = (φ ((eqA t.1.2).2, eqB t.2) * star (φ ((eqA t.1.2).2, eqB t.2))) *
                ((((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ) *
                  ((Real.sqrt (p (eqA t.1.2).1) : ℝ) : ℂ)) *
                ((u (eqA t.1.2).1 x.1 * v (eqA t.1.2).1 x.2) *
                  star (u (eqA t.1.2).1 y.1 * v (eqA t.1.2).1 y.2))) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_unique]
      rw [eqA.sum_comp (fun q => ∑ j : Fin KB,
        (φ (q.2, eqB j) * star (φ (q.2, eqB j))) *
          ((p q.1 : ℂ) * ((u q.1 x.1 * v q.1 x.2) * star (u q.1 y.1 * v q.1 y.2))))]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpull : ∀ x₀ : a, ∑ j : Fin KB,
          (φ (x₀, eqB j) * star (φ (x₀, eqB j))) *
            ((p k : ℂ) * ((u k x.1 * v k x.2) * star (u k y.1 * v k y.2))) =
          (∑ y₀ : b, φ (x₀, y₀) * star (φ (x₀, y₀))) *
            ((p k : ℂ) * ((u k x.1 * v k x.2) * star (u k y.1 * v k y.2))) := by
        intro x₀
        rw [← Finset.sum_mul, eqB.sum_comp (fun y₀ => φ (x₀, y₀) * star (φ (x₀, y₀)))]
      simp_rw [hpull, ← Finset.sum_mul]
      have hprod : ∑ x₀ : a, ∑ y₀ : b, φ (x₀, y₀) * star (φ (x₀, y₀)) =
          ∑ z : a × b, φ z * star (φ z) :=
        (Fintype.sum_prod_type (fun z : a × b => φ z * star (φ z))).symm
      rw [hprod]
      have htr : ∑ z : a × b, φ z * star (φ z) = 1 := by
        simpa [Matrix.trace, Matrix.diag, pureState, Matrix.vecMulVec_apply] using
          pureState_trace_of_unit hφ_unit
      rw [htr, one_mul]
    have hup : E σ ≤ 0 := by
      have := hE2 Λ_up (pureState φ)
        ⟨1, (Unit × Fin KA) × Fin KB, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩
        (pureState_isDensityOperator hφ_unit)
      rwa [hΛ_up_eq, hEφ] at this
    exact le_antisymm hup hlow
  · -- nonneg + E6prime E → E0 E
    intro hnonneg hE6 a b _ _ _ _ σ hsep
    rcases separable_finite_convex_comb hsep with ⟨M, p, u, v, hp_nn, hp_sum, hu, hv, hσ_eq⟩
    have hlow : 0 ≤ E σ := hnonneg σ hsep.1
    have hup : E σ ≤ ∑ k : Fin M, p k * E (pureState (fun z => u k z.1 * v k z.2)) :=
      hE6 σ (Fin M) p (fun k z => u k z.1 * v k z.2) hsep.1 hp_nn hp_sum
        (fun k => isUnitVec_prod (hu k) (hv k)) hσ_eq
    have hzero : ∑ k : Fin M, p k * E (pureState (fun z => u k z.1 * v k z.2)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h0 _ (isUnitVec_prod (hu k) (hv k)) (pureState_prod_isSeparable (u k) (v k) (hu k) (hv k)),
        mul_zero]
    rw [hzero] at hup
    exact le_antisymm hup hlow

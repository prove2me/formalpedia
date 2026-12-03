-- Prove2me | solution 1 for ConstDepthUnitary.sampling_commutator_le
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:14:12.558162+00:00
-- url     : https://prove2.me/submissions/56a19a06-3199-48de-a72e-b3f94accda1a

import Mathlib
import Definitions.hex_a5.hex_2e.Def_ConstDepthUnitary_FHat
import Definitions.hex_4a.hex_7d.Def_ConstDepthUnitary_contF
import Definitions.hex_be.hex_b6.Def_ConstDepthUnitary_sampShift
import Theorems.hex_66.hex_a9.Thm_ConstDepthUnitary_fHat_wSamp
open scoped SchwartzMap

set_option maxHeartbeats 4000000

namespace ConstDepthUnitary.SampCommAux

open MeasureTheory WithLp
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
open Matrix

/-! ### Lattice summability

The `ℓ^∞` lattice-summability lemmas below follow the accepted Prove2Me proof of
`SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace` (transplanted from the FLT repository). -/

/-- The integer vector `n` as a point of `Fin N → ℝ` (sup norm). -/
def intVec {N : ℕ} (n : Fin N → ℤ) : Fin N → ℝ := fun i => (n i : ℝ)

theorem coe_basisFun_equivFun_symm {N : ℕ} (n : Fin N → ℤ) :
    ((((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ).equivFun.symm n :
        Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))) : Fin N → ℝ) = intVec n := by
  classical
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, SetLike.val_smul, Module.Basis.restrictScalars_apply,
    Pi.basisFun_apply]
  ext j
  simp only [intVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [zsmul_eq_mul]

theorem finrank_span_basisFun {N : ℕ} :
    Module.finrank ℤ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) :
      Submodule ℤ (Fin N → ℝ)) = N := by
  simpa using Module.finrank_eq_card_basis ((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ)

theorem summable_norm_intVec_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => ‖intVec n‖⁻¹ ^ k := by
  have hfin : Module.finrank ℤ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) :
      Submodule ℤ (Fin N → ℝ)) < k := by
    rw [finrank_span_basisFun]; exact hk
  have hL : Summable fun z : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) =>
      ‖(z : Fin N → ℝ)‖⁻¹ ^ k :=
    ZLattice.summable_norm_pow_inv (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N)))) k hfin
  have := ((((Pi.basisFun ℝ (Fin N)).restrictScalars ℤ).equivFun.toEquiv.symm.summable_iff
    (f := fun z : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin N))) =>
      ‖(z : Fin N → ℝ)‖⁻¹ ^ k))).mpr hL
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv_symm]
  congr 2
  exact congrArg norm (coe_basisFun_equivFun_symm n)

theorem summable_one_add_norm_intVec_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => (1 + ‖intVec n‖)⁻¹ ^ k := by
  have hsum := summable_norm_intVec_inv_pow (N := N) hk
  refine Summable.of_norm_bounded_eventually (g := fun n => ‖intVec n‖⁻¹ ^ k) hsum ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (s := {(0 : Fin N → ℤ)}) (Set.finite_singleton _) ?_
  intro n hn
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hne
  apply hn
  have hne0 : intVec n ≠ 0 := by
    intro h; apply hne; ext i
    have := congrFun h i
    simpa [intVec] using this
  have h1 : (1 + ‖intVec n‖)⁻¹ ^ k ≤ ‖intVec n‖⁻¹ ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ (norm_pos_iff.mpr hne0) (by linarith [norm_nonneg (intVec n)])
  rw [Real.norm_of_nonneg (by positivity)]
  exact h1

/-- The sup norm of `n` is at most the Euclidean norm of `latticePt n`. -/
theorem norm_intVec_le {N : ℕ} (n : Fin N → ℤ) : ‖intVec n‖ ≤ ‖latticePt n‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have := PiLp.norm_apply_le (latticePt n) i
  simpa [latticePt, intVec] using this

theorem summable_one_add_norm_latticePt_inv_pow {N k : ℕ} (hk : N < k) :
    Summable fun n : Fin N → ℤ => (1 + ‖latticePt n‖)⁻¹ ^ k := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_one_add_norm_intVec_inv_pow (N := N) hk)
  apply pow_le_pow_left₀ (by positivity)
  exact inv_anti₀ (by positivity) (by linarith [norm_intVec_le n])

/-- A Schwartz function is absolutely summable along every translate of the integer lattice. -/
theorem summable_norm_schwartz_add_latticePt {N : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) :
    Summable fun n : Fin N → ℤ => ‖g (x + latticePt n)‖ := by
  set k := N + 1
  set C := (2 : ℝ) ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  have hsum := summable_one_add_norm_latticePt_inv_pow (N := N) (k := k) (Nat.lt_succ_self _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (hsum.mul_left (C * (1 + ‖x‖) ^ k))
  have hdecay := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl g (x + latticePt n)
  rw [norm_iteratedFDeriv_zero] at hdecay
  have huni : 1 + ‖latticePt n‖ ≤ (1 + ‖x‖) * (1 + ‖x + latticePt n‖) := by
    have h1 : ‖latticePt n‖ ≤ ‖x‖ + ‖x + latticePt n‖ := by
      calc ‖latticePt n‖ = ‖x + latticePt n - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + latticePt n‖ + ‖x‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖x + latticePt n‖ := add_comm _ _
    have h2 : 0 ≤ ‖x + latticePt n‖ := norm_nonneg _
    have h3 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hpos' : (0 : ℝ) < (1 + ‖latticePt n‖) ^ k := pow_pos (by positivity) _
  rw [mul_assoc, inv_pow, ← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ hpos']
  calc ‖g (x + latticePt n)‖ * (1 + ‖latticePt n‖) ^ k
      ≤ ‖g (x + latticePt n)‖ * ((1 + ‖x‖) * (1 + ‖x + latticePt n‖)) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) huni k
    _ = (1 + ‖x‖) ^ k * ((1 + ‖x + latticePt n‖) ^ k * ‖g (x + latticePt n)‖) := by
        rw [mul_pow]; ring
    _ ≤ (1 + ‖x‖) ^ k * C := by
        apply mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = C * (1 + ‖x‖) ^ k := by ring

/-! ### Scaling -/

/-- Scaling by a nonzero real as a continuous linear equivalence. -/
noncomputable def scaleEquiv {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 Δ hΔ)

theorem scaleEquiv_apply {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (x : EuclideanSpace ℝ (Fin N)) :
    scaleEquiv Δ hΔ x = Δ • x := by
  simp [scaleEquiv, Units.smul_def]

/-- The Schwartz function `u ↦ g (Δ • u)`. -/
noncomputable def scaleS {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scaleEquiv Δ hΔ) g

theorem scaleS_apply {N : ℕ} (Δ : ℝ) (hΔ : Δ ≠ 0) (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) : scaleS Δ hΔ g x = g (Δ • x) := by
  simp [scaleS, scaleEquiv_apply]

/-- Fourier transform of a dilation: `𝓕 (g (Δ • ·)) ξ = |Δ ^ N|⁻¹ • 𝓕 g (Δ⁻¹ • ξ)`. -/
theorem fourier_comp_smul {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℂ) (Δ : ℝ) (hΔ : Δ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    𝓕 (fun u => g (Δ • u)) ξ = |(Δ ^ N)⁻¹| • 𝓕 g (Δ⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h : (fun v : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪v, ξ⟫) • g (Δ • v)) =
      fun v => (fun y : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪y, Δ⁻¹ • ξ⟫) • g y) (Δ • v) := by
    funext v
    simp only
    congr 3
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
  rw [h]
  have := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
    (fun y : EuclideanSpace ℝ (Fin N) => 𝐞 (-⟪y, Δ⁻¹ • ξ⟫) • g y) Δ
  rw [finrank_euclideanSpace_fin] at this
  exact this

/-- `contF` in terms of Mathlib's `𝓕` (which has `2π` in the exponent). -/
theorem contF_eq_fourier {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℂ) (v : EuclideanSpace ℝ (Fin N)) :
    contF g v = (((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ • v) := by
  rw [contF, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  congr 2
  rw [real_inner_smul_right]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp

/-! ### Summability along scaled, shifted lattices -/

theorem summable_norm_schwartz_add_smul_latticePt {N : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) (c : ℝ) (hc : c ≠ 0) :
    Summable fun n : Fin N → ℤ => ‖g (x + c • latticePt n)‖ := by
  have h := summable_norm_schwartz_add_latticePt (scaleS c hc g) (c⁻¹ • x)
  refine h.congr fun n => ?_
  rw [scaleS_apply, smul_add, smul_inv_smul₀ hc]

theorem summable_norm_contF_add_smul_latticePt {N : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (x : EuclideanSpace ℝ (Fin N)) (c : ℝ) (hc : c ≠ 0) :
    Summable fun n : Fin N → ℤ => ‖contF ψ (x + c • latticePt n)‖ := by
  have hπ : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h := (summable_norm_schwartz_add_smul_latticePt (𝓕 ψ) ((2 * Real.pi)⁻¹ • x)
    ((2 * Real.pi)⁻¹ * c) (mul_ne_zero hπ hc)).mul_left
      ‖(((2 * Real.pi) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)‖
  refine h.congr fun n => ?_
  rw [contF_eq_fourier, norm_mul, smul_add, smul_smul, SchwartzMap.fourier_coe]

/-! ### Unitarity of `F̂` -/

theorem sqrt_spacing_sq {K : ℕ} (hK0 : 0 < K) :
    (K : ℝ) * (Real.sqrt (2 * Real.pi / K) * Real.sqrt (2 * Real.pi / K)) = 2 * Real.pi := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  rw [Real.mul_self_sqrt (by positivity)]
  field_simp

/-- One-dimensional character orthogonality on the grid. -/
theorem sum_grid_char {K : ℕ} (hK0 : 0 < K) (b b' : Fin K) :
    ∑ a : Fin K, Complex.exp (-Complex.I *
        ((alpha K ((a : ℕ) : ℤ) * (alpha K ((b' : ℕ) : ℤ) - alpha K ((b : ℕ) : ℤ)) : ℝ) : ℂ)) =
      if b = b' then (K : ℂ) else 0 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  by_cases hbb : b = b'
  · subst hbb
    simp
  rw [if_neg hbb]
  set d : ℤ := ((b' : ℕ) : ℤ) - ((b : ℕ) : ℤ) with hd
  have hsq := sqrt_spacing_sq hK0
  set Δ := Real.sqrt (2 * Real.pi / K) with hΔ
  have hθ : ∀ a : Fin K, (alpha K ((a : ℕ) : ℤ) * (alpha K ((b' : ℕ) : ℤ) - alpha K ((b : ℕ) : ℤ))
      : ℝ) = 2 * Real.pi / K * (((a : ℕ) : ℝ) - ((K : ℝ) - 1) / 2) * (d : ℝ) := by
    intro a
    have hΔ2 : Δ * Δ = 2 * Real.pi / K := Real.mul_self_sqrt (by positivity)
    calc (alpha K ((a : ℕ) : ℤ) * (alpha K ((b' : ℕ) : ℤ) - alpha K ((b : ℕ) : ℤ)) : ℝ)
        = (((a : ℕ) : ℝ) - ((K : ℝ) - 1) / 2) * (((b' : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * (Δ * Δ) := by
          simp only [alpha]; rw [← hΔ]; push_cast; ring
      _ = _ := by rw [hΔ2, hd]; push_cast; ring
  set x : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * (d : ℂ) / K) with hx
  set C : ℂ := Complex.exp (Real.pi * Complex.I * ((K : ℂ) - 1) * (d : ℂ) / K) with hC
  have hterm : ∀ a : Fin K, Complex.exp (-Complex.I *
      ((alpha K ((a : ℕ) : ℤ) * (alpha K ((b' : ℕ) : ℤ) - alpha K ((b : ℕ) : ℤ)) : ℝ) : ℂ)) =
      C * x ^ (a : ℕ) := by
    intro a
    rw [hθ, hx, hC, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => x ^ i) K]
  have hx1 : x ≠ 1 := by
    intro h1
    rw [hx, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    have hπI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((-d : ℤ) : ℂ) = ((n * K : ℤ) : ℂ) := by
      push_cast
      field_simp at hn
      linear_combination hn
    have h3 : -d = n * K := by exact_mod_cast h2
    have hb1 := b.2
    have hb2 := b'.2
    have hdne : d ≠ 0 := by
      intro h0; apply hbb; ext; omega
    have hlt : -(K : ℤ) < d ∧ d < K := by omega
    have hn0 : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with h | h
      · nlinarith
      · nlinarith
    rw [hn0, zero_mul] at h3
    omega
  rw [geom_sum_eq hx1]
  have hxK : x ^ K = 1 := by
    rw [hx, ← Complex.exp_nat_mul]
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    rw [show (K : ℂ) * (-(2 * Real.pi * Complex.I) * (d : ℂ) / K) =
        ((-d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [hxK, sub_self, zero_div, mul_zero]

theorem FHat_orth {N K : ℕ} (hK0 : 0 < K) (w w' : Fin N → Fin K) :
    ∑ u, star (FHat N K u w) * FHat N K u w' = if w = w' then 1 else 0 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hK0
  set c : ℝ := (K : ℝ) ^ (-(N : ℝ) / 2) with hc
  have hcc : c * c = ((K : ℝ) ^ N)⁻¹ := by
    rw [hc, ← Real.rpow_add hK, show -(N : ℝ) / 2 + -(N : ℝ) / 2 = -(N : ℝ) by ring,
      Real.rpow_neg hK.le, Real.rpow_natCast]
  have hpt : ∀ u : Fin N → Fin K, star (FHat N K u w) * FHat N K u w' =
      ((c * c : ℝ) : ℂ) * ∏ j, Complex.exp (-Complex.I *
        ((alpha K ((u j : ℕ) : ℤ) * (alpha K ((w' j : ℕ) : ℤ) - alpha K ((w j : ℕ) : ℤ)) : ℝ) : ℂ)) := by
    intro u
    simp only [FHat, Matrix.of_apply, star_mul', ← hc]
    rw [← Complex.exp_sum, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    rw [show (((c * c : ℝ)) : ℂ) = (c : ℂ) * c by push_cast; ring]
    rw [show ∀ p q r s : ℂ, p * Complex.exp q * (r * Complex.exp s) = (p * r) * Complex.exp (q + s)
      by intros; rw [Complex.exp_add]; ring]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, dotProduct, alphaVec]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (j : Fin N) (a : Fin K) => Complex.exp (-Complex.I *
        ((alpha K ((a : ℕ) : ℤ) * (alpha K ((w' j : ℕ) : ℤ) - alpha K ((w j : ℕ) : ℤ)) : ℝ) : ℂ)))]
  simp_rw [sum_grid_char hK0]
  have hprod : (∏ j : Fin N, if w j = w' j then (K : ℂ) else 0) =
      if w = w' then (K : ℂ) ^ N else 0 := by
    by_cases h : w = w'
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  rw [hprod, hcc]
  split_ifs
  · push_cast
    have : (K : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hK0.ne')
    field_simp
  · simp

theorem FHat_unitary {N K : ℕ} (hK0 : 0 < K) : Matrix.conjTranspose (FHat N K) * FHat N K = 1 := by
  ext w w'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  exact FHat_orth hK0 w w'

theorem l2Norm_mulVec_of_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : Matrix.conjTranspose A * A = 1) (x : ι → ℂ) : l2Norm (A *ᵥ x) = l2Norm x := by
  unfold l2Norm
  have key : ∀ v : ι → ℂ, ((‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ : ℂ)) ^ 2 = v ⬝ᵥ star v := by
    intro v
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp] at this
    exact this.symm
  have h : ((‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ ι)‖ : ℂ)) ^ 2 =
      ((‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ : ℂ)) ^ 2 := by
    rw [key, key, Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hA, Matrix.one_mulVec, dotProduct_comm]
  have h' : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ ι)‖ ^ 2 =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-! ### Norm bounds -/

theorem l2Norm_le_sum {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    l2Norm v ≤ ∑ i, ‖v i‖ := by
  unfold l2Norm
  have : (WithLp.toLp 2 v : EuclideanSpace ℂ ι) = ∑ i, EuclideanSpace.single i (v i) := by
    ext j
    simp [PiLp.single_apply]
  rw [this]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [PiLp.norm_single]

theorem summable_l2Norm {N K : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℂ)
    (hg : ∀ w : Fin N → Fin K, Summable fun m : Fin N → ℤ => ‖sampShift K m g w‖) :
    Summable fun m : Fin N → ℤ => l2Norm (sampShift K m g) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => l2Norm_le_sum _) ?_
  exact summable_sum fun w _ => hg w

/-- Splitting off the `m = 0` term of a summable series over `ℤ^N`. -/
theorem tsum_eq_zero_add {N : ℕ} (f : (Fin N → ℤ) → ℂ) (hf : Summable f) :
    ∑' m, f m = f 0 + ∑' m : {m : Fin N → ℤ // m ≠ 0}, f m.1 := by
  rw [← hf.tsum_subtype_add_tsum_subtype_compl {0}, tsum_singleton]
  rfl

/-- `‖Σ_{m≠0} (−1)^{Σm} Samp^{(m)} g‖ ≤ Σ_{m≠0} ‖Samp^{(m)} g‖`. -/
theorem l2Norm_tail_le {N K : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℂ)
    (hs : Summable fun m : {m : Fin N → ℤ // m ≠ 0} => l2Norm (sampShift K m.1 g)) :
    l2Norm (fun w => ∑' m : {m : Fin N → ℤ // m ≠ 0},
        (-1 : ℂ) ^ (∑ j, m.1 j) * sampShift K m.1 g w) ≤
      ∑' m : {m : Fin N → ℤ // m ≠ 0}, l2Norm (sampShift K m.1 g) := by
  set V : {m : Fin N → ℤ // m ≠ 0} → EuclideanSpace ℂ (Fin N → Fin K) := fun m =>
    WithLp.toLp 2 (fun w => (-1 : ℂ) ^ (∑ j, m.1 j) * sampShift K m.1 g w) with hV
  have hnorm : ∀ m, ‖V m‖ = l2Norm (sampShift K m.1 g) := by
    intro m
    have : V m = ((-1 : ℂ) ^ (∑ j, m.1 j)) • (WithLp.toLp 2 (sampShift K m.1 g) :
        EuclideanSpace ℂ (Fin N → Fin K)) := by
      rw [hV]; ext w; simp
    rw [this, norm_smul, l2Norm, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul]
  have hVs : Summable fun m => ‖V m‖ := by simpa [hnorm] using hs
  have hsum : (WithLp.toLp 2 (fun w => ∑' m : {m : Fin N → ℤ // m ≠ 0},
        (-1 : ℂ) ^ (∑ j, m.1 j) * sampShift K m.1 g w) : EuclideanSpace ℂ (Fin N → Fin K)) =
      ∑' m, V m := by
    ext w
    have h := (EuclideanSpace.proj (𝕜 := ℂ) w).map_tsum hVs.of_norm
    change _ = (EuclideanSpace.proj (𝕜 := ℂ) w) (∑' m, V m)
    rw [h]
    simp [hV, EuclideanSpace.proj]
  unfold l2Norm
  rw [hsum]
  refine (norm_tsum_le_tsum_norm hVs).trans (le_of_eq ?_)
  exact tsum_congr hnorm

end ConstDepthUnitary.SampCommAux

open ConstDepthUnitary ConstDepthUnitary.SampCommAux in
theorem solution {N K : ℕ} (hK : Even K) (hK0 : 0 < K)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    Summable (fun m : {m : Fin N → ℤ // m ≠ 0} => l2Norm (sampShift K m.1 (contF ψ))) ∧
    Summable (fun m : {m : Fin N → ℤ // m ≠ 0} => l2Norm (sampShift K m.1 ψ)) ∧
    l2Norm ((FHat N K).mulVec (sampShift K 0 ψ) - sampShift K 0 (contF ψ)) ≤
      ∑' m : {m : Fin N → ℤ // m ≠ 0}, l2Norm (sampShift K m.1 (contF ψ)) +
        ∑' m : {m : Fin N → ℤ // m ≠ 0}, l2Norm (sampShift K m.1 ψ) := by
  have hL0 : (2 * gridL K) ≠ 0 := by
    have : (0:ℝ) < K := by exact_mod_cast hK0
    unfold gridL; positivity
  have hψ : ∀ w : Fin N → Fin K, Summable fun m : Fin N → ℤ => ‖sampShift K m ψ w‖ :=
    fun w => summable_norm_schwartz_add_smul_latticePt ψ (gridPt K w) _ hL0
  have hF : ∀ w : Fin N → Fin K, Summable fun m : Fin N → ℤ => ‖sampShift K m (contF ψ) w‖ :=
    fun w => summable_norm_contF_add_smul_latticePt ψ (gridPt K w) _ hL0
  have hsF := (summable_l2Norm (K := K) _ hF).subtype {m | m ≠ 0}
  have hsψ := (summable_l2Norm (K := K) _ hψ).subtype {m | m ≠ 0}
  refine ⟨hsF, hsψ, ?_⟩
  obtain ⟨h1, h2, h3⟩ := fHat_wSamp hK hK0 ψ
  -- the tails
  set Rψ : (Fin N → Fin K) → ℂ := fun w => ∑' m : {m : Fin N → ℤ // m ≠ 0},
    (-1 : ℂ) ^ (∑ j, m.1 j) * sampShift K m.1 ψ w with hRψ
  set RF : (Fin N → Fin K) → ℂ := fun w => ∑' m : {m : Fin N → ℤ // m ≠ 0},
    (-1 : ℂ) ^ (∑ j, m.1 j) * sampShift K m.1 (contF ψ) w with hRF
  have hWψ : wSamp K ψ = sampShift K 0 ψ + Rψ := by
    funext w
    rw [wSamp, tsum_eq_zero_add _ (h1 w)]
    simp [hRψ]
  have hWF : wSamp K (contF ψ) = sampShift K 0 (contF ψ) + RF := by
    funext w
    rw [wSamp, tsum_eq_zero_add _ (h2 w)]
    simp [hRF]
  have hcomm : (FHat N K).mulVec (wSamp K ψ) = wSamp K (contF ψ) := funext h3
  rw [hWψ, hWF, Matrix.mulVec_add] at hcomm
  have hD : (FHat N K).mulVec (sampShift K 0 ψ) - sampShift K 0 (contF ψ) =
      RF - (FHat N K).mulVec Rψ := by
    linear_combination hcomm
  rw [hD]
  calc l2Norm (RF - (FHat N K).mulVec Rψ)
      ≤ l2Norm RF + l2Norm ((FHat N K).mulVec Rψ) := by
        unfold l2Norm
        rw [WithLp.toLp_sub]
        exact norm_sub_le _ _
    _ = l2Norm RF + l2Norm Rψ := by rw [l2Norm_mulVec_of_unitary _ (FHat_unitary hK0)]
    _ ≤ _ := add_le_add (l2Norm_tail_le _ hsF) (l2Norm_tail_le _ hsψ)

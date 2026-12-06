-- Prove2me | Definitions.hex_67.hex_43.Def_RNotes_PartII_Chapter03_Entry_3_4_2_GenericTauConvergence
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_GenericTauConvergence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:33:04.343302+00:00
-- url     : https://prove2.me/theorems/6743029b-2dca-51f8-aaf2-1351c91a54fa
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_GenericTauConvergence
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_GenericTauConvergence` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_GenericTauConvergence of the rnote repository at 10f18208.

import Definitions.hex_27.hex_96.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointTerms

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: generic-τ convergence to the bilateral endpoint

The homogeneous Watson identity at generic `τ ≠ 0` is algebraically
identical to its endpoint value when the only τ-dependent coordinate
`t = -τ Q^N` is set to zero.  As `N → ∞`, `t → 0` and the generic-τ
coefficients converge pointwise to the endpoint coefficients.

This file proves the pointwise convergence and the uniform correction
bounds that together supply the dominated convergence argument.  The
key fact is that the **only** τ-dependence in the homogeneous Watson
coefficients enters through two factors:

1. `scaledInverseParameterDeformation Q 1 t k` in the numerator, and
2. `Upstream.finiteQPoch (s*Q*t) Q k` in the denominator (8φ7) or
   `scaledInverseParameterDeformation Q C t k` in the denominator (4φ3).

Both factors are **polynomial** in `t`, hence continuous, and their
values at `t = 0` are already recorded in `EndpointTerms.lean`.
-/

open Filter Topology

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes

/-! ## The homogeneous coordinate vanishes -/

/-- The homogeneous polynomial coordinate `t = -τ Q^N` tends to zero
as `N → ∞` on the chapter disk.  This is the single convergence fact
from which all pointwise generic-τ limits follow. -/
theorem tendsto_centeredHomogeneousParameter_zero
    (q τ : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => centeredHomogeneousParameter q τ N)
      atTop (𝓝 0) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hpow : Tendsto (fun N : ℕ => (q ^ 2) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hmul : Tendsto (fun N : ℕ => -τ * (q ^ 2) ^ N) atTop (𝓝 (-τ * 0)) :=
    tendsto_const_nhds.mul hpow
  simp only [mul_zero] at hmul
  exact hmul.congr (fun _ => rfl)

/-! ## Pointwise convergence of the scaled deformation -/

/-- The scaled inverse-parameter deformation is continuous in its
homogeneous coordinate at zero, so it converges along any sequence
tending to zero.  At generic τ, the coordinate `t_N = -τ Q^N` tends
to zero, and the deformation converges to its endpoint value. -/
theorem tendsto_scaledInverseParameterDeformation_endpoint
    (Q C : ℂ) (q τ : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto
      (fun N : ℕ => scaledInverseParameterDeformation Q C
        (centeredHomogeneousParameter q τ N) k)
      atTop
      (𝓝 (scaledInverseParameterDeformation Q C 0 k)) := by
  exact (continuous_scaledInverseParameterDeformation_parameter Q C k).continuousAt.tendsto.comp
    (tendsto_centeredHomogeneousParameter_zero q τ hq)

/-- The finite q-Pochhammer `(s Q t; Q)_k` at `t = -τ Q^N` converges
to `(0; Q)_k = 1` as `N → ∞`.  This handles the moving lower
parameter in the homogeneous `8φ7` coefficient. -/
theorem tendsto_finiteQPoch_homogeneous_endpoint
    (s Q q τ : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto
      (fun N : ℕ => Upstream.finiteQPoch
        (s * Q * centeredHomogeneousParameter q τ N) Q k)
      atTop
      (𝓝 (Upstream.finiteQPoch 0 Q k)) := by
  have hparam : Tendsto
      (fun N : ℕ => s * Q * centeredHomogeneousParameter q τ N)
      atTop (𝓝 (s * Q * 0)) :=
    tendsto_const_nhds.mul (tendsto_centeredHomogeneousParameter_zero q τ hq)
  simp only [mul_zero] at hparam
  exact (continuous_finiteQPoch_parameter Q k).continuousAt.tendsto.comp hparam

/-! ## Quadratic decay of the left-correction parameter

The key to Step 1 of the capstone: the τ-dependent parameter in the
left Cauchy correction is `c Q^N × t_N = c Q^N × (-τ Q^N) = -c τ Q^{2N}`.
This vanishes **quadratically** in Q^N, much faster than the linear
Q^N decay of the homogeneous coordinate itself.  As a result, the
inverse-parameter deformation at this scaled argument converges to its
endpoint value at the same exponential rate as the τ-independent
corrections used in the existing endpoint DCT. -/

/-- The product `c Q^N × centeredHomogeneousParameter q τ N` decays like
`Q^{2N}` — quadratically faster than `Q^N`.  This is the scaled
parameter that controls the left Cauchy correction at generic τ. -/
theorem tendsto_quadraticParameter_zero
    (c q τ : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => c * (q ^ 2) ^ N *
        centeredHomogeneousParameter q τ N)
      atTop (𝓝 0) := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hQ2 : ‖(q ^ 2) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hQ (by norm_num)
  have h2N : Tendsto (fun N : ℕ => ((q ^ 2) ^ 2) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ2
  have hrewrite : ∀ N : ℕ,
      c * (q ^ 2) ^ N * centeredHomogeneousParameter q τ N =
        -c * τ * ((q ^ 2) ^ 2) ^ N := by
    intro N
    unfold centeredHomogeneousParameter
    rw [show (q ^ 2) ^ 2 = (q ^ 2) * (q ^ 2) from sq (q ^ 2),
      mul_pow, ← pow_mul]
    ring
  have hmul : Tendsto (fun N : ℕ => -c * τ * ((q ^ 2) ^ 2) ^ N)
      atTop (𝓝 0) := by
    have hfinal : Tendsto (fun N : ℕ => (-c * τ) * ((q ^ 2) ^ 2) ^ N)
        atTop (𝓝 ((-c * τ) * 0)) :=
      tendsto_const_nhds.mul h2N
    simp only [mul_zero] at hfinal
    exact hfinal
  exact hmul.congr (fun N => (hrewrite N).symm)

/-- The scaled inverse-parameter deformation at the quadratically
decaying left-correction parameter converges to its endpoint value. -/
theorem tendsto_leftCorrectionDeformation_endpoint
    (Q C c q τ : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto
      (fun N : ℕ => scaledInverseParameterDeformation Q C
        (c * (q ^ 2) ^ N * centeredHomogeneousParameter q τ N) n)
      atTop
      (𝓝 (scaledInverseParameterDeformation Q C 0 n)) := by
  have hparam := tendsto_quadraticParameter_zero c q τ hq
  exact (continuous_scaledInverseParameterDeformation_parameter Q C n).continuousAt.tendsto.comp
    hparam

/-! ## Endpoint nonvanishing -/

/-- The endpoint value `scaledInverseParameterDeformation Q C 0 k = (-C)^k Q^{k choose 2}`
is nonzero when `C` and `Q` are both nonzero. -/
theorem scaledInverseParameterDeformation_at_zero_ne_zero
    (Q C : ℂ) (k : ℕ) (hC : C ≠ 0) (hQ : Q ≠ 0) :
    scaledInverseParameterDeformation Q C 0 k ≠ 0 := by
  rw [scaledInverseParameterDeformation_at_zero]
  exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC)) (pow_ne_zero _ hQ)

/-! ## Ratio convergence for the deformation correction

The ratio `scaledInverseParameterDeformation Q C t k / scaledInverseParameterDeformation Q C 0 k`
measures the correction between the generic-τ term and its endpoint.
When `t → 0` and the endpoint value is nonzero, this ratio → 1. -/

/-- When the endpoint value `scaledInverseParameterDeformation Q C 0 k` is
nonzero, the ratio to the generic-τ value at `t_N = -τ Q^N` tends to 1. -/
theorem tendsto_deformationRatio_one
    (Q C q τ : ℂ) (hq : ‖q‖ < 1) (k : ℕ)
    (hend : scaledInverseParameterDeformation Q C 0 k ≠ 0) :
    Tendsto
      (fun N : ℕ => scaledInverseParameterDeformation Q C
          (centeredHomogeneousParameter q τ N) k /
        scaledInverseParameterDeformation Q C 0 k)
      atTop (𝓝 1) := by
  have htendsto := tendsto_scaledInverseParameterDeformation_endpoint
    Q C q τ hq k
  rw [show (1 : ℂ) = scaledInverseParameterDeformation Q C 0 k /
    scaledInverseParameterDeformation Q C 0 k from (div_self hend).symm]
  exact htendsto.div tendsto_const_nhds hend

/-- The analogous ratio for the quadratically decaying left-correction
parameter `c Q^N × t_N = -c τ Q^{2N}`. -/
theorem tendsto_leftDeformationRatio_one
    (Q C c q τ : ℂ) (hq : ‖q‖ < 1) (n : ℕ)
    (hend : scaledInverseParameterDeformation Q C 0 n ≠ 0) :
    Tendsto
      (fun N : ℕ => scaledInverseParameterDeformation Q C
          (c * (q ^ 2) ^ N * centeredHomogeneousParameter q τ N) n /
        scaledInverseParameterDeformation Q C 0 n)
      atTop (𝓝 1) := by
  have htendsto := tendsto_leftCorrectionDeformation_endpoint
    Q C c q τ hq n
  rw [show (1 : ℂ) = scaledInverseParameterDeformation Q C 0 n /
    scaledInverseParameterDeformation Q C 0 n from (div_self hend).symm]
  exact htendsto.div tendsto_const_nhds hend

end RNotes.PartII.Chapter03.Entry_3_4_2



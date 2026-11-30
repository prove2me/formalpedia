-- Prove2me | Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:01:46.763711+00:00
-- url     : https://prove2.me/theorems/bfc62cb0-b72f-4f26-b665-05f4e124d311
-- title:
--   Second Derivative Of Eventually Eq
-- statement:
--   Definitions and structural lemmas for Second Derivative Of Eventually Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/SecondDerivativeOfEventuallyEq.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
namespace PositivityTheory.Xgp.fib_hess
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
structure J (f : E → ℝ) (z : E) (v : ℝ) (L : E → ℝ) (B : E → E → ℝ) : Prop where
  cd : ContDiffAt ℝ 2 f z
  val : f z = v
  d1 : ∀ u, fderiv ℝ f z u = L u
  d2 : ∀ u w, fderiv ℝ (fderiv ℝ f) z u w = B u w
theorem hasD {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) (w : E) :
    HasFDerivAt (fun y => fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) z)) z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf.fderiv_right (m := 1) (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
    (h1.differentiableAt (by norm_num)).hasFDerivAt
theorem evD {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
theorem hasFDerivAt_of_contDiffAt_two {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) : HasFDerivAt f (fderiv ℝ f z) z :=
  (hf.differentiableAt (by norm_num)).hasFDerivAt
theorem second_derivative_of_eventually_eq {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) {w : E} {k : E → ℝ} {k' : E →L[ℝ] ℝ}
    (he : (fun y => fderiv ℝ f y w) =ᶠ[𝓝 z] k) (hk : HasFDerivAt k k' z) (u : E) :
    fderiv ℝ (fderiv ℝ f) z u w = k' u := by
  have := (hasD hf w).unique (hk.congr_of_eventuallyEq he)
  rw [← this]; rfl
theorem J.log {f : E → ℝ} {z : E} {v : ℝ} {L : E → ℝ} {B : E → E → ℝ}
    (hf : J f z v L B) (hv : v ≠ 0) :
    J (fun y => Real.log (f y)) z (Real.log v) (fun u => v⁻¹ * L u)
      (fun u w => v⁻¹ * B u w - L u * L w / v ^ 2) := by
  have hz : f z ≠ 0 := by rw [hf.val]; exact hv
  have hc : ContDiffAt ℝ 2 (fun y => Real.log (f y)) z := hf.cd.log hz
  refine ⟨hc, by rw [hf.val], fun u => ?_, fun u w => ?_⟩
  · have := ((hasFDerivAt_of_contDiffAt_two hf.cd).log hz).fderiv
    rw [this]; simp [hf.d1, hf.val]
  · have he : (fun y => fderiv ℝ (fun y => Real.log (f y)) y w) =ᶠ[𝓝 z]
        fun y => (f y)⁻¹ * fderiv ℝ f y w := by
      filter_upwards [evD hf.cd, hf.cd.continuousAt.eventually_ne hz] with y h1 h2
      rw [(h1.hasFDerivAt.log h2).fderiv]; simp
    have hi : HasFDerivAt (fun y => (f y)⁻¹) ((-((f z) ^ 2)⁻¹) • fderiv ℝ f z) z :=
      (hasDerivAt_inv hz).comp_hasFDerivAt z (hasFDerivAt_of_contDiffAt_two hf.cd)
    rw [second_derivative_of_eventually_eq hc he (hi.fun_mul (hasD hf.cd w))]
    simp [hf.d1, hf.d2, hf.val]
    ring
end PositivityTheory.Xgp.fib_hess



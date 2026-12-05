-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.lastExitPositiveInitialWeightedPotentialV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:43.116699+00:00
-- url     : https://prove2.me/submissions/47e77f91-4c06-45e1-b2f2-e225fbe5aef0

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_54.hex_d6.Thm_Kyprianou_Ch08_StageB_scaleResolventConvolutionIdentityV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (ψ U V : ℝ → ℝ) (d q y : ℝ)
    (hq : 0 < q) (hy : 0 < y) (hU : IsQScale ψ 0 U) (hV : IsQScale ψ q V)
    (hDom : ∀ p : ℝ, 0 ≤ p → IsScaleTransformDomainBridge ψ p) :
    q * (∫ x in Ici (0 : ℝ), unrestrictedPotentialDensity ψ q V (x-y) * (d * U x)) =
      d * deriv (Phi ψ) q * Real.exp (Phi ψ q*y) - d * V y + d * U y := by
  let C := d * deriv (Phi ψ) q * Real.exp (Phi ψ q*y)
  let E := fun x : ℝ => Real.exp (-Phi ψ q*x) * U x
  let B := fun x : ℝ => U x * V (y-x)
  have hRoot := hV.1.2.1
  have hRootPos : 0 < ψ (Phi ψ q) := by rw [hRoot.2]; exact hq
  have hRootLt : Phi ψ 0 < Phi ψ q := ((hDom 0 le_rfl).2 _ hRoot.1).mpr hRootPos
  have hE0 := hU.2.2.2.2.2 _ hRoot.1 hRootLt
  have hE : (∫ x in Ioi (0 : ℝ), E x) = q⁻¹ := by simpa only [E, hRoot.2, sub_zero] using hE0.2
  have hEi : IntegrableOn E (Ioi 0) := hE0.1
  have hBCont : ContinuousOn B (Icc 0 y) := by
    apply (hU.2.2.2.1.mono (fun x hx => hx.1)).mul
    apply hV.2.2.2.1.comp ((continuous_const.sub continuous_id).continuousOn)
    intro x hx
    exact sub_nonneg.mpr hx.2
  have hBi : IntegrableOn B (Icc 0 y) := hBCont.integrableOn_compact isCompact_Icc
  have hBzero : ∀ x ∈ Ioi (0 : ℝ) \ Ioc 0 y, B x = 0 := by
    rintro x ⟨hx,hout⟩
    have hx' : 0 < x := hx
    have hxy : y < x := lt_of_not_ge (fun h => hout ⟨hx',h⟩)
    simp [B, hV.2.1 _ (sub_neg.mpr hxy)]
  have hBint : IntegrableOn B (Ioi 0) :=
    (hBi.mono_set Ioc_subset_Icc_self).of_forall_sdiff_eq_zero measurableSet_Ioi hBzero
  have hBval : (∫ x in Ioi (0 : ℝ), B x) = ∫ x in Ioc (0 : ℝ) y, B x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hx => hx.1) hBzero
  have he : (fun x : ℝ => unrestrictedPotentialDensity ψ q V (x-y) * (d*U x)) =
      fun x => C * E x - d * B x := by
    funext x
    unfold unrestrictedPotentialDensity
    rw [show -(x-y) = y-x by ring, show -Phi ψ q*(x-y) = Phi ψ q*y + (-Phi ψ q*x) by ring, Real.exp_add]
    dsimp only [C,E,B]
    ring
  rw [← restrict_Ioi_eq_restrict_Ici, he,
    integral_sub (hEi.const_mul C) (hBint.const_mul d), integral_const_mul, integral_const_mul, hE, hBval]
  have hIdentity := scaleResolventConvolutionIdentityV1 ψ U V q hq hU hV hDom y hy
  change V y = U y + q * (∫ x in Ioc (0 : ℝ) y, B x) at hIdentity
  rw [show q * (C * q⁻¹ - d * (∫ x in Ioc (0 : ℝ) y, B x)) =
      C - d * (q * (∫ x in Ioc (0 : ℝ) y, B x)) by field_simp [hq.ne']]
  rw [hIdentity]
  dsimp only [C]
  ring

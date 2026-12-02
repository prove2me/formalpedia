-- Prove2me | solution 1 for UnitaryProducts.Prose.phiSeries_commuting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:22.928156+00:00
-- url     : https://prove2.me/submissions/ef8039f9-6dca-43a2-922d-7b8d3f3e677a

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_14.hex_06.Thm_UnitaryProducts_phiSeries_adL_apply
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution [NeZero d] {A B : 𝕄} (hc : Commute A B) :
    Corrector.phiSeries (I • adL A) B = B := by
  rw [phiSeries_adL_apply]
  have he (t : ℝ) : Commute (evol A (-t)) B :=
    ((hc.smul_left (-I)).smul_left (-t)).exp_left
  have hf (t : ℝ) : evol A (-t) * B * evol A t = B := by
    rw [(he t).eq, mul_assoc, ← evol_add]
    simp [evol_zero]
  simp only [hf, intervalIntegral.integral_const, sub_zero, one_smul]
end UnitaryProducts.Prose

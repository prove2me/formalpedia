-- Prove2me | solution 1 for UnitaryProducts.Prose.commuting_evol_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:49:22.163184+00:00
-- url     : https://prove2.me/submissions/28030d7a-938a-48c3-aa65-c18a5421a66d

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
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
theorem _root_.solution {A B : 𝕄} (hAB : Commute A B) (a b : ℝ) :
    evol A a * evol B b = evol (a • A + b • B) 1 := by
  simp only [evol, one_smul, smul_add, smul_comm (-I)]
  exact (Matrix.exp_add_of_commute _ _
    ((((hAB.smul_left (-I)).smul_right (-I)).smul_left a).smul_right b)).symm
end UnitaryProducts.Prose

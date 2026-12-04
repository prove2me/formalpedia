-- Prove2me | Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:50:09.245394+00:00
-- url     : https://prove2.me/theorems/4ee46371-8976-5557-8c58-b0f01446cb7d
-- title:
--   Norm Ain Apply Le
-- statement:
--   Definitions and structural lemmas for Norm Ain Apply Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormAinApplyLe.lean

import Definitions.hex_a5.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_IteratedFDerivIntegral
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology
namespace PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ' κ'' : Type} [Fintype κ'] [Fintype κ'']
def sc (s : ℝ) : κ' ⊕ κ'' → ℝ := Sum.elim (fun _ => 1) (fun _ => s)
def Ain (s : ℝ) : (κ' ⊕ κ'' → W) →L[ℝ] (κ' ⊕ κ'' → W) :=
  ContinuousLinearMap.pi fun j => sc s j • ContinuousLinearMap.proj j
end PositivityTheory.SiegelWeilFormula.Ald.PCI
end



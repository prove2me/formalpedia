-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.Ald.PCI.Ain_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:39.599706+00:00
-- url     : https://prove2.me/submissions/d54ebc7b-c1a5-4556-8159-90c3079cf16f

import Definitions.hex_a5.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_IteratedFDerivIntegral
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ' κ'' : Type} [Fintype κ'] [Fintype κ'']
theorem solution (s : ℝ) (x : κ' ⊕ κ'' → W) (j : κ' ⊕ κ'') : Ain s x j = sc s j • x j := by 
  rfl

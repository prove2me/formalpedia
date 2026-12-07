-- Prove2me | Definitions.hex_b2.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SmallS
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SmallS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:08.967361+00:00
-- url     : https://prove2.me/theorems/b246b02f-6565-5a31-a856-1f40edbea4f4
-- title:
--   Small S
-- statement:
--   Definitions and structural lemmas for Small S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SmallS.lean

import Definitions.hex_ef.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SmallSC
import Definitions.hex_59.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SubSplitOf
import Definitions.hex_72.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxChangeRealisedCompAndReindex
import Definitions.hex_6a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpaceStatement
import Definitions.hex_84.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramSkewHermitianSignatureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.Ald
variable {F : Type} [Field F] [NumberField F]
end PositivityTheory.SiegelWeilFormula.Ald
end



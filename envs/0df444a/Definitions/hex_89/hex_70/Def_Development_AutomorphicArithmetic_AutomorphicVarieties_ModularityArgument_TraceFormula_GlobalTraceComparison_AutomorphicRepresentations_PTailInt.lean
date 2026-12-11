-- Prove2me | Definitions.hex_89.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PTailInt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PTailInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:53.477773+00:00
-- url     : https://prove2.me/theorems/89702a67-2656-59ce-8bcb-aec04dd2e69b
-- title:
--   PTail Int
-- statement:
--   Definitions and structural lemmas for PTail Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PTailInt.lean

import Definitions.hex_7d.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_EvalBasis
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_3d.hex_08.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvTop
import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi DiscreteGroups.T1.G
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped ENNReal
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
section Meas
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Meas
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
end



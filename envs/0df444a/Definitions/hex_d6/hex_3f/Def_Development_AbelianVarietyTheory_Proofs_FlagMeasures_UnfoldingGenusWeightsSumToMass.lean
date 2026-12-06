-- Prove2me | Definitions.hex_d6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnfoldingGenusWeightsSumToMass
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnfoldingGenusWeightsSumToMass
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:58:22.876982+00:00
-- url     : https://prove2.me/theorems/d63f671b-c76d-5511-8478-7bc21892d8b1
-- title:
--   Unfolding Genus Weights Sum To Mass
-- statement:
--   Definitions and structural lemmas for Unfolding Genus Weights Sum To Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnfoldingGenusWeightsSumToMass.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_05.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitCountRowsDoubleCosetsInnerDatumClassStatement
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusFamilyCarriedByLatticeInLocalOrbitsStatement
import Definitions.hex_5e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClassStatement
import Definitions.hex_99.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalClassLatticesIffRationalClassLocalFramePStatement
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRowTermOfLocalCompletionsTermsStatement
import Definitions.hex_a0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivalenceComplementUnitaryOrbitLocalInnerDatumStatement
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenusStableUnderRationalComplementGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Unfold.SumK
end GlobalTheory.Unfold.SumK



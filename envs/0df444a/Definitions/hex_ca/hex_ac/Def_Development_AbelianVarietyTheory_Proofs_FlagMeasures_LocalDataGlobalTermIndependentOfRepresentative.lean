-- Prove2me | Definitions.hex_ca.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataGlobalTermIndependentOfRepresentative
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataGlobalTermIndependentOfRepresentative
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:46:09.087726+00:00
-- url     : https://prove2.me/theorems/caaca612-f5cd-5f8a-91b6-321967e34a7f
-- title:
--   Local Data Global Term Independent Of Representative
-- statement:
--   Definitions and structural lemmas for Local Data Global Term Independent Of Representative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalDataGlobalTermIndependentOfRepresentative.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPairMoveByIntegralUnipotent
import Definitions.hex_65.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermsSameDoubleCosetSameLocalDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
namespace GlobalTheory.LocOver.RepIndep
open GlobalTheory.LoopC.PairMove GlobalTheory.LoopC.FrEqv
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
end Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.LocOver.RepIndep



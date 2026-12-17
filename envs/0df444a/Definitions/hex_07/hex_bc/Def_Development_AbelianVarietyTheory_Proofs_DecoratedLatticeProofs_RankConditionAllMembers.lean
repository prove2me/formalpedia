-- Prove2me | Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankConditionAllMembers
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RankConditionAllMembers
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:26:15.07994+00:00
-- url     : https://prove2.me/theorems/07bc07c1-64f8-5ea7-b544-1c5b520a6707
-- title:
--   Rank Condition All Members
-- statement:
--   Definitions and structural lemmas for Rank Condition All Members, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RankConditionAllMembers.lean

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_a0.hex_80.Def_Formalism_PeriodIntegrals_WeylProd
import Definitions.hex_84.hex_f6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeylProd
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_e4.hex_37.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwRankTies
import Definitions.hex_26.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassNumberAll
import Definitions.hex_10.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstTypePrimeLargeOfRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Fam.MemberCount
end GlobalTheory.Fam.MemberCount



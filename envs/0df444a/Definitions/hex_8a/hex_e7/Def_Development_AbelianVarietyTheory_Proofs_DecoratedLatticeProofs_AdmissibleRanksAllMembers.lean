-- Prove2me | Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembers
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdmissibleRanksAllMembers
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:22:13.519492+00:00
-- url     : https://prove2.me/theorems/8ae7c38c-46f8-5c2b-ad84-d79127fe9c1c
-- title:
--   Admissible Ranks All Members
-- statement:
--   Definitions and structural lemmas for Admissible Ranks All Members, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdmissibleRanksAllMembers.lean

import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_a6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SizesEqCount
import Mathlib
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_26.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassNumberAll
import Definitions.hex_cf.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CollisionTypingsCompare
import Definitions.hex_55.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivialLocal
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealTiedSetDiv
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
namespace GlobalTheory.MemberRanks
end GlobalTheory.MemberRanks



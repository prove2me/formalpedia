-- Prove2me | Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceLeTopLevelClassSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceLeTopLevelClassSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:29:29.191081+00:00
-- url     : https://prove2.me/theorems/c8e675c8-a9f2-5b57-9253-a814ed089a45
-- title:
--   Principal Congruence Le Top Level Class Sum
-- statement:
--   Definitions and structural lemmas for Principal Congruence Le Top Level Class Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalCongruenceLeTopLevelClassSum.lean

import Definitions.hex_43.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HBdNonneg
import Definitions.hex_ff.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestSupportFamiliesStaircaseCosets
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabOfMemCongLev
import Definitions.hex_e7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstVertexParahoricLevelChainTwist
import Definitions.hex_34.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealDivEqRelIndex
import Definitions.hex_98.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainProjectedLevelOfPattern
import Definitions.hex_27.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsEx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.LevTopCong
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
end GlobalTheory.LevTopCong
namespace GlobalTheory.LevTopCong
open GlobalTheory.SplitWeil GlobalTheory.RootEx
end GlobalTheory.LevTopCong
namespace GlobalTheory.LevTopCong
open GlobalTheory.SplitWeil GlobalTheory.RootEx
end GlobalTheory.LevTopCong



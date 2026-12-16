-- Prove2me | Definitions.hex_da.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapAtEveryTrueColumnMember
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapAtEveryTrueColumnMember
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:14:38.9419+00:00
-- url     : https://prove2.me/theorems/da50d783-1eaf-5c52-8403-ca99cabba52b
-- title:
--   Forms Map At Every True Column Member
-- statement:
--   Definitions and structural lemmas for Forms Map At Every True Column Member, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FormsMapAtEveryTrueColumnMember.lean

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapOfSymmetricComparisonLowerMapFiniteChar
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumns
import Definitions.hex_93.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerMapTie
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChiLastStepFiniteOrderSymTie
import Definitions.hex_82.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimitiveRootsCoeffFieldTrueColumns
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BranchingNormIdentityTrueColumnsMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.TC
end GlobalTheory.Mem.Col2.TC



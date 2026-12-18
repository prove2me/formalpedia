-- Prove2me | Definitions.hex_b1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTorusTranslationExponentAffine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTorusTranslationExponentAffine
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T03:33:39.147334+00:00
-- url     : https://prove2.me/theorems/b11e673c-bb7a-5041-a1b7-9475ceb97768
-- title:
--   Theta Member Torus Translation Exponent Affine
-- statement:
--   Definitions and structural lemmas for Theta Member Torus Translation Exponent Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberTorusTranslationExponentAffine.lean

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFCompEquiv
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrExp
import Definitions.hex_4b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsFrameExponentStatement
import Definitions.hex_7b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationExponentOfFrameExponentStatement
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameExponentsAffineTwoMembersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.UT.CoefBasic
namespace GlobalTheory.GSep.TransTerms
end GlobalTheory.GSep.TransTerms



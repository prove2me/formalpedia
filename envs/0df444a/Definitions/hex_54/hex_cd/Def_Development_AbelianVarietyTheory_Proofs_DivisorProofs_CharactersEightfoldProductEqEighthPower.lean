-- Prove2me | Definitions.hex_54.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharactersEightfoldProductEqEighthPower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharactersEightfoldProductEqEighthPower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:13:30.249484+00:00
-- url     : https://prove2.me/theorems/54cdecda-dc3f-51e9-aeef-7f3876b2f055
-- title:
--   Characters Eightfold Product Eq Eighth Power
-- statement:
--   Definitions and structural lemmas for Characters Eightfold Product Eq Eighth Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharactersEightfoldProductEqEighthPower.lean

import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowCompMonHom
import Definitions.hex_1a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqAddNsmul
import Definitions.hex_d7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorMatchComp
import Definitions.hex_fd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorMatchIdOneMul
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
open GlobalTheory.Poinc.Eq8
noncomputable section
namespace GlobalTheory.Poinc.Eq8.Chars8
end GlobalTheory.Poinc.Eq8.Chars8
end



-- Prove2me | Definitions.hex_09.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjUniversalTripleIdentification
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjUniversalTripleIdentification
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:32:01.125434+00:00
-- url     : https://prove2.me/theorems/09d9f582-afce-591b-9807-1538b8093874
-- title:
--   Exists Conj Universal Triple Identification
-- statement:
--   Definitions and structural lemmas for Exists Conj Universal Triple Identification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjUniversalTripleIdentification.lean

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLabAlt
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UPoinc.UGalTrans
open GlobalTheory.CechPic GlobalTheory.Poinc.GalTrans
end GlobalTheory.UPoinc.UGalTrans



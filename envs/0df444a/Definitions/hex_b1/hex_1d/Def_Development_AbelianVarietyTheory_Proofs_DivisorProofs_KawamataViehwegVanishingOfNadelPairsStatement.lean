-- Prove2me | Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingOfNadelPairsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingOfNadelPairsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T12:42:01.982013+00:00
-- url     : https://prove2.me/theorems/b11d4d48-35a9-5483-90de-e67ec27f3977
-- title:
--   Kawamata Viehweg Vanishing Of Nadel Pairs Statement
-- statement:
--   Definitions and structural lemmas for Kawamata Viehweg Vanishing Of Nadel Pairs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KawamataViehwegVanishingOfNadelPairsStatement.lean

import Mathlib
import Definitions.hex_19.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingOfNadelPairs
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh



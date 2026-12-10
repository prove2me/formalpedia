-- Prove2me | Definitions.hex_22.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingComplexEmbeddedFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingComplexEmbeddedFieldStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T17:09:15.306512+00:00
-- url     : https://prove2.me/theorems/22d6f88c-c87a-5b15-bb69-b2cdb7485698
-- title:
--   Kawamata Viehweg Vanishing Complex Embedded Field Statement
-- statement:
--   Definitions and structural lemmas for Kawamata Viehweg Vanishing Complex Embedded Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KawamataViehwegVanishingComplexEmbeddedFieldStatement.lean

import Mathlib
import Definitions.hex_cf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingComplexEmbeddedField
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



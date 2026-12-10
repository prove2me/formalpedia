-- Prove2me | Definitions.hex_cf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingComplexEmbeddedField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingComplexEmbeddedField
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T14:25:26.063372+00:00
-- url     : https://prove2.me/theorems/cf216805-6f0b-561a-a6bf-a00021c27fe8
-- title:
--   Kawamata Viehweg Vanishing Complex Embedded Field
-- statement:
--   Definitions and structural lemmas for Kawamata Viehweg Vanishing Complex Embedded Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KawamataViehwegVanishingComplexEmbeddedField.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwist
import Definitions.hex_27.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSmoothProjectiveVarietyProperties
import Definitions.hex_78.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefLineBundleBaseChangeFieldExtension
import Definitions.hex_b1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingOfNadelPairsStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VanishEmbedded
open GlobalTheory.HSCore.VanishNumberField
end GlobalTheory.VanishEmbedded



-- Prove2me | Definitions.hex_b9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupPowValueEqOfConjugateTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupPowValueEqOfConjugateTorsion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:34:35.186318+00:00
-- url     : https://prove2.me/theorems/b9931b64-6120-57c9-b16a-99589c80ab78
-- title:
--   Theta Group Pow Value Eq Of Conjugate Torsion
-- statement:
--   Definitions and structural lemmas for Theta Group Pow Value Eq Of Conjugate Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaGroupPowValueEqOfConjugateTorsion.lean

import Mathlib
import Definitions.hex_b7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportSymmetricLiftsThetaGroupTraitImports
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedPullbackConjugateTranslateEqTranslateL
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.ThetaMove
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaPowConj
end GlobalTheory.ThetaPowConj



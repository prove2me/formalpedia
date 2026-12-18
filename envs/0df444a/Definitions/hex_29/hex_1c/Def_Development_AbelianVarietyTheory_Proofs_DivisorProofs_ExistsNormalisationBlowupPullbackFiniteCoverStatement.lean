-- Prove2me | Definitions.hex_29.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationBlowupPullbackFiniteCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationBlowupPullbackFiniteCoverStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:31:33.078623+00:00
-- url     : https://prove2.me/theorems/291cec52-2ced-505a-a3fc-8f1dbf4511df
-- title:
--   Exists Normalisation Blowup Pullback Finite Cover Statement
-- statement:
--   Definitions and structural lemmas for Exists Normalisation Blowup Pullback Finite Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalisationBlowupPullbackFiniteCoverStatement.lean

import Mathlib
import Definitions.hex_89.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationBlowupPullbackFiniteCover
import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep



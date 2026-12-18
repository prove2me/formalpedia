-- Prove2me | Definitions.hex_65.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedBlowupFiniteNormalCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedBlowupFiniteNormalCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:49:30.132143+00:00
-- url     : https://prove2.me/theorems/65e85272-bacf-5f11-b500-281229d821b2
-- title:
--   Exists Normalised Blowup Finite Normal Cover
-- statement:
--   Definitions and structural lemmas for Exists Normalised Blowup Finite Normal Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalisedBlowupFiniteNormalCover.lean

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_fe.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSpecializesSameFibreIsIntegralHomStatement
import Definitions.hex_c8.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDefinedOverSubfieldOfIsIntegralHomStatement
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntOfIntegralSchemeGenericPointStatement
import Definitions.hex_29.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisationBlowupPullbackFiniteCoverStatement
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
noncomputable section
namespace GlobalTheory.USepCov
end GlobalTheory.USepCov



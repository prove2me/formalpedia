-- Prove2me | Definitions.hex_6d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNonzeroLocusFlatLocalBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNonzeroLocusFlatLocalBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:01:12.246358+00:00
-- url     : https://prove2.me/theorems/6d561003-98fc-5169-924e-28bc64cb6e7a
-- title:
--   Exists Affine Nonzero Locus Flat Local Base Change
-- statement:
--   Definitions and structural lemmas for Exists Affine Nonzero Locus Flat Local Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineNonzeroLocusFlatLocalBaseChange.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointTranslatesInOpenSemiAbelianLocalStatement
import Definitions.hex_06.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkNormalFlatOfSmoothOverRegularLocalStatement
import Definitions.hex_80.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslateBaseChangeOfPointStatement
import Definitions.hex_33.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionSqNonzeroLocusOfTranslateGeneratorStatement
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageTranslatesSeparatedGrpStatement
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeGenericFibreInjectiveDomainMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.AmplePt
end GlobalTheory.AmplePt



-- Prove2me | Definitions.hex_4e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNormalisedPolarisation
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNormalisedPolarisation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:49:42.61273+00:00
-- url     : https://prove2.me/theorems/4e43aad1-02d7-5352-931a-99833023dd71
-- title:
--   Exists Normalised Polarisation
-- statement:
--   Definitions and structural lemmas for Exists Normalised Polarisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsNormalisedPolarisation.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_e7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfLamEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
namespace GlobalTheory.CM
open GlobalTheory.PrimNorm GlobalTheory.MulPull
end GlobalTheory.CM



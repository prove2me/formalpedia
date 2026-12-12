-- Prove2me | Definitions.hex_a3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDescentIdealSheafFiniteOpenClosedImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDescentIdealSheafFiniteOpenClosedImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:15:18.774481+00:00
-- url     : https://prove2.me/theorems/a320faa9-a881-5ef3-8ec3-99fee650db11
-- title:
--   Norm Descent Ideal Sheaf Finite Open Closed Image
-- statement:
--   Definitions and structural lemmas for Norm Descent Ideal Sheaf Finite Open Closed Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDescentIdealSheafFiniteOpenClosedImage.lean

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_12.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIdeal
import Definitions.hex_47.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescendedNormIdealSheafFiniteNormalStatement
import Definitions.hex_89.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCoefficientIdealMapCompleteDvrEqProdLiftsStatement
import Definitions.hex_41.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftPointAffineHomSectionsRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LocM
namespace GlobalTheory.NormSheaf
end GlobalTheory.NormSheaf



-- Prove2me | Definitions.hex_fd.hex_65.Def_Development_AutomorphicArithmetic_DivisorFrames_SplitEigenTangentCoordinates
-- name    : Development_AutomorphicArithmetic_DivisorFrames_SplitEigenTangentCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:40:31.883054+00:00
-- url     : https://prove2.me/theorems/fd65a9df-0ed4-548b-8b83-afe783131518
-- title:
--   Split Eigen Tangent Coordinates
-- statement:
--   Definitions and structural lemmas for Split Eigen Tangent Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SplitEigenTangentCoordinates.lean

import Mathlib
import Definitions.hex_0d.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_TriFrDefs
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_f1.hex_ac.Def_Development_AutomorphicArithmetic_DivisorFrames_ExtendToInvertibleMatrix
import Definitions.hex_08.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_SplitActionCoordinateSpan
import Definitions.hex_54.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegerActionStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory



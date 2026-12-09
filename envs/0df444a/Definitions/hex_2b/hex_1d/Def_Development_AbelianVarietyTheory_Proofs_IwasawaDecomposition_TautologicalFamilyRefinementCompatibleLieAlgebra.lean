-- Prove2me | Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TautologicalFamilyRefinementCompatibleLieAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TautologicalFamilyRefinementCompatibleLieAlgebra
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T00:09:54.688632+00:00
-- url     : https://prove2.me/theorems/2b1d2eb7-e638-5b95-be82-ce4e03644209
-- title:
--   Tautological Family Refinement Compatible Lie Algebra
-- statement:
--   Definitions and structural lemmas for Tautological Family Refinement Compatible Lie Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TautologicalFamilyRefinementCompatibleLieAlgebra.lean

import Mathlib
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_74.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesUniqueInvertibleStatement
import Definitions.hex_a2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesComp
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameStableOfIsLocalRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.FlagBundle
namespace GlobalTheory.ShFam.TieUp
end GlobalTheory.ShFam.TieUp



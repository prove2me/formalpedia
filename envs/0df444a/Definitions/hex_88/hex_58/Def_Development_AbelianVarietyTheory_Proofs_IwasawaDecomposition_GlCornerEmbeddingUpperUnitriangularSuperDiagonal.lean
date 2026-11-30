-- Prove2me | Definitions.hex_88.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlCornerEmbeddingUpperUnitriangularSuperDiagonal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlCornerEmbeddingUpperUnitriangularSuperDiagonal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:01:53.005995+00:00
-- url     : https://prove2.me/theorems/8858d263-7ab7-598d-84c4-4fcf8072db05
-- title:
--   Gl Corner Embedding Upper Unitriangular Super Diagonal
-- statement:
--   Definitions and structural lemmas for Gl Corner Embedding Upper Unitriangular Super Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlCornerEmbeddingUpperUnitriangularSuperDiagonal.lean

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CornerUnip
variable {R : Type} [CommRing R] {m : ℕ}
end GlobalTheory.CornerUnip



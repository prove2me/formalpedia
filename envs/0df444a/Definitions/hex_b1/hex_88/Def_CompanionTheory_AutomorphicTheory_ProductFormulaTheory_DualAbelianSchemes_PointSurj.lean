-- Prove2me | Definitions.hex_b1.hex_88.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_PointSurj
-- name    : CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_PointSurj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:50:34.295499+00:00
-- url     : https://prove2.me/theorems/b18831e5-fa60-58b6-a6ab-ced3f2a6b433
-- title:
--   Point Surj
-- statement:
--   Definitions and structural lemmas for Point Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/DualAbelianSchemes/PointSurj.lean

import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_2c.hex_f4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FibAc
import Definitions.hex_de.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechComplexTrivialLineBundleNotAcyclicStatement
import Definitions.hex_e4.hex_02.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PicardGroupOfFieldTrivialStatement
import Definitions.hex_f9.hex_a7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FibreAcyclicityOfSectionsStatement
import Definitions.hex_db.hex_41.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FibreAcyclicityOutsideFiniteSetStatement
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVarietyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
open GlobalTheory.CompanionTheory.PointSurjectivity
attribute [local instance] Over.cartesianMonoidalCategory
namespace CompanionTheory.PfDual
section Lemmas
variable {k : Type} [Field k] {A T : Over (Sp k)} {M : LB (A ⊗ T).left}
end Lemmas
end CompanionTheory.PfDual



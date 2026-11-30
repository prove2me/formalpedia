-- Prove2me | Definitions.hex_89.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCohomologyIsTotalModelOfImage
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCohomologyIsTotalModelOfImage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:45:59.297135+00:00
-- url     : https://prove2.me/theorems/894f31d1-1925-5a46-85c3-a6c79098b086
-- title:
--   Relative Cohomology Is Total Model Of Image
-- statement:
--   Definitions and structural lemmas for Relative Cohomology Is Total Model Of Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RelativeCohomologyIsTotalModelOfImage.lean

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_dd.hex_39.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexTotalRepresentsVanishingCoch
import Definitions.hex_60.hex_ba.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_DoubleMappingCylinderCochainExtension
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
namespace UpperTheory.VanishingEvaluation
variable {R : Type} [CommRing R]
noncomputable abbrev pb {E E' : Spc} (f : E ⟶ E') {K : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E') K n) :
    Cochain ((chains R).obj E) K n :=
  (Cochain.ofHom ((chains R).map f)).comp α (zero_add n)
end UpperTheory.VanishingEvaluation



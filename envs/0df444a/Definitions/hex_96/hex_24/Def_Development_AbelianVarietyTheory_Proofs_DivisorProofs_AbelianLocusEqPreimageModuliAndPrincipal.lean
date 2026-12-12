-- Prove2me | Definitions.hex_96.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianLocusEqPreimageModuliAndPrincipal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianLocusEqPreimageModuliAndPrincipal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:08:47.804534+00:00
-- url     : https://prove2.me/theorems/96244525-88b7-5d26-8d68-4948ed2d2740
-- title:
--   Abelian Locus Eq Preimage Moduli And Principal
-- statement:
--   Definitions and structural lemmas for Abelian Locus Eq Preimage Moduli And Principal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianLocusEqPreimageModuliAndPrincipal.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_1a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiAbelianPolarized
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarisationOfGroupSchemeIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ModelAbLocus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.ModelAbLocus



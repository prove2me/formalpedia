-- Prove2me | Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegeneratingMonomialFamilyAlgClosedResidue
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegeneratingMonomialFamilyAlgClosedResidue
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:28:27.535707+00:00
-- url     : https://prove2.me/theorems/728951fd-445c-5be2-a126-f5e563beeedd
-- title:
--   Exists Degenerating Monomial Family Alg Closed Residue
-- statement:
--   Definitions and structural lemmas for Exists Degenerating Monomial Family Alg Closed Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDegeneratingMonomialFamilyAlgClosedResidue.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_4f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoFamThrough
import Definitions.hex_19.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialBoundaryFamilyPullUnitaryTraitForm
import Definitions.hex_d2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocalStatement
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenPartClassifiedMonomialBoundaryFamilyStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UChartGeo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {φ : InvFun (𝓞 E)}
end GlobalTheory.UChartGeo
namespace GlobalTheory.UChartGeo
end GlobalTheory.UChartGeo



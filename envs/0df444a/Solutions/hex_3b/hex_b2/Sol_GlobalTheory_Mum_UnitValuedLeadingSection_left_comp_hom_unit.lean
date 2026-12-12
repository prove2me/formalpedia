-- Prove2me | solution 1 for GlobalTheory.Mum.UnitValuedLeadingSection.left_comp_hom_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:08:53.76452+00:00
-- url     : https://prove2.me/submissions/38176247-7718-4a97-9429-907bf8a9f322

import Mathlib
import Definitions.hex_47.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValSectionUnit
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauDiagEqUnitMulPsiSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.E8Ring
open GlobalTheory.Mum.UnitValuedLeadingSection
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.UnitValuedLeadingSection
namespace GlobalTheory.Mum.UnitValuedLeadingSection
theorem _root_.solution {R : Type} [CommRing R] {B : Over (Spec (CommRingCat.of R))}
    (s : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ B) : s.left ≫ B.hom = 𝟙 _ :=
  Over.w s
end GlobalTheory.Mum.UnitValuedLeadingSection

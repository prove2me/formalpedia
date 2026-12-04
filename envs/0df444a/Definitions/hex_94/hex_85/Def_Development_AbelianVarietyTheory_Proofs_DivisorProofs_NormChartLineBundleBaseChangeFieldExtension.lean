-- Prove2me | Definitions.hex_94.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormChartLineBundleBaseChangeFieldExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormChartLineBundleBaseChangeFieldExtension
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:12:00.839311+00:00
-- url     : https://prove2.me/theorems/94859107-df9a-5930-9333-7ec174555429
-- title:
--   Norm Chart Line Bundle Base Change Field Extension
-- statement:
--   Definitions and structural lemmas for Norm Chart Line Bundle Base Change Field Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormChartLineBundleBaseChangeFieldExtension.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProjectiveOverRingByChartsAbelianVariety
import Definitions.hex_3a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormChart
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ProjField
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ProjField
open GlobalTheory.AbelianProjective
section BaseChange
variable {S S' : Scheme.{0}} (f : S' ⟶ S)
abbrev bcProj (X : Over S) : ((Over.pullback f).obj X).left ⟶ X.left := pullback.fst X.hom f
def bcProd (X Y : Over S) : ((Over.pullback f).obj X ⊗ (Over.pullback f).obj Y).left ⟶ (X ⊗ Y).left :=
  (Functor.LaxMonoidal.μ (Over.pullback f) X Y).left ≫ bcProj f (X ⊗ Y)
end BaseChange
section Group
variable {S S' : Scheme.{0}} (f : S' ⟶ S)
end Group
end GlobalTheory.ProjField



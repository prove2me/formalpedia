-- Prove2me | solution 1 for GlobalTheory.TensorBundle.gramForm_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:17:12.343185+00:00
-- url     : https://prove2.me/submissions/6b7c0a64-93c6-4439-8240-3ea2eaf9a2ea

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_b6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTensorBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.TensorBundle
open GlobalTheory.PrimNorm GlobalTheory.MulPull GlobalTheory.Serre
variable {O V W U I : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup W] [Module O W]
  [AddCommGroup U] [Fintype I]
variable {β : V →+ V →+ U} {p : I → W →ₗ[O] V} {g : I → I → O} {br : O ≃+* O}
namespace GlobalTheory.TensorBundle
theorem _root_.solution (hs : ∀ x y, β x y = β y x) (ha : ∀ c x y, β (c • x) y = β x (br c • y))
    (hg : ∀ i j, g j i = br (g i j)) (x y : W) : gramForm β p g x y = gramForm β p g y x :=
  Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun k => by
    rw [ha, hs, ← hg]
    rfl
end GlobalTheory.TensorBundle

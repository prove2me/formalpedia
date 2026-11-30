-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.isTan_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:17:45.000056+00:00
-- url     : https://prove2.me/submissions/b33708cc-b143-4606-821b-cb2ba60162ad

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
namespace GlobalTheory.CompanionTheory.Ar.HodgeConj
theorem _root_.solution {X : Scheme.{0}} {G : Over X} [GrpObj G] {z : Sp ℂ ⟶ X} {v : epsAt z ⟶ G}
    {v' : epsAt (cc ≫ z) ⟶ G} (e : v'.left = spMap (dualMap (starRingEnd ℂ)) ≫ v.left) (h : IsTanAt G z v) :
    IsTanAt G (cc ≫ z) v' := by
  unfold IsTanAt at *
  have e1 : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫
      spMap (dualMap (starRingEnd ℂ)) =
      cc ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => by simp [dualMap]))
  let k : Over.mk (cc ≫ z) ⟶ Over.mk z := Over.homMk cc rfl
  have e2 : (1 : Over.mk (cc ≫ z) ⟶ G).left = cc ≫ (1 : Over.mk z ⟶ G).left := by
    rw [← comp_one k]
    rfl
  rw [e, ← Category.assoc, e1, Category.assoc, h, e2]
end GlobalTheory.CompanionTheory.Ar.HodgeConj

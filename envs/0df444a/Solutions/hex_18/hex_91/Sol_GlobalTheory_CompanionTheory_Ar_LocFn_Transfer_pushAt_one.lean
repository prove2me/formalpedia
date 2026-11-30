-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.pushAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:55:07.97611+00:00
-- url     : https://prove2.me/submissions/7bf52ace-144c-43ef-8170-ea592fc557a6

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
theorem _root_.solution (h : IsGrpPullback G' G f φ) (T : Over S') : pushAt h (1 : T ⟶ G') = 1 := by
  have e : pushAt h (1 : T ⟶ G') * pushAt h (1 : T ⟶ G') = pushAt h (1 : T ⟶ G') := by
    apply Over.OverMorphism.ext
    have := h.2 T 1 1 (pushAt h 1) (pushAt h 1) rfl rfl
    rw [this, _root_.mul_one]
    rfl
  exact mul_eq_left.mp e
end GlobalTheory.CompanionTheory.Ar.LocFn.Transfer

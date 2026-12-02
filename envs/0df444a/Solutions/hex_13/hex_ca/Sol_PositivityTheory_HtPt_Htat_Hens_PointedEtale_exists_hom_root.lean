-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.PointedEtale.exists_hom_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:27.824501+00:00
-- url     : https://prove2.me/submissions/41db5b04-f5cd-4048-92fe-8fbce0d5d9f5

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [CommRing K] [Algebra R K]
variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
open PositivityTheory.HtPt.Htat.Hens.PointedEtale
namespace PositivityTheory.HtPt.Htat.Hens.PointedEtale
theorem _root_.solution (X : PointedEtale R K) (q : X[X]) (hq : q.Monic) (a₀ : K)
    (h₀ : q.eval₂ X.pt.toRingHom a₀ = 0) (h₁ : (derivative q).eval₂ X.pt.toRingHom a₀ ≠ 0) :
    ∃ (Y : PointedEtale R K) (f : X ⟶ Y) (b : Y), q.eval₂ f.alg.toRingHom b = 0 ∧ Y.pt b = a₀ := by
  let Q : StandardEtalePair X := ⟨q, hq, derivative q, 1, 0, 1, by ring⟩
  let : Algebra X K := X.pt.toRingHom.toAlgebra
  let : Algebra R Q.Ring := ((algebraMap X Q.Ring).comp (algebraMap R X)).toAlgebra
  have : IsScalarTower R X Q.Ring := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R X K := IsScalarTower.of_algebraMap_eq fun r ↦ (X.pt.commutes r).symm
  have : Algebra.Etale R Q.Ring := Algebra.Etale.comp R X Q.Ring
  have hmap : Q.HasMap a₀ := ⟨h₀, isUnit_iff_ne_zero.2 h₁⟩
  let ψ : Q.Ring →ₐ[X] K := Q.lift a₀ hmap
  let Y : PointedEtale R K := ⟨Q.Ring, ψ.restrictScalars R⟩
  refine ⟨Y, ⟨IsScalarTower.toAlgHom R X Q.Ring, ?_⟩, Q.X, ?_, ?_⟩
  · ext x
    exact ψ.commutes x
  · exact Q.hasMap_X.1
  · exact Q.lift_X a₀ hmap
end PositivityTheory.HtPt.Htat.Hens.PointedEtale

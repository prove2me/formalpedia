-- Prove2me | solution 1 for ssc_d1_call_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:41.253313+00:00
-- url     : https://prove2.me/submissions/c223ad8c-b9b4-4c91-b16e-c425a1dbc359

import Definitions.hex_f0.hex_38.Def_SscCallRecovery
import Theorems.hex_d7.hex_dd.Thm_ssc_d1_extension_reduction


theorem solution {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (f : Polynomial ℤ)
    (mon : f.Monic) (ell : ℕ) :
    (∀ (x : Ssc.D1.CoefficientTower (Ssc.D1.integralModulus f R) ell) j i,
      Ssc.D1.towerCoordinate (mon.map _) ell (Ssc.D1.towerTransfer h f ell x) j i =
      h (Ssc.D1.towerCoordinate (mon.map _) ell x j i)) ∧
    (Function.Injective h → Function.Injective (Ssc.D1.towerTransfer h f ell)) ∧
    (Ssc.D1.towerTransfer h f ell).comp (algebraMap R _) =
      (algebraMap S _).comp h := by
  have coords (x : Ssc.D1.CoefficientTower (Ssc.D1.integralModulus f R) ell) (j i : ℕ) :
      Ssc.D1.towerCoordinate (mon.map _) ell (Ssc.D1.towerTransfer h f ell x) j i =
      h (Ssc.D1.towerCoordinate (mon.map _) ell x j i) := by
    unfold Ssc.D1.towerTransfer
    apply ssc_d1_extension_reduction
  refine ⟨coords,?_,?_⟩
  · intro inj x y eq
    apply (AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow ell)).injective
    ext j
    apply (AdjoinRoot.mk_leftInverse (mon.map (Int.castRingHom R))).injective
    ext i
    apply inj
    exact (coords x j i).symm.trans (eq ▸ coords y j i)
  · ext x
    change (Ssc.D1.towerTransfer h f ell) (AdjoinRoot.of _ (AdjoinRoot.of _ x)) =
      AdjoinRoot.of _ (AdjoinRoot.of _ (h x))
    simp [Ssc.D1.towerTransfer,Ssc.D1.mapTower]

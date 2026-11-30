-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.local_to_global_lattices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:10:50.412166+00:00
-- url     : https://prove2.me/submissions/c5eb2093-2b65-421d-a71f-37fb285127a4

import Definitions.hex_8d.hex_e2.Def_RLT136_LibD

open RamanujanLiftTower136.Tower in
theorem solution
    (L : (R : RamanujanLiftTower136.Tower.Place) → Set (RamanujanLiftTower136.Tower.LocalD R))
    (hfull : ∀ R, RamanujanLiftTower136.Tower.localFullLattice R (L R))
    (hfinite : {R | L R ≠ RamanujanLiftTower136.Tower.completed (RamanujanLiftTower136.Tower.orderLattice : Set RamanujanLiftTower136.Tower.D) R}.Finite) :
    let A : Set RamanujanLiftTower136.Tower.D := {x | ∀ R, RamanujanLiftTower136.Tower.localize R x ∈ L R}
    RamanujanLiftTower136.Tower.fullLattice A ∧ (∀ R, RamanujanLiftTower136.Tower.completed A R = L R) ∧
    (∀ B : Set RamanujanLiftTower136.Tower.D, RamanujanLiftTower136.Tower.fullLattice B → (∀ R, RamanujanLiftTower136.Tower.completed B R = L R) → B = A) ∧
    ∀ B : Set RamanujanLiftTower136.Tower.D, RamanujanLiftTower136.Tower.isOrder B →
      (∀ R, RamanujanLiftTower136.Tower.localRightIdeal R (RamanujanLiftTower136.Tower.completed B R) (L R)) → RamanujanLiftTower136.Tower.rightIdeal B A :=
  local_to_global_lattices_P L hfull hfinite

-- Prove2me | solution 1 for Erdos128.not_denseOnHalves_of_colorable_two
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:52:40.67456+00:00
-- url     : https://prove2.me/submissions/aeb13864-3d1b-4ec0-8ded-b1e3cfbbd513

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup
import Theorems.hex_88.hex_b7.Thm_Erdos128_not_denseOnHalves_of_hom_cycleGraph

open Erdos128
open SimpleGraph Finset
theorem solution {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : ¬ DenseOnHalves G := by
  obtain ⟨c⟩ := hG
  let φ : (⊤ : SimpleGraph (Fin 2)) →g cycleGraph 5 :=
    ⟨fun x => Fin.castLE (by norm_num) x, by decide⟩
  exact not_denseOnHalves_of_hom_cycleGraph (φ.comp c)

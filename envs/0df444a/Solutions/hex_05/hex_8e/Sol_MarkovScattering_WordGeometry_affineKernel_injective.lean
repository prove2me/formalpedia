-- Prove2me | solution 1 for MarkovScattering.WordGeometry.affineKernel_injective
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:48:04.436075+00:00
-- url     : https://prove2.me/submissions/43ec4a9e-d947-4aca-a788-39c56b2e176f

import Definitions.hex_d5.hex_11.Def_MarkovScattering_AffineWordKernel
open scoped BigOperators
open MarkovScattering MarkovScattering.WordGeometry MarkovScattering.WordChain
theorem solution {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (c : Finset (Fin m) → K) (hm : 2 ≤ m)
    (hC : 0 < scale c) : Function.Injective (affineKernel c) := by
  intro y z h
  funext a
  have hm₀ : 0 < m := by omega
  let w := extend (root hm₀) a (by simp [root]) (by simp [root]; omega)
  have hChild : Child (root hm₀) w := child_extend ..
  have he := congrFun (congrFun h w) (root hm₀)
  rw [affineKernel_apply, affineKernel_apply,
    kernel_erase _ _ hChild, kernel_erase _ _ hChild] at he
  have hLetters : letters w = {a} := by simp [letters, w, extend, root]
  simp only [eraseRate, hLetters, slack_singleton] at he
  have hn : (m : K) * scale c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm₀.ne') hC.ne'
  exact (div_left_inj' hn).mp he

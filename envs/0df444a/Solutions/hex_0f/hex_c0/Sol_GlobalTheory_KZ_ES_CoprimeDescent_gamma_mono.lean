-- Prove2me | solution 1 for GlobalTheory.KZ.ES.CoprimeDescent.gamma_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T14:45:58.649597+00:00
-- url     : https://prove2.me/submissions/1fd288e1-b0dc-40ba-9d49-ad3de466302a

import Mathlib
open scoped MatrixGroups
open Matrix

theorem solution {M N : ℕ} (h : M ∣ N) : CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma M := by
  intro γ hγ
  rw [CongruenceSubgroup.Gamma_mem'] at hγ ⊢
  have e : (Int.castRingHom (ZMod M)) = (ZMod.castHom h (ZMod M)).comp (Int.castRingHom (ZMod N)) :=
    RingHom.ext_int _ _
  have : (Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod M))) (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) = 1 := by
    rw [hγ, map_one]
  rw [e]
  rw [← this]
  ext i j
  simp

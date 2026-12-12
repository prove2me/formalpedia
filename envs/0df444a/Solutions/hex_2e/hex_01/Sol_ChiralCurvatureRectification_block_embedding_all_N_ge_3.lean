-- Prove2me | solution 1 for ChiralCurvatureRectification.block_embedding_all_N_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:20:55.308017+00:00
-- url     : https://prove2.me/submissions/4d695988-cbda-4628-9b92-3b24c0dc63b6

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution {m : Nat} (isInt : Fin m → Bool)
    (gamma : Fin m → Int) (g0 : Int)
    (alpha : Fin m → Fin m → ZOmega)
    (hext_rate : ∀ a : Fin m, isInt a = false → gamma a = g0)
    (hcross_zero : ∀ a c : Fin m, isInt a ≠ isInt c → alpha a c = ZOmega.zero)
    (a c : Fin m) (hout : !(isInt a && isInt c)) :
    ZOmega.scale (gamma a - gamma c) (alpha a c) = ZOmega.zero := by
  by_cases h : isInt a = isInt c
  · have hf : isInt a = false := by
      cases ha : isInt a <;> cases hc : isInt c <;> simp_all
    have hf' : isInt c = false := by rw [← h]; exact hf
    rw [hext_rate a hf, hext_rate c hf']
    simp [ZOmega.scale, ZOmega.zero]
  · rw [hcross_zero a c h]
    simp [ZOmega.scale, ZOmega.zero]

-- Prove2me | solution 2 for ChiralCurvatureRectification.block_embedding_all_N_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:39:21.888644+00:00
-- url     : https://prove2.me/submissions/42e77ad2-ecb4-4efd-8873-b23ba806e5f5

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution {m : Nat} (isInt : Fin m → Bool)
    (gamma : Fin m → Int) (g0 : Int)
    (alpha : Fin m → Fin m → ZOmega)
    (hext_rate : ∀ a : Fin m, isInt a = false → gamma a = g0)
    (hcross_zero : ∀ a c : Fin m, isInt a ≠ isInt c → alpha a c = ZOmega.zero)
    (a c : Fin m) (hout : !(isInt a && isInt c)) :
    ZOmega.scale (gamma a - gamma c) (alpha a c) = ZOmega.zero := by
  cases ha : isInt a <;> cases hc : isInt c
  · -- both external: gamma a = g0 = gamma c -> factor is 0
    have hga := hext_rate a ha
    have hgc := hext_rate c hc
    rw [hga, hgc]
    unfold ZOmega.scale ZOmega.zero
    simp
  · -- a external, c internal: alpha a c = 0
    have hne : isInt a ≠ isInt c := by rw [ha, hc]; decide
    rw [hcross_zero a c hne]
    unfold ZOmega.scale ZOmega.zero
    simp
  · -- a internal, c external: alpha a c = 0
    have hne : isInt a ≠ isInt c := by rw [ha, hc]; decide
    rw [hcross_zero a c hne]
    unfold ZOmega.scale ZOmega.zero
    simp
  · -- both internal: contradicts hout
    rw [ha, hc] at hout
    simp at hout

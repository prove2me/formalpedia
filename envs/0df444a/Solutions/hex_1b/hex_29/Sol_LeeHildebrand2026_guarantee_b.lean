-- Prove2me | solution 1 for LeeHildebrand2026.guarantee_b
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:15:33.683509+00:00
-- url     : https://prove2.me/submissions/609add2c-e730-4d29-8539-d69061a11b04

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution {m n : ℕ} (A B : Fin m → Fin n → ℝ) (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n)) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (h : IsNash A B x y) (hx : SupportedOn x S₁) (hy : SupportedOn y S₂) :
    IsSampledNash A B S₁ S₂ x y := by
  obtain ⟨hx', hy', h1, h2⟩ := h
  exact ⟨hx', hy', hx, hy, fun x' hm _ => h1 x' hm, fun y' hm _ => h2 y' hm⟩



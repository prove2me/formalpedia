-- Prove2me | Definitions.hex_d6.hex_03.Def_Prove2MeProjectiveBlockingPencil
-- name    : Prove2MeProjectiveBlockingPencil
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:58:55.443813+00:00
-- url     : https://prove2.me/theorems/d60387e9-68bf-5917-94e6-19fe6d246af9
-- title:
--   Asgarli–Ghioca–Yip sharp logarithmic order for blocking pencils — definitions
-- statement:
--   Every nonvertical affine line is checked by its slope and intercept. Every vertical line meets each nonempty translate, and for d≥2 the projective closures contain the common point at infinity, so the nonempty condition supplies the remaining line.
-- source:
--   Asgarli, Ghioca and Yip, Blocking sets from a union of plane curves, Question 5.4, https://arxiv.org/abs/2510.15332v2

import Mathlib

namespace Prove2MeProjectiveBlockingPencil

def Blocks {K : Type} [Field K] (d : ℕ) (S : Finset K) : Prop :=
  S.Nonempty ∧ ∀ u v : K, ∃ s ∈ S, ∃ x : K, x^d - s = u*x+v

noncomputable def minimumBlocking (K : Type) [Field K] (d : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset K, S.card = k ∧ Blocks d S}

end Prove2MeProjectiveBlockingPencil



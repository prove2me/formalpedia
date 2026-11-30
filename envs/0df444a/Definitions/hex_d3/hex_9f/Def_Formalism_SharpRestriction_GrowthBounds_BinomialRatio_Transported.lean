-- Prove2me | Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:57:04.607633+00:00
-- url     : https://prove2.me/theorems/d39f8be2-89f1-4c43-88b6-4a6b51886c5f
-- title:
--   Transported
-- statement:
--   Definitions and structural lemmas for Transported, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/Transported.lean

import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
def TransportedAlt (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ Cc : ℝ, 0 ≤ Cc → ∃ T0 : ℝ, 0 < T0 ∧ ∀ C0 : ℝ, T0 ≤ C0 →
    ∃ T1 : ℝ, 0 < T1 ∧ ∀ CE1 CE2 Cm : ℝ, T1 ≤ CE1 → T1 ≤ CE2 → T1 ≤ Cm →
      ∃ T2 : ℝ, 0 < T2 ∧ ∀ CYb Cde Ck CD Cb : ℝ, T2 ≤ CYb → T2 ≤ Cde → T2 ≤ Ck → T2 ≤ CD → T2 ≤ Cb →
        P C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc
def be (X : Loc) (C0 : ℝ) : ℝ := (X.bh - X.bl) / X.b' + 2 * X.La C0 / X.k
structure Std (C0 Cde CE1 CE2 H : ℝ) (X : Loc) : Prop where
  pP : X.p.Prime
  p5 : 5 ≤ X.p
  n2 : 2 ≤ X.n'
  nEven : Even X.n'
  Y1 : 1 ≤ X.Y
  pk : X.k ^ 2 * X.Y ^ 2 ≤ (X.p : ℝ)
  N1k : 2 * (X.N1 : ℝ) + 3 ≤ X.k
  N1pos : 1 ≤ X.N1
  seg2 : 2 ≤ numSeg X.TT
  N2 : 2 ≤ X.N
  segB : ∀ j, segG X.TT j ≤ X.G' ∧ segS X.TT j ≤ X.N1
  bpos : 0 < X.b'
  loga : 1 ≤ Real.log X.a
  La1 : 1 ≤ X.La C0
  LaNY : 8 * Real.log (X.N * X.Y) ≤ X.La C0
  LaN : 2 * X.N * X.La C0 ≤ X.k
  LaK : 40 * X.N1 * X.La C0 / X.k ≤ X.de C0 Cde
  de6 : X.de C0 Cde < 1 / 6
  beLe : be X C0 ≤ X.de C0 Cde / 2 - 18 * X.N1 * X.La C0 / X.k
  be0 : 0 ≤ be X C0
  winA : ∀ s ∈ X.TT, (X.a : ℝ) ≤ X.aT s ∧ (X.aT s : ℝ) ≤ X.a * (1 + 2 / (X.k * X.Y))
  winB : ∀ s ∈ X.TT, X.b' * (1 - be X C0) ≤ X.bT s ∧ (X.bT s : ℝ) ≤ X.b' * (1 + be X C0)
  pab : (X.p : ℝ) < X.a / X.b'
  ab : X.k * X.Y ^ 2 * X.N * X.La C0 * Real.log X.a ≤ X.a / X.b'
  band : ∀ d : ℕ, Odd d → ¬ ((X.a / X.b') * (1 - 2 * X.de C0 Cde) ≤ (X.p : ℝ) ^ d ∧
      (X.p : ℝ) ^ d ≤ (X.a / X.b') * (1 + 2 * X.de C0 Cde))
  Hc : H * X.k ^ 3 * X.N * X.Q ^ 4 * X.c * X.Y ≤ X.b'
  Hb : H * X.k ^ 3 * X.N * X.Q ^ 4 * X.Y ≤ X.b'
  E0nn : 0 ≤ X.E0 C0 CE1 CE2
  N5 : X.E0 C0 CE1 CE2 / X.a + X.Q / X.a ≤ X.N1 * X.La C0 / X.k
end Formalism.MainNotions.ColumnSystems.Pf



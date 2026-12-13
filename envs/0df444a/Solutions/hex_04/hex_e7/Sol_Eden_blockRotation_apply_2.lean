-- Prove2me | solution 2 for Eden.blockRotation_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:03:01.214598+00:00
-- url     : https://prove2.me/submissions/f38c7997-f400-4737-97bf-c6ba0093abf7

import Definitions.hex_7f.hex_22.Def_Eden_Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_29.hex_a1.Def_Eden_OrthogonalFrames
set_option autoImplicit true
noncomputable section
open Eden
theorem solution (a b d e : ℝ) (h₁ : a ^ 2 + b ^ 2 = 1)
    (h₂ : d ^ 2 + e ^ 2 = 1) (v : PhaseSpace) :
    blockRotation a b d e h₁ h₂ v = rotateBlocks a b d e v := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold blockRotation; try unfold rotateBlocks; first | rfl | simp_all | ring | omega | grind | aesop)

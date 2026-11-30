-- Prove2me | Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:53:59.561566+00:00
-- url     : https://prove2.me/theorems/b70f8230-2638-4466-8a68-10636a666993
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/Development.lean

import Definitions.hex_8a.hex_47.Def_Formalism_PeriodIntegrals_SzEatI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
def rest {D : D7} (L : SizeData₂ D) (K : Consts) (ce : ErrC) (j p : ℕ) : ℝ :=
  EatI L K ce j p - max 0 ((∑ z ∈ kindA D p, FOrb D j p z) / (nP D p : ℝ))
def Rt {D : D7} (L : SizeData₂ D) (K : Consts) : ℝ :=
  Nm D ^ 2 * (Real.log (8 * (D.R.n : ℝ) * Nm D * L.sc.a) + Real.log (L.sc.X'' D.R.n)) +
    |K.dl1| * Nm D ^ 2 * Real.log (2 * L.sc.a) + 2 * |K.dl2| * Real.log (2 * L.sc.a) ^ 2
def c1 (ce : ErrC) : ℝ := 12 + 5 * |ce.c6|
def StepW : Prop :=
  ∀ (D : D7) (L : SizeData₂ D), Formalism.MainNotions.SizesAt L → L.sc.b' ≤ L.sc.b →
    ∀ j ∈ SizeData₂.lifts D, ∀ z : Bool × HH D, 0 ≤ wPl D j z ∧ wPl D j z ≤ 3 * L.sc.b + L.etaSz + 1
def StepP : Prop :=
  ∀ (K : Consts) (ce : ErrC) (D : D7) (L : SizeData₂ D), Formalism.MainNotions.SizesAt L → L.sc.b' ≤ L.sc.b →
    ∀ j ∈ SizeData₂.lifts D, ∀ p : ℕ, p.Prime → (p : ℝ) ≤ L.sc.X'' D.R.n →
      Real.log p * rest L K ce j p ≤
        c1 ce * (D.R.f : ℝ) * L.sc.b * (Real.log p / p) + (D.R.f : ℝ) * Rt L K
def StepA : Prop :=
  ∀ (K : Consts) (eps : ℝ), ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D), L.sc.eps = eps → x0 ≤ L.sc.x →
    Formalism.MainNotions.SizesAt L →
      L.sc.b' ≤ L.sc.b ∧ 0 ≤ Rt L K ∧ L.sc.X'' D.R.n * Rt L K ≤ L.sc.b ∧ 1 < L.sc.X'' D.R.n ∧ 1 ≤ Real.log (L.sc.X'' D.R.n)
end PI.SzEatI.W



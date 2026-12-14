-- Prove2me | Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:40:35.913762+00:00
-- url     : https://prove2.me/theorems/fde93368-f215-59b4-8a07-84f3828dbfb5
-- title:
--   Word Append Single
-- statement:
--   Definitions and structural lemmas for Word Append Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WordAppendSingle.lean

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
namespace GlobalTheory.MSpanDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def Growth (F : GA E a → ℂ) : Prop :=
  ∀ g : GA E a, ∃ (C : ℝ) (N : ℕ), ∀ y : GL (Fin a) (Cinf E), ‖F (g * infGL E a y)‖ ≤ C * height y ^ N
def Good (F : GA E a → ℂ) : Prop :=
  ∃ h : F ∈ Sm E a, ∀ l : List (Lie E a),
    GlobalTheory.ShortVecDecay.Decays (GlobalTheory.GLFin.word l ⟨F, h⟩).1 ∧ Growth (GlobalTheory.GLFin.word l ⟨F, h⟩).1
variable (E a) in

def ccSpan : Submodule ℂ (GA E a → ℂ) :=
  Submodule.span ℂ {F | ∃ (r : ℕ) (f : SchwartzMap (Fin a → Cinf E) ℂ) (G : GA E a → ℂ),
    Good G ∧ F = GlobalTheory.JSW.colConv r f G}
end GlobalTheory.MSpanDecay



-- Prove2me | Definitions.hex_56.hex_ec.Def_MUT_ValueUpdateFidelity
-- name    : MUT_ValueUpdateFidelity
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:50:32.725555+00:00
-- url     : https://prove2.me/theorems/56ec004a-0334-5deb-855d-91b8585b4006
-- title:
--   Experiential value updates, modification choices and finite evaluations
-- statement:
--   A model separates a value state, experiences, possible self-modification commands, and its current probability law over preference responses. Experiences are iterated in order. A fixed present-time evaluator assigns bounded scores to future responses under a common finite distribution of future experience words; self-modification values are computed from the modified state followed by those updates. The concrete learner can disable learning, while the frozen replica ignores all experience.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C09. Explicit finite-model specialization authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
structure MUTValueModel (V E A M : Type) where
  update : V → E → V
  modify : M → V → V
  preference : V → A → ℝ
def mutValueRun {V E : Type} (G : V → E → V) (v : V) (h : List E) : V :=
  h.foldl G v
def mutSelfValue {V E A M W : Type} [Fintype A] [Fintype W]
    (model : MUTValueModel V E A M) (ρ : W → ℝ) (words : W → List E)
    (U : W → A → ℝ) (v : V) (m : M) : ℝ :=
  ∑ w, ρ w * ∑ a,
    model.preference (mutValueRun model.update (model.modify m v) (words w)) a * U w a
def mutValueBest {M : Type} (u : M → ℝ) (m : M) : Prop :=
  ∀ n, u n ≤ u m
def mutLearningValueModel : MUTValueModel (Bool × Bool) Bool Bool Bool where
  update := fun s e => (if s.2 then e else s.1, s.2)
  modify := fun m s => if m then (s.1, false) else s
  preference := fun s a => if a = s.1 then 1 else 0
def mutFrozenValueModel : MUTValueModel (Bool × Bool) Bool Bool Bool where
  update := fun s _ => s
  modify := mutLearningValueModel.modify
  preference := mutLearningValueModel.preference
end MindUploadingTheory



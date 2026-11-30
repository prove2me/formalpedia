-- Prove2me | Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T16:07:16.474826+00:00
-- url     : https://prove2.me/theorems/f2a93dda-3cb2-5106-addb-2390bc60e33a
-- title:
--   TSpan
-- statement:
--   Definitions and structural lemmas for TSpan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/TSpan.lean

import Definitions.hex_ba.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_FInvIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.CentralizerFixed
def TSpan : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ∃ l : List (𝓞 L)ˣ, ∀ t : InfinitePlace L → ℝ,
    t ∈ Submodule.span ℝ (insert (fun _ => (1 : ℝ)) {x | ∃ u ∈ l, lg u = x})
def TScal : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ),
    (∀ t t' : InfinitePlace L → ℝ, (sc (t + t') : Gp L N) = sc t * sc t') ∧
    (∀ (t : InfinitePlace L → ℝ) (x : Gp L N), sc t * x = x * sc t) ∧
    (∀ u : (𝓞 L)ˣ, actL (emb L N (GeneralLinearGroup.scalar (Fin N) u)) = actL (sc (N := N) (lg u))) ∧
    (∀ s : InfinitePlace L → ℂˣ, actL (scal L N s) = actL (sc (N := N) fun w => Real.log ‖(s w : ℂ)‖)) ∧
    Continuous fun t : InfinitePlace L → ℝ => actL (sc (N := N) t)
def TSimp : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N q : ℕ),
    (∀ (y : Fin (q + 1) → Pos L N) (t : Fin q → ℝ), (∀ j, 0 ≤ t j) → ∑ j, t j ≤ 1 →
      (y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1) ∈ Pos L N) ∧
    ∀ (ω : Form (HS L N) q) (g : Gp L N), FInv ω g → ∀ y : Fin (q + 1) → Pos L N,
      intP ω (fun j => g • y j) = intP ω y
def TAv : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N q : ℕ) (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q),
    ContinuousOn ω (Pos L N) →
    ContinuousOn (av v ω) (Pos L N) ∧
    (∀ g : Gp L N, (∀ t, sc t * g = g * sc t) → ∀ h ∈ Pos L N, pb g (av v ω) h = av v (pb g ω) h) ∧
    (v ∈ Fix ω → ∀ σ : ℝ, σ • v ∈ Fix (av v ω)) ∧
    (∀ y : Fin (q + 1) → Pos L N, Continuous fun τ : ℝ => intP ω fun j => (sc (τ • v) : Gp L N) • y j) ∧
    (∀ y : Fin (q + 1) → Pos L N, intP (av v ω) y = ∫ τ in (0 : ℝ)..1, intP ω fun j => (sc (τ • v) : Gp L N) • y j) ∧
    ∀ x : Gp L N, fr (av v ω) x = ∫ τ in (0 : ℝ)..1, fr ω (sc (τ • v) * x)
end PositivityTheory.KB.CentralizerFixed
end



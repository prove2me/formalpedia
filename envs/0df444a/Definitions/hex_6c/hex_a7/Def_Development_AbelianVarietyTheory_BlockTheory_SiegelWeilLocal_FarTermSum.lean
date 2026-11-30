-- Prove2me | Definitions.hex_6c.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermSum
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:58:48.359566+00:00
-- url     : https://prove2.me/theorems/6ca79ad4-3d4e-46c7-b666-e3db2ab8f703
-- title:
--   Far Term Sum
-- statement:
--   Definitions and structural lemmas for Far Term Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/FarTermSum.lean

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField
open scoped ENNReal
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.FarTermsModerate
open Formalism.MainNotions.S GlobalTheory.Count
variable (B : RowsAut)
def farSet (d : InfinitePlace B.I.F → ℝ) (x : B.I.GA) : Set B.I.GA :=
  {γ | γ ∈ B.I.GFset ∧ ¬ IsNear B d (epN B) x γ}
def farSum (d : InfinitePlace B.I.F → ℝ) (x : B.I.GA) : ℝ≥0∞ :=
  ∑' γ : farSet B d x, ‖phe B d (x⁻¹ * γ.1 * x)‖ₑ
def moderate (q : ℕ) (b : ℝ) : Set B.I.GA :=
  {x | x ∈ B.fund ∧ tauStar B q b ≤ least B.I x}
def FarModerate : Prop :=
  ∀ Cg : ℝ, 0 ≤ Cg → ∃ n₀ : ℕ, ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ),
    1 ≤ q → CountHyp B Cg n₀ d p q b →
      ∫⁻ x in moderate B q b, farSum B d x ∂(B.I.muA B.μf) ≤
        ENNReal.ofReal (Real.exp (-((B.I.n : ℝ) ^ 2 * (B.I.f : ℝ))) * mainTerm B d)
example (d : InfinitePlace B.I.F → ℝ) (x γ : B.I.GA) (h : γ ∈ farSet B d x)
    (h0 : phe B d (x⁻¹ * γ * x) ≠ 0) : ∃ v, epN B < dHS (uMat ((x⁻¹ * γ * x).1 v)) := by
  by_contra hc
  push Not at hc
  exact h.2 ⟨h.1, h0, hc⟩
example (q : ℕ) (b : ℝ) : moderate B q b ⊆ B.fund := fun _ hx => hx.1
end GlobalTheory.IndefiniteRowSideFullHecke.FarTermsModerate



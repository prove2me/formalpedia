-- Prove2me | Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:32.577376+00:00
-- url     : https://prove2.me/theorems/1a980714-9d91-51b6-a104-847d78786ee6
-- title:
--   Is SNCAtlas Of Is Empty
-- statement:
--   Definitions and structural lemmas for Is SNCAtlas Of Is Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSNCAtlasOfIsEmpty.lean

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.SNCComp
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.LogResInt
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def IsSNCAtlas (B : FinHolAtlas (n + 1) Y) (μ : Y → X) {q r : ℕ} (L : Fin q → LocPot X)
    (t : Fin q → X → X → ℂ) (W : Fin r → Set Y) (e : Fin q → Fin r → ℕ) (k : Fin r)
    (C : FinHolAtlas n (W k)) : Prop :=
  ∀ j, ∃ (y : Y) (χ : OpenPartialHomeomorph Y (Fin (n + 1) → ℂ)) (κ : Fin r → Option (Fin (n + 1)))
      (a : Fin (n + 1)),
    IsCompatChart B χ ∧ y ∈ χ.source ∧ κ k = some a ∧
    (∀ k₁ k₂ b, κ k₁ = some b → κ k₂ = some b → k₁ = k₂) ∧
    (∀ k', W k' ∩ χ.source = {w ∈ χ.source | ∃ b, κ k' = some b ∧ χ w b = 0}) ∧
    (∀ i, χ.source ⊆ μ ⁻¹' (L i).U (μ y) ∧ ∃ u : Y → ℂ, B.HoloOn χ.source u ∧
        (∀ w ∈ χ.source, u w ≠ 0) ∧
        ∀ w ∈ χ.source, t i (μ y) (μ w) = u w * ∏ k', (match κ k' with
          | some b => χ w b ^ e i k'
          | none => 1)) ∧
    (C.chart j).source = Subtype.val ⁻¹' χ.source ∧
    (∀ w ∈ (C.chart j).source, C.chart j w = fun b => χ w.1 (a.succAbove b)) ∧
    (C.chart j).target = {z | Fin.insertNth a 0 z ∈ χ.target} ∧
    ∀ z ∈ (C.chart j).target, ((C.chart j).symm z).1 = χ.symm (Fin.insertNth a 0 z)
end GlobalTheory.SNCComp



-- Prove2me | Definitions.hex_d5.hex_89.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T16:00:31.862919+00:00
-- url     : https://prove2.me/theorems/d5899dd9-1cb4-5c13-a7b6-0927b9068a0e
-- title:
--   Enorm Add Sq Le
-- statement:
--   Definitions and structural lemmas for Enorm Add Sq Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean

import Definitions.hex_00.hex_8d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
namespace CompanionTheory.RgExh.Dec.L.SA
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
section
variable {M ι : Type*} (G : ι → (M → ℂ))
end
section
variable {M ι : Type*} (G : ι → (M → ℂ))
end
def ChainQ {n : ℕ} (ε : Fin n → Bool) (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) (τ : S7.UJ ε → ℝ) (m : ℕ) (z : Fin m → ℂ)
    (f : Matrix (Fin n) (Fin n) ℂ → ℂ) : Prop :=
  ∃ F : Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ → ℂ, (∀ k, F k ∈ S) ∧ F (Fin.last m) = f ∧
    (∀ (k : Fin m) (g : Matrix (Fin n) (Fin n) ℂ) (t : ℝ), ReciprocityTheory.ChartRestriction.DS.inUJ ε g →
      HasDerivAt (fun s : ℝ => F k.succ (g * aT A s)) (z k * F k.succ (g * aT A t) + F k.castSucc (g * aT A t)) t) ∧
    ∃ T : Finset (Matrix (Fin n) (Fin n) ℂ → ℂ), (∀ h ∈ T, h ∈ S) ∧
      ∀ x : PSub ε A, 0 ≤ τ x → ‖F 0 (S7.toM (x : S7.UJ ε))‖ ≤ Real.exp (-τ x) * ∑ h ∈ T, ‖h (S7.toM (x : S7.UJ ε))‖
end CompanionTheory.RgExh.Dec.L.SA



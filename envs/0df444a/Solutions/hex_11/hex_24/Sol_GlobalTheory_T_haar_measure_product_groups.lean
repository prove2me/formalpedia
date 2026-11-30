-- Prove2me | solution 1 for GlobalTheory.T.haar_measure_product_groups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:47.032413+00:00
-- url     : https://prove2.me/submissions/53c9f2ef-45f2-4485-a58e-74efb747e7b1

import Mathlib
import Definitions.hex_c6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureProductGroups
import Mathlib
import Definitions.hex_3b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureProductGroupsStatement
import Theorems.hex_72.hex_55.Thm_GlobalTheory_mulEquivHaarChar_heisenberg_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N A B : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
    [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [LocallyCompactSpace B]
    [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    (Ψ : A × B ≃ₜ N) (ω : A → A → B), Continuous (fun p : A × A => ω p.1 p.2) →
    (∀ a b a' b', Ψ (a, b) * Ψ (a', b') = Ψ (a + a', b + b' + ω a a')) →
    ∀ (φ : N ≃ₜ* N) (L₁ : A ≃ₜ+ A) (L₂ : B ≃ₜ+ B), (∀ a b, φ (Ψ (a, b)) = Ψ (L₁ a, L₂ b)) →
      mulEquivHaarChar φ = addEquivAddHaarChar L₁ * addEquivAddHaarChar L₂ := by
  first | exact @GlobalTheory.mulEquivHaarChar_heisenberg_chart | exact GlobalTheory.mulEquivHaarChar_heisenberg_chart | (intros; apply GlobalTheory.mulEquivHaarChar_heisenberg_chart <;> assumption)
end _root_.GlobalTheory.T

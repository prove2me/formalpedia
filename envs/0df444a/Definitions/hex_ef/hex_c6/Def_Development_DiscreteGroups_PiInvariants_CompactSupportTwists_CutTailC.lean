-- Prove2me | Definitions.hex_ef.hex_c6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CutTailC
-- name    : Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CutTailC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:26.106553+00:00
-- url     : https://prove2.me/theorems/efc63644-68c4-5df6-afd9-48d42461ed1d
-- title:
--   Cut Tail C
-- statement:
--   Definitions and structural lemmas for Cut Tail C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/CutTailC.lean

import Definitions.hex_a8.hex_2b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UncutHalf
import Definitions.hex_e0.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RGrowthPiJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.E1
open scoped Classical
attribute [local instance] borelH
namespace DiscreteGroups.T1.G
def CutTail2 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (D : Dom E n 0)
  (π : CuspSub E n), ThetaFix π → ∀ (ι : Type) [Fintype ι] (Φ₁ Φ₂ : Matrix ι ι (H E n 0 → ℂ))
  (T₁ T₂ : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (M : Matrix ι ι ℂ) (k₁ k₂ : H E n 0 → ι → Hs (ι := ι) D) (r₀ r₁ ε : ℝ),
  IsTestM Φ₁ → IsTestM Φ₂ → (∀ i j, FinOn D.μ π (Φ₁ i j)) → IsROp D Φ₁ T₁ → IsROp D Φ₂ T₂ →
  IsVecs D Φ₁ Φ₂ T₁ T₂ M k₁ k₂ → 0 ≤ r₀ → 0 ≤ r₁ → 0 < ε → ∃ C'₀ : ℝ, ∀ C' : ℝ, C'₀ ≤ C' → ∃ C : ℝ,
  ∀ (k : ℕ) (U Uπ : Hs (ι := ι) D →L[ℂ] Hs (ι := ι) D) (Φ : Matrix ι ι (H E n 0 → ℂ)), IsTestM Φ →
    IsROp D Φ (T₁ * U * T₂) → IsPiPart D π U Uπ → D4.IsTest2J (trM Φ M) (r₀ + k * r₁) →
    ‖∫ x, lInt D k₁ k₂ (C' * ((1 + k) * (1 + r₀ + r₁))) Uπ x ∂D.ν - ∫ x, lInt0 D k₁ k₂ Uπ x ∂D.ν‖ ≤ C * ‖U‖ * ε ^ k
end DiscreteGroups.T1.G
end



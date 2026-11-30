-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.PolyIn.sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:33:11.296129+00:00
-- url     : https://prove2.me/submissions/f9f6a745-b298-4951-bab7-16bbdb6559df

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_60.hex_78.Thm_GlobalTheory_CompanionTheory_UnitFL_map_aeval_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
namespace PolyIn
theorem _root_.solution {n : ℕ} (σ : E ≃ₐ[k] E) {Γ : Matrix (Fin n) (Fin n) E} (hΓ : Γ.map σ = Γ)
    {a : GL (Fin n) E} (ha : PolyIn Γ a) : PolyIn Γ (sigmaGL σ a) := by
  obtain ⟨p, hp⟩ := ha
  refine ⟨p.map (σ : E →+* E), ?_⟩
  rw [← map_aeval_fixed σ Γ hΓ, ← hp]
  rfl
end PolyIn
end GlobalTheory.CompanionTheory.UnitFL

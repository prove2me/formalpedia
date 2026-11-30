-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.algEquiv_psEval_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:12:53.481005+00:00
-- url     : https://prove2.me/submissions/d5b7e828-3a29-4a4a-9af8-a727e5711704

import Mathlib
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution {E : IntermediateField K Ω} [FiniteDimensional K E]
    (τ : E ≃ₐ[K] E) (φ : PowerSeries 𝒪[K]) (z : E) (hz : valuation Ω (z : Ω) < 1)
    (hmem : psEval φ (fun _ => (z : Ω)) ∈ E) :
    ((τ ⟨psEval φ (fun _ => (z : Ω)), hmem⟩ : E) : Ω) = psEval φ (fun _ => ((τ z : E) : Ω)) := by
  have h1 : (⟨psEval φ (fun _ => (z : Ω)), hmem⟩ : E) = psEval φ (fun _ => z) :=
    Subtype.ext (psEval_coe E φ (fun _ => z) fun _ => hz)
  have hτ : valuation Ω ((τ z : E) : Ω) < 1 := by
    rw [valuation_coe_lt_one_iff, valuation_algEquiv_apply_of_isAlgebraic,
      ← valuation_coe_lt_one_iff]
    exact hz
  rw [h1, algEquiv_psEval τ φ (fun _ => z) fun _ => by rw [← valuation_coe_lt_one_iff]; exact hz]
  exact (psEval_coe E φ (fun _ => τ z) fun _ => hτ).symm
end GroundTheory.LocalField.FormalGroup

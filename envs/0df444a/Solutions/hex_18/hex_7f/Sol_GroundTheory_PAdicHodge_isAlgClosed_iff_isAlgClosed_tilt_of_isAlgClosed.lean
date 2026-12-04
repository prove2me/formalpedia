-- Prove2me | solution 1 for GroundTheory.PAdicHodge.isAlgClosed_iff_isAlgClosed_tilt_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:40.048492+00:00
-- url     : https://prove2.me/submissions/94c93450-182c-41e1-9f50-467692a7322b

import Mathlib
import Definitions.hex_31.hex_5e.Def_GroundTheory_PAdicHodge_FWGalois
import Definitions.hex_5c.hex_fc.Def_GroundTheory_PAdicHodge_FWCharP
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
import Theorems.hex_c5.hex_aa.Thm_GroundTheory_PAdicHodge_finrank_tiltIntermediateField
import Theorems.hex_f8.hex_08.Thm_GroundTheory_PAdicHodge_untiltField_tiltIntermediateField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {K C : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [NormedAlgebra K C] [IsAlgClosed C]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField C p]
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "C♭" => Tilt C NormedField.valuation (normInteger C) normInteger_integers p
local notation "Ω" => algebraicClosure K C
local notation "Ω♭" => algebraicClosure K♭ C♭
variable (C)
include C
namespace GroundTheory.PAdicHodge
theorem _root_.solution : IsAlgClosed K ↔ IsAlgClosed K♭ := by
  constructor
  · intro _
    infer_instance
  · intro _
    refine IsAlgClosed.of_exists_root K fun f hmon hirr => ?_
    have hdeg : f.degree ≠ 0 := (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero C f hdeg
    have hint : IsIntegral K z := ⟨f, hmon, by rwa [← Polynomial.aeval_def]⟩
    have : FiniteDimensional K (IntermediateField.adjoin K {z}) :=
      IntermediateField.adjoin.finiteDimensional hint
    obtain ⟨hfin, -⟩ := untiltField_tiltIntermediateField (p := p) (IntermediateField.adjoin K {z})
    have h1 : tiltIntermediateField p (IntermediateField.adjoin K {z}) = ⊥ :=
      IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
    have h2 : Module.finrank K (IntermediateField.adjoin K {z}) = 1 := by
      rw [← finrank_tiltIntermediateField (p := p), h1, IntermediateField.finrank_bot]
    have h3 := IntermediateField.finrank_eq_one_iff.1 h2
    have hzb : z ∈ (⊥ : IntermediateField K C) := h3 ▸ IntermediateField.mem_adjoin_simple_self K z
    obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.1 hzb
    refine ⟨k, ?_⟩
    rw [Polynomial.aeval_algebraMap_apply] at hz
    have := (algebraMap K C).injective (hz.trans (map_zero _).symm)
    rwa [Polynomial.coe_aeval_eq_eval] at this
end GroundTheory.PAdicHodge

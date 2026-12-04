-- Prove2me | solution 1 for GlobalTheory.Katz.quasiLog_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:34:41.771571+00:00
-- url     : https://prove2.me/submissions/bcc73e87-f646-4001-a421-55dbe13a295e

import Mathlib
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_5a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithms
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_Katz_map_coboundaryOne_teichmullerLift_law
import Theorems.hex_36.hex_fc.Thm_GlobalTheory_Katz_map_mem_intBy_one
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_Katz_map_mem_quasiInt
import Theorems.hex_43.hex_5c.Thm_GlobalTheory_Katz_frMap_red
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz
variable (p : ℕ) [Fact p.Prime] {k k' : Type} [Field k] [CharP k p] [Field k'] [CharP k' p]
namespace GlobalTheory.Katz
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (k k' : Type) [Field k] [CharP k p] [Field k'] [CharP k' p]
      (σ : k →+* k') (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k) (hμ : IsLaw μ)
      (hμ' : IsLaw (fun i => MvPowerSeries.map σ (μ i))), ∀ f ∈ quasiLog p hμ,
      MvPowerSeries.map (frMap p σ) f ∈ quasiLog p hμ' ∧
      (f ∈ intBy p k (Fin d) 1 → MvPowerSeries.map (frMap p σ) f ∈ intBy p k' (Fin d) 1) ∧
      (∀ t, Red p (cob1 (fun i => Katz.lift p (μ i)) f) t →
        Red p (cob1 (fun i => Katz.lift p (MvPowerSeries.map σ (μ i)))
          (MvPowerSeries.map (frMap p σ) f)) (MvPowerSeries.map σ t)) ∧
      ∀ w, RedV p (lin f) w → RedV p (lin (MvPowerSeries.map (frMap p σ) f)) (fun i => σ (w i)) := by
  intro p _ k k' _ _ _ _ σ d μ hμ hμ' f hf
  have key := map_coboundaryOne_teichmullerLift_law p σ μ hμ.const f
  refine ⟨⟨map_mem_quasiInt p σ hf.1, ?_⟩, map_mem_intBy_one p σ, ?_, ?_⟩
  · rw [← key]; exact map_mem_intBy_one p σ hf.2
  · intro t ht α
    obtain ⟨w, hw, hw0⟩ := ht α
    obtain ⟨e1, e2⟩ := frMap_red p σ hw hw0
    refine ⟨WittVector.map σ w, ?_, ?_⟩
    · rw [← key, coeff_map, e1]
    · rw [e2, coeff_map]
  · intro w hw i
    obtain ⟨a, ha, ha0⟩ := hw i
    obtain ⟨e1, e2⟩ := frMap_red p σ ha ha0
    refine ⟨WittVector.map σ a, ?_, e2⟩
    change coeff _ (MvPowerSeries.map (frMap p σ) f) = _
    rw [coeff_map]; exact e1
end GlobalTheory.Katz

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Cpt.exists_mem_latN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:17.48919+00:00
-- url     : https://prove2.me/submissions/e5757139-df63-4f56-adf8-8cfe0a45aa8d

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSets
import Theorems.hex_ab.hex_8d.Thm_GlobalTheory_CompanionTheory_SW_Cpt_mem_latN_iff
import Theorems.hex_eb.hex_42.Thm_GlobalTheory_CompanionTheory_SW_Cpt_exists_nat_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Cpt
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Cpt
theorem _root_.solution (y : Af F) : ∃ N : ℕ, 0 < N ∧ y ∈ latN F N := by
  classical
  choose Nf hpos hNf using fun v => exists_nat_mul_mem F v (y v)
  have hfin : {v | y v ∉ v.adicCompletionIntegers F}.Finite := y.2
  refine ⟨∏ v ∈ hfin.toFinset, Nf v, Finset.prod_pos fun v _ => hpos v, ?_⟩
  rw [mem_latN_iff]
  intro v
  by_cases hv : y v ∈ v.adicCompletionIntegers F
  · exact mul_mem (natCast_mem _ _) hv
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Nf (hfin.mem_toFinset.mpr hv)
    rw [hc]
    have := mul_mem (natCast_mem (v.adicCompletionIntegers F) c) (hNf v)
    convert this using 1
    push_cast
    ring
end GlobalTheory.CompanionTheory.SW.Cpt

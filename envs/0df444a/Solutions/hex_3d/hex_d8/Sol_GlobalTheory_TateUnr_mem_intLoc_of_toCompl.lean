-- Prove2me | solution 1 for GlobalTheory.TateUnr.mem_intLoc_of_toCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:35.147191+00:00
-- url     : https://prove2.me/submissions/e88b99cf-198f-4e51-a585-ebaacc397e77

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrder
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealMemIffOrder
import Theorems.hex_74.hex_8a.Thm_GlobalTheory_TateUnr_one_tmul_mem_intLoc_of_valuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_0c.hex_a3.Thm_GlobalTheory_AdelicU_exists_sub_mem_intLoc
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_LFun_InertChart_toCompl_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnr
theorem _root_.solution {v : Pl F} {y : Fv F v ⊗[F] E}
    (hy : ∀ (w : HeightOneSpectrum (𝓞 E)) (hw : w.under (𝓞 F) = v), Valued.v (toCompl hw y) ≤ 1) :
    y ∈ intLoc F E v := by
  obtain ⟨e, he⟩ := exists_sub_mem_intLoc v y
  have h1 : (1 : Fv F v) ⊗ₜ[F] e ∈ intLoc F E v := by
    refine one_tmul_mem_intLoc_of_valuation fun w hw => ?_
    have h2 : toCompl hw ((1 : Fv F v) ⊗ₜ[F] e) = toCompl hw y - toCompl hw (y - (1 : Fv F v) ⊗ₜ[F] e) := by
      rw [map_sub, sub_sub_cancel]
    have h3 : Valued.v (toCompl hw (y - (1 : Fv F v) ⊗ₜ[F] e)) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (InertChart.toCompl_mem hw he)
    have h4 := Valuation.map_sub_le _ (hy w hw) h3
    rw [← h2, toCompl_tmul, map_one, one_mul] at h4
    have h5 : Valued.v (algebraMap E (w.adicCompletion E) e) = w.valuation E e :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w e
    rw [← h5]
    exact h4
  have := add_mem he h1
  rwa [sub_add_cancel] at this
end GlobalTheory.TateUnr

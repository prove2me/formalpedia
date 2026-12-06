-- Prove2me | solution 2 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.dosetInd_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:36.258524+00:00
-- url     : https://prove2.me/submissions/88f8f349-56ac-42d4-90f8-3490093fabf2

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_69.hex_2f.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_theta_theta
import Theorems.hex_9d.hex_11.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_theta_mem
import Theorems.hex_a2.hex_8f.Thm_Formalism_UG_P_dosetInd_of_mem
import Theorems.hex_38.hex_a9.Thm_GlobalTheory_WeylGL_dosetInd_of_mem
import Theorems.hex_59.hex_54.Thm_GlobalTheory_WeylGL_dosetInd_of_not


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
namespace CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
theorem _root_.solution {m : ℕ} (g : GL (Fin m) (Cv v)) :
    dosetInd ℂ (KGL v m) g ∘ theta m = dosetInd ℂ (KGL v m) (theta m g) := by
  funext x
  by_cases h : ∃ a ∈ KGL v m, ∃ b ∈ KGL v m, x = a * theta m g * b
  · rw [dosetInd_of_mem h]
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact dosetInd_of_mem ⟨_, (theta_mem a).1 ha, _, (theta_mem b).1 hb, by
      rw [map_mul, map_mul, theta_theta]⟩
  · rw [dosetInd_of_not h]
    refine dosetInd_of_not fun ⟨a, ha, b, hb, e⟩ => h ⟨_, (theta_mem a).1 ha, _,
      (theta_mem b).1 hb, ?_⟩
    rw [← map_mul, ← map_mul, ← e, theta_theta]
end CompanionTheory.D.Upq.DoubleCosetLemmas.Mch

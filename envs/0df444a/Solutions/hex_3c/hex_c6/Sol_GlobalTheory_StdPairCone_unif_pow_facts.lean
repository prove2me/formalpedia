-- Prove2me | solution 1 for GlobalTheory.StdPairCone.unif_pow_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:55:25.617751+00:00
-- url     : https://prove2.me/submissions/d95958c5-e1d6-4b6e-ac0f-a4ef6f93dec5

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] measFvStd
attribute [local instance] borelFvStd
noncomputable section
open GlobalTheory GlobalTheory.StdPairCone
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.StdPairCone
theorem _root_.solution {ϖ : kˣ} (hϖ : GlobalTheory.SplitFlip.IsUnif ϖ) (c : ℕ) :
    valuation k ((ϖ ^ (c + 1) : kˣ) : k) < 1 ∧
      valuation k ((ϖ ^ (c + 1) : kˣ) : k) ≤ valuation k ((ϖ ^ c : kˣ) : k) ∧
      valuation k ((ϖ ^ c : kˣ) : k) ≤ 1 := by
  have hlt : valuation k (ϖ : k) < 1 := hϖ ▸ uniformizer_lt_one
  have hc : valuation k ((ϖ ^ c : kˣ) : k) ≤ 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow]; exact pow_le_one' hlt.le c
  have he : valuation k ((ϖ ^ (c + 1) : kˣ) : k) = valuation k ((ϖ ^ c : kˣ) : k) * valuation k (ϖ : k) := by
    rw [pow_succ, Units.val_mul, map_mul]
  refine ⟨?_, ?_, hc⟩
  · rw [he]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hlt
  · rw [he]; exact mul_le_of_le_one_right' hlt.le
end GlobalTheory.StdPairCone

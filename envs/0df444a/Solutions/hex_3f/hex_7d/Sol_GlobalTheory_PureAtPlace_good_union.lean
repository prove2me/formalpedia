-- Prove2me | solution 1 for GlobalTheory.PureAtPlace.good_union
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:57:30.9607+00:00
-- url     : https://prove2.me/submissions/d31ab0ec-d696-43cb-8c3b-1f30081ae9af

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalingOpenSubgroupsFinite
import Definitions.hex_1f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateOpenSubgroupsFinite
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensors
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.PureAtPlace
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {κ : Type}
attribute [local instance] GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
theorem solution {W₁ W₂ : Set (κ → Af F)} (h₁ : Good v W₁) (h₂ : Good v W₂) : Good v (W₁ ∪ W₂) := by
  intro s hs
  have heq : (W₁ ∪ W₂).indicator s = W₁.indicator s + W₂.indicator s - W₁.indicator (W₂.indicator s) := by
    funext x
    by_cases h1 : x ∈ W₁ <;> by_cases h2 : x ∈ W₂ <;> simp [Set.indicator, h1, h2]
  rw [heq]
  exact (Sp v κ).sub_mem ((Sp v κ).add_mem (h₁ s hs) (h₂ s hs)) (h₁ _ (h₂ s hs))

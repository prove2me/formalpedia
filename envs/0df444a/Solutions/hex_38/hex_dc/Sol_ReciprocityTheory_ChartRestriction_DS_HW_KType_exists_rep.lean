-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.KType.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:51:48.283747+00:00
-- url     : https://prove2.me/submissions/cca6a384-9147-49da-b98e-b5ac52a6f311

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Theorems.hex_11.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torepSig_toMK
import Theorems.hex_67.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_isURepOn
import Theorems.hex_75.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_wt_w
import Theorems.hex_f6.hex_66.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HW_torep_d__of_wt_13ffbb72f16d
import Theorems.hex_8b.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_weight_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
namespace KType
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) :
    ∃ σ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V), (∀ k : KG ε, σ (toMK k) = T.op k) ∧
      Formalism.MainNotions.S.IsURepOn (Formalism.REAL.Kset ε) σ ∧ Formalism.MainNotions.S.IsKTypeOf ε σ Λ ⊤ := by
  refine ⟨torepSig T, torepSig_toMK T, torep_isURepOn T, ?_⟩
  refine ⟨inferInstance, fun g _ v _ => Submodule.mem_top, ?_,
    ⟨T.w, Submodule.mem_top, ?_, torep_wt_w T⟩, ?_⟩
  · intro S' _ hS'
    exact T.irred S' (fun k v hv => by
      have := hS' (toMK k) k.2 v hv
      rwa [torepSig_toMK] at this)
  · intro h
    have := T.w_norm
    rw [h, norm_zero] at this
    exact zero_ne_one this
  · intro μ v _ hv hwt
    obtain ⟨c, hc, he⟩ := ReciprocityTheory.ChartRestriction.DS.HW.KType.weight_le T hv (torep_dτ_of_wt T hwt)
    exact ⟨c, hc, he⟩
end KType
end ReciprocityTheory.ChartRestriction.DS.HW

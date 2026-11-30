-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lowFock_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:49:27.245698+00:00
-- url     : https://prove2.me/submissions/7fd63f46-2cf7-45eb-9833-284a2e3af476

import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_cf.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockC
import Definitions.hex_2a.hex_37.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockD
import Definitions.hex_a8.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockE
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Theorems.hex_cb.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_HW_parthasarathy_tensor_matrix
import Theorems.hex_3d.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_isKHWVec
import Theorems.hex_69.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_mem_physSub
import Theorems.hex_da.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_mem_tensFock
import Theorems.hex_0f.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_ne_zero
import Theorems.hex_04.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_lfMat_conjTranspose
import Theorems.hex_ad.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_lfMat_kRel
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_lfMat_mulVec_single
import Theorems.hex_e5.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_lf_dom
import Theorems.hex_14.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_lowerWedge_killed_by_lowering
import Theorems.hex_9a.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_lowerWedge_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {N : Type*} [AddCommGroup N] [Module ℂ N]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) {E : Fin n → Fin n → Module.End ℂ N} (hE : IsGlRep E)
    {lam : Fin n → ℝ} (hlam : StrictAnti lam) {V : Submodule ℂ N} (hV : IsKIrrHW ε E (lowK ε lam) V) :
    ∃ x ∈ tensFock (n := n) V, x ∈ physicalSubspace ε ∧ x ≠ 0 ∧
      IsKHWVec ε (diagE ε (eT E) cpT cmT) (lam - rhoC ε + rhoHol ε) x := by
  have hK : Formalism.REAL.KRel ε E := fun a b c d _ _ => hE a b c d
  set S0 := lowerWedgeAlt ε
  have hw : ∀ a, (lfMat ε a a).mulVec (Pi.single S0 (1 : ℂ)) =
      (((rhoHol ε - rhoN ε) a : ℝ) : ℂ) • Pi.single S0 1 :=
    fun a => lfMat_mulVec_single ε a a S0 _ (lowerWedge_weight ε a)
  have hl : ∀ a b, b < a → ε a = ε b → (lfMat ε a b).mulVec (Pi.single S0 (1 : ℂ)) = 0 := by
    intro a b hba he
    have h0 : sgE ε cpFock cmFock a b (fockBasis n S0.1) = (0 : ℂ) • fockBasis n S0.1 := by
      rw [zero_smul]; exact lowerWedge_killed_by_lowering ε hba he
    simpa using lfMat_mulVec_single ε a b S0 0 h0
  have hne : (Pi.single S0 (1 : ℂ) : LfIdx ε → ℂ) ≠ 0 := by
    intro h
    have := congrFun h S0
    simp at this
  obtain ⟨x, hxV, hx0, hxw, hxh⟩ :=
    HW.parthasarathy_tensor_matrix ε hK hV (lfMat_kRel ε) (fun a b h => lfMat_conjTranspose ε h) hne hw hl
      (lf_dom hlam hK hV)
  have hwt : lowK ε lam + (rhoHol ε - rhoN ε) = lam - rhoC ε + rhoHol ε := by
    funext a
    simp only [lowK, Pi.add_apply, Pi.sub_apply]
    ring
  refine ⟨lfLift ε x, lfLift_mem_tensFock ε hxV, lfLift_mem_physSub ε x, lfLift_ne_zero ε hx0, ?_⟩
  rw [← hwt]
  exact lfLift_isKHWVec ε hxw hxh
end ReciprocityTheory.ChartRestriction.DS

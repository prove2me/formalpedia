-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.sum_wedge_contr_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:56.417948+00:00
-- url     : https://prove2.me/submissions/0ede0b7f-3f2c-44cc-a089-af422c0f03a5

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Theorems.hex_aa.hex_70.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_contr_self_apply
import Theorems.hex_a7.hex_38.Thm_GlobalTheory_TorsionForm_FlatAcyc_dzb_bijective
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {g : ℕ} (w : Ext (0 + 0 + g)) (S : Finset (Fin (0 + 0 + g))) :
    ∑ c : Fin g, wedge (dzb 0 c) (contr (dzb 0 c) w) S = S.card * w S := by
  simp only [wedge_contr_self_apply]
  rw [Fintype.sum_bijective _ dzb_bijective _ (fun i => if i ∈ S then w S else 0) (fun _ => rfl)]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
end GlobalTheory.TorsionForm.FlatAcyc

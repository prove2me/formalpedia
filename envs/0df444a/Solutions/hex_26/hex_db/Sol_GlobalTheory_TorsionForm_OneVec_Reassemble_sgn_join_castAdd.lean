-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.Reassemble.sgn_join_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:21:02.741762+00:00
-- url     : https://prove2.me/submissions/d2a37cf8-1606-4689-b2c8-d68a3f74eda0

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity
import Theorems.hex_94.hex_63.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_mem_join_castAdd
import Theorems.hex_52.hex_ec.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_mem_join_natAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.Reassemble
namespace GlobalTheory.TorsionForm.OneVec.Reassemble
theorem _root_.solution {m g : ℕ} (S : Finset (Fin m)) (Z : Finset (Fin g)) (i : Fin m) :
    sgn (Fin.castAdd g i) (join S Z) = sgn i S := by
  unfold sgn
  have h : (join S Z).filter (· < Fin.castAdd g i) = (S.filter (· < i)).map (Fin.castAddEmb g) := by
    ext x
    refine Fin.addCases (fun j => ?_) (fun c => ?_) x
    · rw [Finset.mem_filter, mem_join_castAdd, Finset.mem_map]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨j, Finset.mem_filter.2 ⟨h1, Fin.lt_def.2 (by have := Fin.lt_def.1 h2; simpa only [Fin.coe_castAdd] using this)⟩, rfl⟩
      · rintro ⟨k, hk, he⟩
        simp only [Fin.castAddEmb_apply, Fin.castAdd_inj] at he
        subst he
        exact ⟨(Finset.mem_filter.1 hk).1, Fin.lt_def.2 (by have := Fin.lt_def.1 (Finset.mem_filter.1 hk).2; simpa only [Fin.coe_castAdd] using this)⟩
    · rw [Finset.mem_filter, mem_join_natAdd, Finset.mem_map]
      constructor
      · rintro ⟨_, h2⟩; exfalso; simp [Fin.lt_def] at h2; omega
      · rintro ⟨k, _, he⟩; exfalso; simp [Fin.ext_iff] at he; omega
  rw [h, Finset.card_map]
end GlobalTheory.TorsionForm.OneVec.Reassemble

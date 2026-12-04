-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_symplectic_preimage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:39:13.984236+00:00
-- url     : https://prove2.me/submissions/674e3f58-4efc-4c60-b77c-846b62930404

import Mathlib
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimage
import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_36.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimageStatement
import Theorems.hex_b4.hex_6d.Thm_GlobalTheory_TorsionForm_isAddFundamentalDomain_preimage_latAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ {g : ℕ} (M : Submodule ℤ (Fl g)) (γ : Sp g) (D : Set (Fl g)), IsAddFundamentalDomain (latAct M γ) D volume → IsAddFundamentalDomain M ((fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D) volume := by
  first
  | exact (fun g M γ D => (fun hh1 => (GlobalTheory.TorsionForm.isAddFundamentalDomain_preimage_latAct M γ D hh1)))
  | (intros; exact (fun g M γ D => (fun hh1 => (GlobalTheory.TorsionForm.isAddFundamentalDomain_preimage_latAct M γ D hh1))))
  | (apply GlobalTheory.TorsionForm.isAddFundamentalDomain_preimage_latAct <;> first | assumption | infer_instance)

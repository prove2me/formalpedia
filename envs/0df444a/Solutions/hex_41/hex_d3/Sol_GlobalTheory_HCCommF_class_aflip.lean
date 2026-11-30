-- Prove2me | solution 1 for GlobalTheory.HCCommF.class_aflip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:32:07.811708+00:00
-- url     : https://prove2.me/submissions/ee03a23a-da4e-4689-b47d-a1912b7d5fd3

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLComm
import Theorems.hex_1c.hex_8a.Thm_GlobalTheory_HCCommF_aflipG_coe
import Theorems.hex_db.hex_79.Thm_GlobalTheory_HCCommF_aflipG_conj
import Theorems.hex_27.hex_ec.Thm_P2M_GlobalTheory_HCCommF_toG_coe__e37fd77d4dc2
import Theorems.hex_02.hex_5d.Thm_GlobalTheory_HCCommF_cl_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCCommF
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.HCCommF
theorem _root_.solution {n : ℕ} {α : GL (Fin n) F → ℂ} (hα : IsCl α) (M : Matrix (Fin n) (Fin n) F) :
    α (toG (aflip M)) = α (toG M) := by
  by_cases h : IsUnit M
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨p, hp⟩ := aflipG_conj x
    have h1 : toG (aflip (x : Matrix (Fin n) (Fin n) F)) = aflipG x := toG_coe' (aflipG x)
    rw [h1, toG_coe', hp, cl_conj hα]
  · have h' : ¬ IsUnit (aflip M) := by
      rintro ⟨x, hx⟩
      exact h ⟨aflipG x, by rw [aflipG_coe, hx, aflip_aflip]⟩
    unfold toG
    rw [dif_neg h, dif_neg h']
end GlobalTheory.HCCommF

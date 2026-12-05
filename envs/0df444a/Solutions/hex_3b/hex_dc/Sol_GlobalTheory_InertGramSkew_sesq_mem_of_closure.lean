-- Prove2me | solution 1 for GlobalTheory.InertGramSkew.sesq_mem_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:19:17.66148+00:00
-- url     : https://prove2.me/submissions/ad1b5d5a-92f3-443b-98a9-611782756f56

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceUnramifiedSkewSpace
import Theorems.hex_ea.hex_03.Thm_GlobalTheory_InertGramSkew_sesq_add_left
import Theorems.hex_f2.hex_c7.Thm_GlobalTheory_InertGramSkew_sesq_add_right
import Theorems.hex_3e.hex_72.Thm_GlobalTheory_InertGramSkew_sesq_neg_left
import Theorems.hex_9e.hex_86.Thm_GlobalTheory_InertGramSkew_sesq_neg_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.InertGramSkew
variable {L : Type} [Field L]
variable (σL : L →+* L) {n : ℕ} (J : Matrix (Fin n) (Fin n) L)
theorem solution (O : Subring L) (S : Set (Fin n → L))
    (hS : ∀ x ∈ S, ∀ y ∈ S, sesq σL J x y ∈ O) :
    ∀ x ∈ AddSubgroup.closure S, ∀ y ∈ AddSubgroup.closure S, sesq σL J x y ∈ O := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact hS x hx y hy
    | zero => simp [sesq]
    | add y₁ y₂ _ _ h₁ h₂ => rw [sesq_add_right]; exact add_mem h₁ h₂
    | neg y _ h => rw [sesq_neg_right]; exact neg_mem h
  | zero => intro y _; simp [sesq]
  | add x₁ x₂ _ _ h₁ h₂ => intro y hy; rw [sesq_add_left]; exact add_mem (h₁ y hy) (h₂ y hy)
  | neg x _ h => intro y hy; rw [sesq_neg_left]; exact neg_mem (h y hy)

-- Prove2me | solution 1 for GlobalTheory.TranslNatural.fderiv_transl_hor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:12:15.121726+00:00
-- url     : https://prove2.me/submissions/017f7c89-614d-4da0-95c2-37f2cb27d0ef

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
import Theorems.hex_49.hex_f0.Thm_P2M_GlobalTheory_TranslNatural_per_add__a3e81ab67d80
import Theorems.hex_02.hex_7a.Thm_GlobalTheory_TranslNatural_differentiableAt_per
import Theorems.hex_a6.hex_17.Thm_GlobalTheory_TranslNatural_fderiv_transl
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
import Theorems.hex_e4.hex_62.Thm_GlobalTheory_TranslFlat_flat_transl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TranslNatural
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) {P : Pt E g} (hP : P.1 ∈ B) (v : E) :
    fderiv ℝ (transl τ x) P (hor τ P v) = hor τ (transl τ x P) v := by
  have hfl : flat τ (transl τ x P) = flat τ P + x :=
    GlobalTheory.TranslFlat.flat_transl hτ x (P := P) ⟨hP, Set.mem_univ _⟩
  have e : (fun b => per (τ b) (flat τ P + x)) =
      fun b => per (τ b) (flat τ P) + per (τ b) x := by
    funext b; exact per_add' _ _ _
  have hd : fderiv ℂ (fun b => per (τ b) (flat τ P + x)) P.1 =
      fderiv ℂ (fun b => per (τ b) (flat τ P)) P.1 + fderiv ℂ (fun b => per (τ b) x) P.1 := by
    rw [e]
    exact fderiv_add (differentiableAt_per hτ _ hP) (differentiableAt_per hτ _ hP)
  rw [fderiv_transl hτ x hP]
  simp only [hor, hfl]
  show _ = (v, fderiv ℂ (fun b => per (τ b) (flat τ P + x)) P.1 v)
  rw [hd]
  simp [dTransl]
end GlobalTheory.TranslNatural

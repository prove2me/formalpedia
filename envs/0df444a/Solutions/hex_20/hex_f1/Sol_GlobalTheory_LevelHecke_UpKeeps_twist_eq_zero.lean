-- Prove2me | solution 1 for GlobalTheory.LevelHecke.UpKeeps.twist_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:17.31093+00:00
-- url     : https://prove2.me/submissions/2803d269-ec6b-4416-8ca4-dbd6836007a8

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_39.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorMemAdelicForms
import Theorems.hex_f5.hex_db.Thm_GlobalTheory_LevelHecke_UpKeeps_isTr_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.UpKeeps
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
variable {ι : Type} [Fintype ι] {n : ℕ} {E : Type} [Field E]
namespace GlobalTheory.LevelHecke.UpKeeps
theorem _root_.solution (emb : ι → E →+* ℂ) (γ : GL (Fin n) E) (G : ι → Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : Frames G → ℂ) (h0 : twist emb γ G c h = 0) : h = 0 := by
  funext z
  have e : z = trans emb γ⁻¹ (trans emb γ z) := (isTr_iff emb γ _ _).1 fun _ => rfl
  have h1 : c * h (trans emb γ⁻¹ (trans emb γ z)) = 0 := congrFun h0 (trans emb γ z)
  rw [← e] at h1
  exact (mul_eq_zero.1 h1).resolve_left hc
end GlobalTheory.LevelHecke.UpKeeps

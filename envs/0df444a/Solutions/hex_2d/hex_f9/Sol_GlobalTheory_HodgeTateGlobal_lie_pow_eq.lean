-- Prove2me | solution 1 for GlobalTheory.HodgeTateGlobal.lie_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:21:00.82837+00:00
-- url     : https://prove2.me/submissions/b90f9b0d-7a93-458b-abb7-22601a709c67

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Theorems.hex_3e.hex_b5.Thm_GlobalTheory_HodgeTateGlobal_sum_low
import Theorems.hex_d4.hex_7f.Thm_GlobalTheory_HodgeTateGlobal_sum_high
import Theorems.hex_5e.hex_9e.Thm_GlobalTheory_HodgeTateGlobal_evC_liePow_inl
import Theorems.hex_3d.hex_dd.Thm_GlobalTheory_HodgeTateGlobal_evC_liePow_inr
import Theorems.hex_8e.hex_74.Thm_GlobalTheory_HodgeTateGlobal_exists_cEmb
import Theorems.hex_f4.hex_f4.Thm_GlobalTheory_HodgeTateGlobal_rkOf_eq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7} {XD : DivX D} (T : Loc D XD) {S : letI := D.host.cmStar; HSpace D.host.E} {κ : XD.Lev}
  (hS : HidaSetting D XD S κ) {p : ℕ} [Fact p.Prime] (la : XD.PlP p) (z : XD.Mp S κ p la)
include hS
namespace GlobalTheory.HodgeTateGlobal
theorem _root_.solution (τ : Emb D p) (σ : EmbC D) (h : (XD.jC p la).comp τ = D.host.emb (toGG D σ)) (k : ℕ) :
    ∑ l, (md XD S κ p la z).Z.c1 (((md XD S κ p la z).lie τ).x l) ^ k =
      evC (md XD S κ p la z) (T.rt S κ p la z) (liePow (XD.shv S κ).j k σ) := by
  rcases σ with τ₀ | τ₀
  · rw [evC_liePow_inl]
    refine sum_low (rkOf_eq _ τ τ₀ h _ _) (XD.shv S κ).j_lt.le _ _ fun l i hi => ?_
    rw [(T.rt_lie S κ hS p la z τ₀ τ h l i hi).1]
  · obtain ⟨τ', h', rfl⟩ := exists_cEmb _ τ τ₀ h
    obtain ⟨e, he⟩ := (md XD S κ p la z).om_dual τ'
    rw [evC_liePow_inr, ← e.sum_comp]
    refine sum_high (by rw [rkOf_eq _ τ' τ₀ h']) _ _ fun l i hi => ?_
    rw [(T.rt_om S κ hS p la z τ₀ τ' h' l i hi).1, he, neg_neg]
end GlobalTheory.HodgeTateGlobal

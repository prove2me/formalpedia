-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.norm_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:47:37.177035+00:00
-- url     : https://prove2.me/submissions/35b99fae-8bba-4c8a-9a3e-96c4249a39ae

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
import Theorems.hex_2e.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_detFac_ne
import Theorems.hex_6e.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_minor_empty
import Theorems.hex_a9.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_sum_g
import Theorems.hex_24.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_cc_base
import Theorems.hex_a2.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_cc_ne
import Theorems.hex_e9.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_val_move
import Theorems.hex_1e.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_baseF_move
import Theorems.hex_f5.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_baseF_ne
import Theorems.hex_14.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_eFac_ne
import Theorems.hex_a1.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_prod_part
import Theorems.hex_85.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_fs_part
import Theorems.hex_e2.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_step_sum
import Theorems.hex_f6.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_minor_empty
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
theorem _root_.solution {M : FlagModel y Ψ N j} (τ : Ψ) (a b : Fin N) (hb : (b : ℕ) = a + 1)
    (hc : (b : ℕ) < j ∨ j ≤ (a : ℕ)) {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk} {zb : (Σ k, baseIdx ι M.blk k) → ℂ}
    (hz : zb ∈ mcPts (mCoordIdeal M.x)) (hG₂ : M.GoodAt F₂ (mCoordIdeal zb)) {ζ : NonPluckerBlocks M.blk → ℂ}
    (hζ : ∀ k, ζ k ≠ 0) {S h : Matrix (Fin N) (Fin N) ℂ} (hS : IsBlockDiag j S) (hSd : S.det ≠ 0)
    (hh : IsBlockDiag j h) (hd : h.det ≠ 0) {t : ℂ} (ht : t ≠ 0) {z₀ z₁ : (Σ k, ι k) → ℂ}
    (hb₀ : basePart M.blk z₀ = zb) (hn₀ : ∀ k, ∃ i, z₀ ⟨k, i⟩ ≠ 0) (hn₁ : ∀ k, ∃ i, z₁ ⟨k, i⟩ ≠ 0)
    (hs : ∀ i : Fin N, M.blk (τ, i) = none → valAt M.x (F₂.υ (τ, i)) zb * (∏ k', ζ k' ^ M.b (τ, i) k') =
      detFac j i S * valAt M.x (F₁.υ (τ, i)) zb) :
    normRhs M τ a F₁ (fun q => cc M τ ζ S q.1 * z₀ q) (fun q => cc M τ ζ S q.1 * z₁ q) (S * h) t =
      normRhs M τ a F₂ z₀ z₁ h t := by
  have hcc := cc_ne M τ hζ (detFac_ne hS hSd)
  have hv := val_move hz hζ (cc_base M τ ζ S) hb₀
  have n₁ : normRhs M τ a F₁ (fun q => cc M τ ζ S q.1 * z₀ q) (fun q => cc M τ ζ S q.1 * z₁ q) (S * h) t =
      Real.log ‖t * ∏ i : Fin N, baseF M τ a F₁ zb (S * h) i ^ xiCoef τ a (τ, i)‖ +
        (1 / 2) * ∑ p, (xiCoef τ a p : ℝ) * (Real.log ((fsHerm ι (M.dy p)).h fun q => cc M τ ζ S q.1 * z₀ q) +
          Real.log ((fsHerm ι (M.dy p)).h fun q => cc M τ ζ S q.1 * z₁ q)) := by
    unfold normRhs baseF rFac
    simp only [hv]
  have n₂ : normRhs M τ a F₂ z₀ z₁ h t =
      Real.log ‖t * ∏ i : Fin N, baseF M τ a F₂ zb h i ^ xiCoef τ a (τ, i)‖ +
        (1 / 2) * ∑ p, (xiCoef τ a p : ℝ) * (Real.log ((fsHerm ι (M.dy p)).h z₀) +
          Real.log ((fsHerm ι (M.dy p)).h z₁)) := by
    unfold normRhs baseF rFac
    rw [hb₀]
  rw [n₁, n₂, prod_part _ ht (baseF_move τ a hS hSd hh hs) (baseF_ne τ a hz hG₂ hh hd)
    (eFac_ne M τ a hζ hS hSd), fs_part M τ a hcc hn₀ hn₁]
  have key : ∑ i : Fin N, (xiCoef τ a (τ, i) : ℝ) * Real.log ‖eFac M τ a ζ S i‖ +
      ∑ i : Fin N, (xiCoef τ a (τ, i) : ℝ) * ∑ k, (M.dy (τ, i) k : ℝ) * Real.log ‖cc M τ ζ S k‖ = 0 := by
    rw [← Finset.sum_add_distrib, ← sum_g τ M.j_le a b hb hc (Real.log ‖minorIJ S (wIdx N j) (wIdx N j)‖)
      (Real.log ‖minorIJ S (omIdx N j) (omIdx N j)‖) ?_ ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← step_sum M τ a hζ hS hSd i]
      ring
    · intro e
      rw [minor_empty _ S]
      · simp
      · subst e
        ext c
        simp [wIdx]
    · intro e
      rw [minor_empty _ S]
      · simp
      · subst e
        ext c
        simp [omIdx]
  linear_combination key
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move

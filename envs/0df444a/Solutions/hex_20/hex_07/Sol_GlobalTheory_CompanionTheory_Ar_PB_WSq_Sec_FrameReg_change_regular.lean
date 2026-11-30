-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg.change_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:01:46.437741+00:00
-- url     : https://prove2.me/submissions/b1c22feb-f322-4287-aa8c-c7afb87d7fc6

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_03.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeRegularEntries
import Theorems.hex_9d.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_minor_singleton
import Theorems.hex_f6.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_minor_empty
import Theorems.hex_fa.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_isStepRows_singleton_low
import Theorems.hex_e5.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_isStepRows_om
import Theorems.hex_49.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_detFac_improper
import Theorems.hex_88.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_minor_reg
import Theorems.hex_6b.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_FrameReg_detW_reg
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_c4.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_detFac_ne_zero
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_5e.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_regAt_mul
import Theorems.hex_2f.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_regAt_one
import Theorems.hex_17.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_regAt_zero
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FrameChange
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (zb : (Σ k, baseIdx ι M.blk k) → ℂ) (F₁ F₂ : FrameData ι Ψ N M.Ω M.blk), zb ∈ mcPts (mCoordIdeal M.x) → M.IsFrame F₁ → M.IsFrame F₂ → M.GoodAt F₁ (mCoordIdeal zb) → M.GoodAt F₂ (mCoordIdeal zb) → ∀ (τ : Ψ) (r s : Fin N), RegAt M.x (mCoordIdeal zb) (((F₁.T τ)⁻¹ * F₂.T τ) r s) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M zb F₁ F₂ hz hF₁ hF₂ hG₁ hG₂ τ r s
  have hjN := M.j_le
  have hT₁ := hF₁.1 τ
  have hT₂ := hF₂.1 τ
  have hu₁ : IsUnit (F₁.T τ).det := hT₁.2.isUnit
  have hC : IsBlockDiag j ((F₁.T τ)⁻¹ * F₂.T τ) := (hT₁.1.inv hu₁).mul hT₂.1
  have hr₀ := r.2
  have hs₀ := s.2
  by_cases hrs : ((r : ℕ) < N - j ↔ (s : ℕ) < N - j)
  swap
  · rw [hC r s hrs]
    exact ValRing.regAt_zero _ _
  have proper : ∀ i : Fin N, IsProperStep N j i → ∃ k, M.blk (τ, i) = some k := fun i hi => by
    rcases h : M.blk (τ, i) with _ | k
    · exact absurd hi ((M.blk_none _).1 h)
    · exact ⟨k, rfl⟩
  by_cases hr : (r : ℕ) < N - j
  ·
    have hs := hrs.1 hr
    obtain ⟨hW, hW'⟩ := detW_reg M hz hF₁ hF₂ hG₁ hG₂ τ (by omega : j < N)
    by_cases h2 : 2 ≤ N - j
    · let i : Fin N := ⟨j, by omega⟩
      obtain ⟨k, hk⟩ := proper i ⟨by show j + 1 ≠ j; omega, by show j + 1 ≠ N; omega⟩
      have e : detFac j i ((F₁.T τ)⁻¹ * F₂.T τ) = minorIJ ((F₁.T τ)⁻¹ * F₂.T τ) (wIdx N j) (wIdx N j) := by
        unfold detFac
        rw [if_pos (by show j ≤ j + 1; omega), if_neg (by show ¬ j + 1 = N; omega), mul_one]
      have := minor_reg M hz hF₁ hF₂ hG₁ hG₂ (τ, i) k hk (isStepRows_om i rfl r hr)
        (isStepRows_om i rfl s hs) (by show RegAt _ _ (detFac j i _)⁻¹; rw [e]; exact hW')
      rwa [minor_singleton] at this
    ·
      have hNj : j + 1 = N := by omega
      let i : Fin N := ⟨N - 1, by omega⟩
      have hp : M.blk (τ, i) = none := (M.blk_none _).2 fun h => h.2 (by show N - 1 + 1 = N; omega)
      have h := (detFac_improper M hz hF₁ hF₂ hG₁ hG₂ (τ, i) hp).1
      have hd : minorIJ ((F₁.T τ)⁻¹ * F₂.T τ) (wIdx N j) (wIdx N j) * ((F₁.T τ)⁻¹ * F₂.T τ) r s =
          detFac j i ((F₁.T τ)⁻¹ * F₂.T τ) := by
        have e : omIdx N j = {r} := by
          ext a
          have := a.2
          simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        have ers : r = s := Fin.ext (by omega)
        unfold detFac
        rw [if_pos (by show j ≤ N - 1 + 1; omega), if_pos (by show N - 1 + 1 = N; omega), e, minor_singleton, ers]
      have hdet : ((F₁.T τ)⁻¹ * F₂.T τ).det ≠ 0 := by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv]
        exact mul_ne_zero (by simpa using hT₁.2) hT₂.2
      have hne := detFac_ne_zero hjN i hC hdet
      have hW0 : minorIJ ((F₁.T τ)⁻¹ * F₂.T τ) (wIdx N j) (wIdx N j) ≠ 0 := fun h0 => hne (by
        rw [← hd, h0, zero_mul])
      have e2 : ((F₁.T τ)⁻¹ * F₂.T τ) r s =
          (minorIJ ((F₁.T τ)⁻¹ * F₂.T τ) (wIdx N j) (wIdx N j))⁻¹ * detFac j i ((F₁.T τ)⁻¹ * F₂.T τ) := by
        rw [← hd, inv_mul_cancel_left₀ hW0]
      rw [e2]
      exact ValRing.regAt_mul hW' h
  ·
    have hs : ¬ (s : ℕ) < N - j := fun h => hr (hrs.2 h)
    by_cases h2 : 2 ≤ j
    · let i : Fin N := ⟨0, by omega⟩
      obtain ⟨k, hk⟩ := proper i ⟨by show 0 + 1 ≠ j; omega, by show 0 + 1 ≠ N; omega⟩
      have e : detFac j i ((F₁.T τ)⁻¹ * F₂.T τ) = 1 := by
        unfold detFac
        rw [if_neg (by show ¬ j ≤ 0 + 1; omega), if_neg (by show ¬ 0 + 1 = N; omega), mul_one]
      have := minor_reg M hz hF₁ hF₂ hG₁ hG₂ (τ, i) k hk (isStepRows_singleton_low i rfl h2 hjN r (by omega))
        (isStepRows_singleton_low i rfl h2 hjN s (by omega))
        (by show RegAt _ _ (detFac j i _)⁻¹; rw [e, inv_one]; exact ValRing.regAt_one _ _)
      rwa [minor_singleton] at this
    · have hj1 : j = 1 := by omega
      subst hj1
      let i : Fin N := ⟨0, by omega⟩
      have hp : M.blk (τ, i) = none := (M.blk_none _).2 fun h => h.1 rfl
      have h := (detFac_improper M hz hF₁ hF₂ hG₁ hG₂ (τ, i) hp).1
      have e : detFac 1 i ((F₁.T τ)⁻¹ * F₂.T τ) = ((F₁.T τ)⁻¹ * F₂.T τ) r s := by
        have ew : wIdx N 1 = {r} := by
          ext a
          have := a.2
          simp only [wIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        have ers : r = s := Fin.ext (by omega)
        unfold detFac
        rw [if_pos (by show 1 ≤ 0 + 1; omega), ew, minor_singleton, ← ers]
        split_ifs with hN1
        · have eo : omIdx N 1 = ∅ := by
            ext a
            have := a.2
            have hN1' : 0 + 1 = N := hN1
            simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            omega
          rw [eo, minor_empty, mul_one]
        · rw [mul_one]
      rw [← e]
      exact h
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.FrameReg

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_exists_section_f2b3e2dbbf67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:08:46.363797+00:00
-- url     : https://prove2.me/submissions/3daa8f81-2771-4875-802f-65ffc2f5c38b

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
import Theorems.hex_20.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_val_eq_39b4231eaaa4
import Theorems.hex_ec.hex_62.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_val_eq_val_045cb9ae0d64
import Theorems.hex_7d.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_ev_locPart_mem_7426700a986f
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (n : K → ℤ)
    (hG : KH.GeneratedV ℚ (KH.genIdeal y) n) : ∃ s ∈ chartLat y n 1, s ≠ 0 := by
  classical
  by_cases hall : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0
  swap
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    exact ⟨1, fun c hc => absurd (hk (c k)) (hc k), one_ne_zero⟩
  choose c₀ hc₀ using hall
  obtain ⟨r, z, u, hz, -, hsum⟩ := hG (chartCell c₀)
  have h1 := congrArg (evHom y _ (nonzeroOn_chart y hc₀)) hsum
  rw [map_sum, map_one] at h1
  obtain ⟨j, hj⟩ : ∃ j, evHom y _ (nonzeroOn_chart y hc₀) (z j (chartCell c₀)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp only [map_mul, hcon, mul_zero, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  have hZ := hz j
  have hZd := (Submodule.mem_inf.mp hZ).2
  rw [Submodule.restrictScalars_mem, LinearMap.mem_ker] at hZd
  have hZc := (Submodule.mem_inf.mp hZ).1
  unfold KH.cechCc at hZc
  rw [Submodule.mem_pi] at hZc
  have hv : val y (z j) c₀ ≠ 0 := by rw [val_eq y (z j) hc₀]; exact hj
  have hD : ∀ c : ∀ k, ι k, ∃ D : ℕ, 0 < D ∧ ((∀ k, y ⟨k, c k⟩ ≠ 0) →
      (D : Ω) * (val y (z j) c₀ * ∏ k, y ⟨k, c k⟩ ^ (-n k)) ∈ chartRingZ y c) := by
    intro c
    by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
    · obtain ⟨D, hD, hmem⟩ := ev_locPart_mem y c hc (hZc (chartCell c) (Set.mem_univ _))
      refine ⟨D, hD, fun _ => ?_⟩
      rw [← val_eq_val y (z j) hZd c₀ c hc₀ hc, val_eq y (z j) hc]
      exact hmem
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose D hDpos hDmem using hD
  refine ⟨((∏ c, D c : ℕ) : Ω) * val y (z j) c₀, ?_, ?_⟩
  · intro c hc
    simp only [Nat.cast_one, one_mul]
    have e : ((∏ c, D c : ℕ) : Ω) * val y (z j) c₀ * ∏ k, y ⟨k, c k⟩ ^ (-n k) =
        ((∏ c' ∈ Finset.univ.erase c, D c' : ℕ) : Ω) *
          ((D c : Ω) * (val y (z j) c₀ * ∏ k, y ⟨k, c k⟩ ^ (-n k))) := by
      rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ c)]
      push_cast
      ring
    rw [e]
    exact mul_mem (natCast_mem _ _) (hDmem c hc)
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun c _ => (hDpos c).ne')) hv
end GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection

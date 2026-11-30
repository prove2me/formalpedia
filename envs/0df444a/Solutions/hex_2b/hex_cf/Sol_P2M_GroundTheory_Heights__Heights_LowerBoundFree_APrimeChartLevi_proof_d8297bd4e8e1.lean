-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_APrimeChartLevi_proof_d8297bd4e8e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:44:48.834303+00:00
-- url     : https://prove2.me/submissions/a58c8eb3-129c-442a-88f1-4599d66431df

import Mathlib
import Definitions.hex_7e.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLeviLocal
import Definitions.hex_97.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StChartVelLift
import Definitions.hex_17.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLevi
import Theorems.hex_4d.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_continuousOn_levi_of_contDiffOn_309f90ebce93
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
open scoped ContDiff
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace APrimeChartLevi
theorem _root_.solution (hL : APrimeChartLeviLocal.Statement) (hV : ChartVelLift.Statement) :
    APrimeChartLevi.Statement := by
  intro II Ψ _ _ K _ ι _ Ω _ _ E _ _ D O Lt _ _ _ X k
  set e := X.S.R.chart k with he
  have hloc : ∀ y : Fin D.n → ℂ, ∃ W : Set (Fin D.n → ℂ), ∃ f : (Fin D.n → ℂ) → ℝ,
      y ∈ e.target → IsOpen W ∧ y ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
        ∀ z ∈ mcPts (mCoordIdeal D.y), X.M.proj z ∈ e.source → e (X.M.proj z) ∈ W → ∀ w v,
          IsChartVel X.M e z w v →
            levi (fun y => Real.log (D.A'.h y)) z w = levi f (e (X.M.proj z)) v := by
    intro y
    by_cases hy : y ∈ e.target
    · obtain ⟨W, hW, hyW, f, hf, hrep⟩ := hL II Ψ K ι Ω E D O Lt X k y hy
      exact ⟨W, f, fun _ => ⟨hW, hyW, hf, hrep⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hy⟩
  choose W f hWf using hloc
  have hagree : ∀ y₁ ∈ e.target, ∀ y ∈ e.target, y ∈ W y₁ → ∀ v, levi (f y₁) y v = levi (f y) y v := by
    intro y₁ hy₁ y hy hyW v
    rcases eq_or_ne v 0 with rfl | hv
    · simp [levi]
    obtain ⟨z, hz, hpz, w, hw, -, -⟩ := hV II Ψ K ι Ω E D O Lt X k y hy v hv
    have hs : X.M.proj z ∈ e.source := by rw [hpz]; exact e.map_target hy
    have hez : e (X.M.proj z) = y := by rw [hpz]; exact e.right_inv hy
    have h1 := (hWf y₁ hy₁).2.2.2 z hz hs (by rw [hez]; exact hyW) w v hw
    have h2 := (hWf y hy).2.2.2 z hz hs (by rw [hez]; exact (hWf y hy).2.1) w v hw
    rw [hez] at h1 h2
    rw [← h1, ← h2]
  refine ⟨fun y v => levi (f y) y v, ?_, ?_⟩
  · intro p hp
    obtain ⟨hW, hyW, hf, -⟩ := hWf p.1 hp.1
    have hN : W p.1 ∩ e.target ∈ 𝓝 p.1 := inter_mem (hW.mem_nhds hyW) (e.open_target.mem_nhds hp.1)
    have hc : ContinuousAt (fun q : (Fin D.n → ℂ) × (Fin D.n → ℂ) => levi (f p.1) q.1 q.2) p :=
      (continuousOn_levi_of_contDiffOn hW (hf.of_le (WithTop.coe_le_coe.2 le_top))).continuousAt
        (prod_mem_nhds (hW.mem_nhds hyW) univ_mem)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [prod_mem_nhds hN univ_mem] with q hq
    exact hagree p.1 hp.1 q.1 hq.1.2 hq.1.1 q.2
  · intro z hz hs w v hw
    have hy : e (X.M.proj z) ∈ e.target := e.map_source hs
    exact (hWf _ hy).2.2.2 z hz hs (hWf _ hy).2.1 w v hw
end APrimeChartLevi
end GroundTheory.Heights₂.Heights.LowerBoundFree

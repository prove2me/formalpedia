-- Prove2me | solution 1 for GlobalTheory.ChernCompare.local_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:42:47.788708+00:00
-- url     : https://prove2.me/submissions/c8adde1a-d5bd-4043-8001-8ee32382df59

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Theorems.hex_47.hex_b9.Thm_GlobalTheory_ChernCompare_compat_self
import Theorems.hex_e6.hex_03.Thm_GlobalTheory_ChernCompare_levi_base_compat
import Theorems.hex_7f.hex_62.Thm_ReciprocityTheory_AnForm_M_potSmoothOn
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_54.hex_78.Thm_ReciprocityTheory_AnForm_levi_smul_dir
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernCompare
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernCompare
theorem _root_.solution {A : FinHolAtlas e X} {P Q : LocPot X} (hP : IsPotential A P)
    (hQ : IsPotential A Q) (hQp : IsPosPot A Q) (y0 : X) :
    ∃ j : Fin A.n, ∃ N : Set X, IsOpen N ∧ y0 ∈ N ∧ N ⊆ (A.chart j).source ∧ ∃ C : ℝ, 0 < C ∧
      ∀ y ∈ N, ∀ v, |formAt (A.chart j) P (A.chart j y) v| ≤
        C * formAt (A.chart j) Q (A.chart j y) v := by
  obtain ⟨j, hj⟩ := A.cover y0
  set c := A.chart j with hc
  set V := c.target ∩ c.symm ⁻¹' (P.U y0 ∩ Q.U y0) with hV
  have hVo : IsOpen V := c.isOpen_inter_preimage_symm ((P.isOpen_U y0).inter (Q.isOpen_U y0))
  have hu0 : c y0 ∈ V := ⟨c.map_source hj, by
    simp only [Set.mem_preimage, c.left_inv hj]; exact ⟨P.mem_U _, Q.mem_U _⟩⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo (c y0) hu0
  set B := Metric.closedBall (c y0) (r / 2) with hB
  have hBV : B ⊆ V := (Metric.closedBall_subset_ball (by linarith)).trans hrV
  set S := Metric.sphere (0 : Fin e → ℂ) 1 with hS
  have hK : IsCompact (B ×ˢ S) := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hsub : B ×ˢ S ⊆ V ×ˢ Set.univ := Set.prod_mono hBV (Set.subset_univ _)
  have hsP : ContDiffOn ℝ 2 (P.φ y0 ∘ c.symm) V :=
    (potSmoothOn A P hP y0 j).mono fun u hu => ⟨hu.1, hu.2.1⟩
  have hsQ : ContDiffOn ℝ 2 (Q.φ y0 ∘ c.symm) V :=
    (potSmoothOn A Q hQ y0 j).mono fun u hu => ⟨hu.1, hu.2.2⟩
  have hcP := (continuousOn_levi hVo hsP).mono hsub
  have hcQ := (continuousOn_levi hVo hsQ).mono hsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcP
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ B ×ˢ S, m ≤ levi (Q.φ y0 ∘ c.symm) p.1 p.2 := by
    rcases (B ×ˢ S).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact hp.elim⟩
    · obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne hcQ
      refine ⟨_, ?_, fun p hp => hmin hp⟩
      have h1 : p0.2 ≠ 0 := fun h => by
        have := hp0.2
        rw [h, hS, Metric.mem_sphere, dist_self] at this
        exact zero_ne_one this
      exact hQp y0 j p0.1 ⟨(hBV hp0.1).1, (hBV hp0.1).2.2⟩ p0.2 h1
  obtain ⟨m, hm0, hmQ⟩ := hm
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  refine ⟨j, c.source ∩ c ⁻¹' Metric.ball (c y0) (r / 2),
    c.isOpen_inter_preimage Metric.isOpen_ball, ⟨hj, Metric.mem_ball_self (by linarith)⟩,
    Set.inter_subset_left, M' / m + 1, by positivity, fun y hy v => ?_⟩
  have huB : c y ∈ B := Metric.ball_subset_closedBall hy.2
  have hyc : c.symm (c y) = y := c.left_inv hy.1
  have key : |levi (P.φ y0 ∘ c.symm) (c y) v| ≤
      (M' / m + 1) * levi (Q.φ y0 ∘ c.symm) (c y) v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [levi_zero]
    · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖v‖ := ⟨_, rfl⟩
      have ht0 : 0 < t := ht ▸ norm_pos_iff.2 hv
      obtain ⟨v1, hv1⟩ : ∃ v1 : Fin e → ℂ, v1 = t⁻¹ • v := ⟨_, rfl⟩
      have hvv : v = t • v1 := by rw [hv1, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      have hv1S : v1 ∈ S := by
        rw [hS, mem_sphere_zero_iff_norm, hv1, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos ht0, ← ht, inv_mul_cancel₀ ht0.ne']
      have hp : (c y, v1) ∈ B ×ˢ S := ⟨huB, hv1S⟩
      have a1 : |levi (P.φ y0 ∘ c.symm) (c y) v1| ≤ M' := by
        have := hM _ hp
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      have a2 : m ≤ levi (Q.φ y0 ∘ c.symm) (c y) v1 := hmQ _ hp
      have a3 : |levi (P.φ y0 ∘ c.symm) (c y) v1| ≤
          (M' / m + 1) * levi (Q.φ y0 ∘ c.symm) (c y) v1 := by
        have e1 : M' = M' / m * m := by field_simp
        have b1 : M' / m * m ≤ M' / m * levi (Q.φ y0 ∘ c.symm) (c y) v1 :=
          mul_le_mul_of_nonneg_left a2 (by positivity)
        have b2 : 0 ≤ levi (Q.φ y0 ∘ c.symm) (c y) v1 := hm0.le.trans a2
        rw [add_mul, one_mul]
        linarith
      have eP : levi (P.φ y0 ∘ c.symm) (c y) v = t ^ 2 * levi (P.φ y0 ∘ c.symm) (c y) v1 := by
        rw [← levi_smul_dir, ← hvv]
      have eQ : levi (Q.φ y0 ∘ c.symm) (c y) v = t ^ 2 * levi (Q.φ y0 ∘ c.symm) (c y) v1 := by
        rw [← levi_smul_dir, ← hvv]
      rw [eP, eQ, abs_mul, abs_of_nonneg (sq_nonneg t)]
      calc t ^ 2 * |levi (P.φ y0 ∘ c.symm) (c y) v1|
          ≤ t ^ 2 * ((M' / m + 1) * levi (Q.φ y0 ∘ c.symm) (c y) v1) :=
            mul_le_mul_of_nonneg_left a3 (sq_nonneg t)
        _ = (M' / m + 1) * (t ^ 2 * levi (Q.φ y0 ∘ c.symm) (c y) v1) := by ring
  have hbP : formAt c P (c y) v = 2 / Real.pi * levi (P.φ y0 ∘ c.symm) (c y) v := by
    unfold formAt
    rw [levi_base_compat hP (compat_self A j) y0 (c.map_source hy.1)
      (by rw [hyc]; exact (hyc ▸ (hBV huB).2.1 : y ∈ P.U y0))]
  have hbQ : formAt c Q (c y) v = 2 / Real.pi * levi (Q.φ y0 ∘ c.symm) (c y) v := by
    unfold formAt
    rw [levi_base_compat hQ (compat_self A j) y0 (c.map_source hy.1)
      (by rw [hyc]; exact (hyc ▸ (hBV huB).2.2 : y ∈ Q.U y0))]
  rw [hbP, hbQ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  linarith
end GlobalTheory.ChernCompare

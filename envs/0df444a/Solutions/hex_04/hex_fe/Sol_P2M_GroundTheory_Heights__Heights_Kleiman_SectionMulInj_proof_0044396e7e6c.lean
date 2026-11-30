-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionMulInj_proof_0044396e7e6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:59:25.486299+00:00
-- url     : https://prove2.me/submissions/967a9d7d-634e-42d1-8204-1435ad4da8cc

import Mathlib
import Definitions.hex_26.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionMulInjSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_8e.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeAway
import Definitions.hex_26.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeOnWGen
import Definitions.hex_34.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionMulInj
import Theorems.hex_62.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionMulInj_mem_of_div_mem_idealMod_d458317619d4
import Theorems.hex_5d.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionMulInj_mem_or_mem_3afecbde79cc
import Theorems.hex_86.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_div_pow_mem_chartRing_8ee4288dcdfe
import Theorems.hex_73.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_homogeneousComponent_mul_mem_420e5fb24bd2
import Theorems.hex_14.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_OnW_Gen_sub_le_twist_idealSys_of_mem_3c789ee31b60


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open SectionMulInj
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace SectionMulInj
theorem _root_.solution : SectionMulInj.Statement.{u, w} := by
  intro k _ Ω _ _ N x pp hpp hhom hZ D M s ⟨f, hf, hfp⟩ I y hy hsy
  rw [SubSystem.twist_sub_eq_mul_of_line]
  change y ∈ idealMod (x := x) pp I * M.sub I
  by_cases hX : ∃ j ∈ I.1, (X j : Poly k N) ∈ pp
  · obtain ⟨j, hj, hXj⟩ := hX
    have := StepThree.OnW.Gen.sub_le_twist_idealSys_of_mem M.toSubSystem I hj hXj hy
    rwa [SubSystem.twist_sub_eq_mul_of_line] at this
  push Not at hX
  obtain ⟨i, hi⟩ := I.2.1
  have hxi : x i ≠ 0 := (mem_support x).mp (I.2.2 hi)

  obtain ⟨e, he⟩ : ∃ e, homogeneousComponent e f ∉ pp := by
    by_contra hall
    push Not at hall
    exact hfp (by rw [← sum_homogeneousComponent f]; exact pp.sum_mem fun d _ => hall d)
  set g : chartRing k x I := ⟨_, StepThree.Away.div_pow_mem_chartRing I hi
    (homogeneousComponent_isHomogeneous e f)⟩ with hg
  have hgI : (g : Ω) ∉ idealMod (x := x) pp I := fun h => he <| by
    refine mem_of_div_mem_idealMod hpp hZ hX (pow_mem (X_mem_monos hi) e)
      (homogeneousComponent_isHomogeneous e f) (isHomogeneous_X_pow i e) ?_
    rw [map_pow, aeval_X]; exact h

  have hgD : Submodule.span (chartRing k x I) {(g : Ω)} * D.sub I ≤ Submodule.span _ {s} := by
    rw [Submodule.mul_le]
    intro a ha δ hδ
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (StepThree.Away.homogeneousComponent_mul_mem D.toSubSystem s I hi hf e δ hδ)
    rw [Submodule.mem_span_singleton]
    refine ⟨r * t, ?_⟩
    have hpow : x i ^ e ≠ 0 := pow_ne_zero _ hxi
    rw [chartRing_smul_def] at ht
    change ((r * t : chartRing k x I) : Ω) * s = ((r : Ω) * (g : Ω)) * δ
    rw [Subalgebra.coe_mul, hg]
    change (r : Ω) * t * s = (r : Ω) * (aeval x (homogeneousComponent e f) / x i ^ e) * δ
    rw [mul_assoc (r : Ω), mul_assoc (r : Ω)]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff hpow, ← ht]
    ring
  obtain ⟨D', hD'⟩ := D.invertible I
  obtain ⟨M', hM'⟩ := M.invertible I
  have h1D : (1 : Ω) ∈ D.sub I * D' := by rw [hD']; exact Submodule.mem_one.mpr ⟨1, map_one _⟩

  have hgs : (g : Ω) ∈ Submodule.span (chartRing k x I) {s} * D' := by
    have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (g : Ω)) h1D
    rw [mul_one, ← mul_assoc] at this
    exact mul_le_mul' hgD le_rfl this
  have hsy' : s * y ∈ idealMod (x := x) pp I * (D.sub I * M.sub I) := by
    rw [SubSystem.twist_sub_eq_mul_of_line, SubSystem.twist_sub_eq_mul_of_line] at hsy
    exact hsy
  have hgy : Submodule.span (chartRing k x I) {(g : Ω) * y} ≤ idealMod (x := x) pp I * M.sub I := by
    calc Submodule.span (chartRing k x I) {(g : Ω) * y}
        ≤ Submodule.span (chartRing k x I) {s} * D' * Submodule.span _ {y} := by
          rw [Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.mul_mem_mul hgs (Submodule.mem_span_singleton_self y)
      _ = D' * Submodule.span _ {s * y} := by
          rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span]; ring
      _ ≤ D' * (idealMod (x := x) pp I * (D.sub I * M.sub I)) := by
          gcongr
          rw [Submodule.span_le, Set.singleton_subset_iff]; exact hsy'
      _ = idealMod (x := x) pp I * M.sub I * (D.sub I * D') := by ring
      _ = idealMod (x := x) pp I * M.sub I := by rw [hD', mul_one]

  have hyM : Submodule.span (chartRing k x I) {y} * M' ≤ idealMod (x := x) pp I := by
    intro z hz
    have hz1 : z ∈ (1 : Submodule (chartRing k x I) Ω) := by
      rw [← hM']
      refine (mul_le_mul' ?_ le_rfl : _ ≤ M.sub I * M') hz
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hz1
    have hgz : (g : Ω) * algebraMap (chartRing k x I) Ω r ∈ idealMod (x := x) pp I := by
      have hle : Submodule.span (chartRing k x I) {(g : Ω)} * (Submodule.span _ {y} * M') ≤
          idealMod (x := x) pp I := by
        calc Submodule.span (chartRing k x I) {(g : Ω)} * (Submodule.span _ {y} * M')
            = Submodule.span _ {(g : Ω) * y} * M' := by
              rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span]; ring
          _ ≤ idealMod (x := x) pp I * M.sub I * M' := by gcongr
          _ = idealMod (x := x) pp I := by rw [mul_assoc, hM', mul_one]
      exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hz)
    exact ((mem_or_mem hpp hZ hX g r hgz).resolve_left hgI)
  have hle : Submodule.span (chartRing k x I) {y} ≤ idealMod (x := x) pp I * M.sub I :=
    calc Submodule.span (chartRing k x I) {y}
        = Submodule.span (chartRing k x I) {y} * M' * M.sub I := by
          rw [mul_assoc, mul_comm M', hM', mul_one]
      _ ≤ idealMod (x := x) pp I * M.sub I := by gcongr
  exact hle (Submodule.mem_span_singleton_self y)
end SectionMulInj
end GroundTheory.Heights₂.Heights.Kleiman

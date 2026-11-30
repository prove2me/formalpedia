-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:00:06.420279+00:00
-- url     : https://prove2.me/submissions/70dc3704-2ec4-4f51-85df-104f7fece1a3

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Theorems.hex_e9.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll_teich
import Theorems.hex_6e.hex_36.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_start
import Theorems.hex_08.hex_53.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tendsto_radSeq
import Theorems.hex_5b.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_SeqCauchy_twistFrob
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_51.hex_91.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_res
import Theorems.hex_3d.hex_6b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_sub
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_80.hex_7a.Thm_GroundTheory_PAdicHodge_TeichLift_exists_glue
import Theorems.hex_c0.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_add_add_le_max
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_87.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_sub_comm
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A A' : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (hAA : A * A' = 1) (N : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hAσ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A i j) ≤ C)
    (hA'σ : ∀ i j, T.extNorm ρ (F.radPow ρ) (A' i j) ≤ C)
    (hA'σ2 : ∀ i j, T.extNorm ρ (F.radPow2 ρ) (A' i j) ≤ C)
    (hN : 8 * 2 ^ p ^ F.a * C ^ 2 * (F.powRadius ρ : ℝ) ^ (N * (p ^ F.a - 1)) ≤ 1) (i0 : Fin n) :
    ∃ v : Fin n → T.RobbaExt ρ, v ≠ 0 ∧ twistDiff (F := F) A N v = 0 := by
  obtain ⟨U, e, c, ha0, hU0, hUe, heb, hUC⟩ :=
    exists_start ha A A' hAA N hC hAσ hA'σ hA'σ2 hN i0
  have hq0 : p ^ F.a ≠ 0 := F.q_pos.ne'
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hgeo : ∀ ε > 0, ∃ J₀ : ℕ, ∀ J ≥ J₀, ‖c‖ / 2 / 2 ^ J ≤ ε := by
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := exists_pow_lt_of_lt_one (div_pos hε (half_pos ha0))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨J₀, fun J hJ => ?_⟩
    have h1 : ((1 : ℝ) / 2) ^ J ≤ (1 / 2) ^ J₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
    calc ‖c‖ / 2 / 2 ^ J = ‖c‖ / 2 * (1 / 2) ^ J := by rw [one_div_pow, mul_one_div]
      _ ≤ ‖c‖ / 2 * (ε / (‖c‖ / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans hJ₀.le) (half_pos ha0).le
      _ = ε := by field_simp

  have hC0' : SeqCauchy U (topRad ρ) ∧ SeqCauchy U (F.radPow ρ) := by
    have key : ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀, ∀ i,
        T.extNorm ρ (F.radPow ρ) (U J i - U K i) ≤ ε ∧ T.extNorm ρ (topRad ρ) (U J i - U K i) ≤ ε := by
      intro ε hε
      obtain ⟨J₀, hJ₀⟩ := hgeo (min ε (ε ^ p ^ F.a / C)) (lt_min hε (by positivity))
      refine ⟨J₀, fun J hJ K hK i => ?_⟩
      have hb : ∀ J K, J₀ ≤ J → J ≤ K → T.extNorm ρ (F.radPow ρ) (U J i - U K i) ≤ ε ∧
          T.extNorm ρ (topRad ρ) (U J i - U K i) ≤ ε := fun J K hJ hJK => by
        obtain ⟨h1, h2⟩ := hUC J K hJK i
        have h3 := hJ₀ J hJ
        refine ⟨h1.trans (h3.trans (min_le_left _ _)), ?_⟩
        refine (pow_le_pow_iff_left₀ (T.extNorm_nonneg _ _) hε.le hq0).1 (h2.trans ?_)
        calc C * (‖c‖ / 2 / 2 ^ J) ≤ C * (ε ^ p ^ F.a / C) :=
              mul_le_mul_of_nonneg_left (h3.trans (min_le_right _ _)) hC0.le
          _ = ε ^ p ^ F.a := by field_simp
      rcases le_total J K with h | h
      · exact hb J K hJ h
      · rw [T.extNorm_sub_comm, T.extNorm_sub_comm (topRad ρ)]
        exact hb K J hK h
    exact ⟨fun ε hε => (key ε hε).imp fun J₀ h J hJ K hK i => (h J hJ K hK i).2,
      fun ε hε => (key ε hε).imp fun J₀ h J hJ K hK i => (h J hJ K hK i).1⟩

  set x : (t : ℕ) → ℕ → Fin n → T.RobbaExt (F.radSeq ρ t) := fun t J => F.phiIter A N (U J) t
    with hxdef
  have hCt : ∀ t, SeqCauchy (x t) (topRad _) ∧
      SeqCauchy (x t) ⟨F.radSeq ρ (t + 1), (F.radSeq ρ (t + 1)).2.1, F.radSeq_succ_le ρ t⟩ := by
    intro t
    induction t with
    | zero => exact hC0'
    | succ t ih =>
      exact ⟨ih.1.twistFrob A N (F.radSeq_le ρ (t + 1)), ih.2.twistFrob A N (F.radSeq_le ρ (t + 1))⟩
  have hDt : ∀ t, SeqSmall (fun J => x (t + 1) J - fun i => T.res (F.radSeq_succ_le ρ t) (x t J i))
      (topRad (F.radSeq ρ (t + 1))) := by
    intro t
    induction t with
    | zero =>
      intro ε hε
      obtain ⟨J₀, hJ₀⟩ := hgeo ε hε
      refine ⟨J₀, fun J hJ i => ?_⟩
      change T.extNorm _ _ (twistDiff (F := F) A N (U J) i) ≤ ε
      rw [hUe J]
      exact (heb J i).trans (hJ₀ J hJ)
    | succ t ih =>
      have h := SeqSmall.twistFrob A N (F.radSeq_le ρ (t + 2)) ih
      refine fun ε hε => (h ε hε).imp fun J₀ hJ₀ J hJ i => ?_
      have e1 : (x (t + 2) J - fun i => T.res (F.radSeq_succ_le ρ (t + 1)) (x (t + 1) J i)) =
          F.twistFrob A N (F.radSeq ρ (t + 1)) (F.radSeq_le ρ (t + 2))
            (x (t + 1) J - fun i => T.res (F.radSeq_succ_le ρ t) (x t J i)) := by
        have h2 := twistFrob_res A N (F.radSeq_succ_le ρ t) (F.radSeq_le ρ (t + 1))
          (F.radSeq_le ρ (t + 2)) (x t J)
        have h3 : F.twistFrob A N (F.radSeq ρ (t + 1)) (F.radSeq_le ρ (t + 2)) (x (t + 1) J) -
              F.twistFrob A N (F.radSeq ρ (t + 1)) (F.radSeq_le ρ (t + 2))
                (fun j => T.res (F.radSeq_succ_le ρ t) (x t J j)) =
            F.twistFrob A N (F.radSeq ρ (t + 1)) (F.radSeq_le ρ (t + 2))
              (x (t + 1) J - fun i => T.res (F.radSeq_succ_le ρ t) (x t J i)) :=
          (twistFrob_sub A N (F.radSeq_le ρ (t + 2)) _ _).symm
        rw [← h3]
        exact congrArg₂ (· - ·) rfl h2.symm
      show T.extNorm _ (topRad (F.radSeq ρ (t + 2)))
        ((x (t + 2) J - fun i => T.res (F.radSeq_succ_le ρ (t + 1)) (x (t + 1) J i)) i) ≤ ε
      rw [e1]
      exact hJ₀ J hJ i

  have hglue : ∀ i, ∃ g : T.RobbaExt ρ, ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀,
      T.extNorm ρ (topRad ρ) (g - U J i) ≤ ε ∧ T.extNorm ρ (F.radPow ρ) (g - U J i) ≤ ε := by
    intro i
    refine exists_glue (F.radSeq ρ) (F.radSeq_succ_le ρ) (F.tendsto_radSeq ha ρ)
      (fun t J => x t J i) (fun t ε hε => ?_) (fun t ε hε => ?_)
    · obtain ⟨J₁, h1⟩ := (hCt t).1 ε hε
      obtain ⟨J₂, h2⟩ := (hCt t).2 ε hε
      exact ⟨max J₁ J₂, fun J hJ K hK => ⟨h1 J (le_of_max_le_left hJ) K (le_of_max_le_left hK) i,
        h2 J (le_of_max_le_right hJ) K (le_of_max_le_right hK) i⟩⟩
    · obtain ⟨J₀, h⟩ := hDt t ε hε
      refine ⟨J₀, fun J hJ => ?_⟩
      have := h J hJ i
      rw [← extNorm_neg, neg_sub]
      exact this
  choose g hg using hglue
  refine ⟨g, fun hv => ?_, ?_⟩
  ·
    have hg0 : g i0 = 0 := congrFun hv i0
    obtain ⟨J₀, hJ₀⟩ := hg i0 (‖c‖ / 4) (by positivity)
    have h1 : T.extNorm ρ (F.radPow ρ) (g i0 - U J₀ i0) ≤ ‖c‖ / 4 := (hJ₀ J₀ le_rfl).2
    have h2 := hU0 J₀
    have h3 : T.extNorm ρ (F.radPow ρ) (T.ofAll _ (convAll_algebraMap_teich c) ρ) = ‖c‖ := extNorm_ofAll_teich _ c
    have e1 : T.ofAll _ (convAll_algebraMap_teich c) ρ = -((g i0 - U J₀ i0) + (U J₀ i0 - T.ofAll _ (convAll_algebraMap_teich c) ρ)) := by
      rw [hg0]; ring
    have h4 : T.extNorm ρ (F.radPow ρ) (T.ofAll _ (convAll_algebraMap_teich c) ρ) ≤ max (‖c‖ / 4) (‖c‖ / 2) := by
      rw [e1, extNorm_neg]
      exact (T.extNorm_add_le _ _ _).trans (max_le_max h1 h2)
    rw [h3] at h4
    have : max (‖c‖ / 4) (‖c‖ / 2) < ‖c‖ := max_lt (by linarith) (by linarith)
    linarith
  ·
    funext i
    rw [Pi.zero_apply]
    apply (T.extNorm_eq_zero_iff (topRad _)).1
    have key : ∀ ε > 0, T.extNorm _ (topRad _) (twistDiff (F := F) A N g i) ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδ, hsm⟩ := twistFrob_small A N (F.powRadius_le_self ρ) (topRad ρ) hε
      have hev : ∀ j, ∀ᶠ J in atTop, T.extNorm ρ (topRad ρ) (g j - U J j) ≤ δ := fun j => by
        obtain ⟨J₀, h⟩ := hg j δ hδ
        exact eventually_atTop.2 ⟨J₀, fun J hJ => (h J hJ).1⟩
      have hev2 : ∀ᶠ J in atTop, T.extNorm ρ (F.radPow ρ) (g i - U J i) ≤ ε := by
        obtain ⟨J₀, h⟩ := hg i ε hε
        exact eventually_atTop.2 ⟨J₀, fun J hJ => (h J hJ).2⟩
      have hev3 : ∀ᶠ J in atTop, T.extNorm _ (topRad _) (e J i) ≤ ε := by
        obtain ⟨J₀, h⟩ := hgeo ε hε
        exact eventually_atTop.2 ⟨J₀, fun J hJ => (heb J i).trans (h J hJ)⟩
      obtain ⟨J, hJ1, hJ2, hJ3⟩ := ((Filter.eventually_all.2 hev).and (hev2.and hev3)).exists
      have h1 : F.twistFrob A N ρ (F.powRadius_le_self ρ) g i =
          F.twistFrob A N ρ (F.powRadius_le_self ρ) (g - U J) i +
            F.twistFrob A N ρ (F.powRadius_le_self ρ) (U J) i := by
        rw [twistFrob_sub, Pi.sub_apply, sub_add_cancel]
      have h2 : twistDiff (F := F) A N (U J) i = e J i := congrFun (hUe J) i
      simp only [twistDiff, Pi.sub_apply] at h2 ⊢
      have e2 : F.twistFrob A N ρ (F.powRadius_le_self ρ) g i - T.res (F.powRadius_le_self ρ) (g i) =
          F.twistFrob A N ρ (F.powRadius_le_self ρ) (g - U J) i + e J i +
            -T.res (F.powRadius_le_self ρ) (g i - U J i) := by
        rw [h1, ← h2, map_sub]; ring
      rw [e2]
      refine (extNorm_add_add_le_max _ _ _ _).trans (max_le (hsm (g - U J) (fun j => hJ1 j) i)
        (max_le hJ3 ?_))
      rw [extNorm_neg, extNorm_res]
      exact hJ2
    have h0 := T.extNorm_nonneg (topRad (F.powRadius ρ)) (twistDiff (F := F) A N g i)
    by_contra hne
    have hpos : 0 < T.extNorm _ (topRad _) (twistDiff (F := F) A N g i) :=
      lt_of_le_of_ne h0 (Ne.symm hne)
    linarith [key _ (half_pos hpos)]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob

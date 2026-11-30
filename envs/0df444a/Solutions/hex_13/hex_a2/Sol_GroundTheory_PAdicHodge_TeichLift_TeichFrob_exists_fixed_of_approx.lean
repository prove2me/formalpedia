-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_fixed_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:29:08.506899+00:00
-- url     : https://prove2.me/submissions/ba8785ac-e0d6-4025-819b-f2a97ce1b45a

import Mathlib
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_5b.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_SeqCauchy_twistFrob
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_08.hex_53.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_tendsto_radSeq
import Theorems.hex_51.hex_91.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_res
import Theorems.hex_3d.hex_6b.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_twistFrob_sub
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_80.hex_7a.Thm_GroundTheory_PAdicHodge_TeichLift_exists_glue
import Theorems.hex_c0.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_add_add_le_max
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {ρ : Set.Ioo (0 : ℝ) 1}
    (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ) (U : ℕ → Fin n → T.RobbaExt ρ)
    (hU1 : SeqCauchy U (topRad ρ)) (hU2 : SeqCauchy U (F.radPow ρ))
    (hsmall : SeqSmall (fun J => twistDiff (F := F) A N (U J)) (topRad (F.powRadius ρ))) :
    ∃ g : Fin n → T.RobbaExt ρ, (∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ i,
        T.extNorm ρ (topRad ρ) (g i - U J i) ≤ ε ∧ T.extNorm ρ (F.radPow ρ) (g i - U J i) ≤ ε) ∧
      twistDiff (F := F) A N g = 0 := by

  set x : (t : ℕ) → ℕ → Fin n → T.RobbaExt (F.radSeq ρ t) := fun t J => F.phiIter A N (U J) t
    with hxdef
  have hCt : ∀ t, SeqCauchy (x t) (topRad _) ∧
      SeqCauchy (x t) ⟨F.radSeq ρ (t + 1), (F.radSeq ρ (t + 1)).2.1, F.radSeq_succ_le ρ t⟩ := by
    intro t
    induction t with
    | zero => exact ⟨hU1, hU2⟩
    | succ t ih =>
      exact ⟨ih.1.twistFrob A N (F.radSeq_le ρ (t + 1)), ih.2.twistFrob A N (F.radSeq_le ρ (t + 1))⟩
  have hDt : ∀ t, SeqSmall (fun J => x (t + 1) J - fun i => T.res (F.radSeq_succ_le ρ t) (x t J i))
      (topRad (F.radSeq ρ (t + 1))) := by
    intro t
    induction t with
    | zero =>
      intro ε hε
      obtain ⟨J₀, hJ₀⟩ := hsmall ε hε
      refine ⟨J₀, fun J hJ i => ?_⟩
      change T.extNorm _ _ (twistDiff (F := F) A N (U J) i) ≤ ε
      exact hJ₀ J hJ i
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
  refine ⟨g, fun ε hε => ?_, ?_⟩
  ·
    choose J₀ hJ₀ using fun i => hg i ε hε
    exact ⟨Finset.univ.sup J₀, fun J hJ i =>
      hJ₀ i J ((Finset.le_sup (Finset.mem_univ i)).trans hJ)⟩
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
      have hev3 : ∀ᶠ J in atTop, T.extNorm _ (topRad _) (twistDiff (F := F) A N (U J) i) ≤ ε := by
        obtain ⟨J₀, h⟩ := hsmall ε hε
        exact eventually_atTop.2 ⟨J₀, fun J hJ => h J hJ i⟩
      obtain ⟨J, hJ1, hJ2, hJ3⟩ := ((Filter.eventually_all.2 hev).and (hev2.and hev3)).exists
      have h1 : F.twistFrob A N ρ (F.powRadius_le_self ρ) g i =
          F.twistFrob A N ρ (F.powRadius_le_self ρ) (g - U J) i +
            F.twistFrob A N ρ (F.powRadius_le_self ρ) (U J) i := by
        rw [twistFrob_sub, Pi.sub_apply, sub_add_cancel]
      simp only [twistDiff, Pi.sub_apply] at hJ3 ⊢
      have e2 : F.twistFrob A N ρ (F.powRadius_le_self ρ) g i - T.res (F.powRadius_le_self ρ) (g i) =
          F.twistFrob A N ρ (F.powRadius_le_self ρ) (g - U J) i +
            (F.twistFrob A N ρ (F.powRadius_le_self ρ) (U J) i - T.res (F.powRadius_le_self ρ) (U J i)) +
            -T.res (F.powRadius_le_self ρ) (g i - U J i) := by
        rw [h1, map_sub]; ring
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

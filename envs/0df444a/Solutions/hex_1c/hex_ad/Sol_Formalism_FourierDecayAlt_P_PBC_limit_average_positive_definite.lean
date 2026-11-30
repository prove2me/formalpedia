-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.limit_average_positive_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:32.000257+00:00
-- url     : https://prove2.me/submissions/249520e7-336b-4800-a06f-a9cd22af662f

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
import Theorems.hex_97.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBC_GermData_phiRG_bdd
import Theorems.hex_dd.hex_a0.Thm_Formalism_FourierDecayAlt_P_PBC_limit_average_translate_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_fd.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBC_phiRG_psd
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


section
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
section
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)
private lemma bdd_finset_sum {β ι : Type} (s : Finset ι) (g : ι → β → ℂ) (hg : ∀ i ∈ s, crystallineComparison.Bdd (g i)) :
    crystallineComparison.Bdd (fun x => ∑ i ∈ s, g i x) := by
  choose! B hB using hg
  exact ⟨∑ i ∈ s, B i, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hB i hi x)⟩
private lemma lim_finset_sum_of_isMean (hL : crystallineComparison.IsMean LIM) {ι : Type} (s : Finset ι) (g : ι → Λ → ℂ)
    (hg : ∀ i ∈ s, crystallineComparison.Bdd (g i)) : LIM (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, LIM (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun _ : Λ => (0 : ℂ)) = (0 : ℂ) • (fun _ : Λ => (1 : ℂ)) := by funext; simp
    simp only [Finset.sum_empty]
    rw [e, hL.2.1 _ _ ⟨1, fun _ => by simp⟩, zero_mul]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, crystallineComparison.Bdd (g j) := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have e : (fun x => ∑ j ∈ insert i s, g j x) = g i + fun x => ∑ j ∈ s, g j x := by
      funext x; simp [Finset.sum_insert hi]
    rw [e, Finset.sum_insert hi, hL.1 _ _ (hg i (Finset.mem_insert_self _ _)) (bdd_finset_sum s g hs), ih hs]
end
end
end Formalism.FourierDecayAlt.P.PBC
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (hG : GermData Y U P Q hat) (κ : H → H → ℂ) (hκ : TB.PSDOn Y κ) (hL : crystallineComparison.IsMean LIM)
    (S : Finset (crystallineComparison.V f)) (hS : ∀ σ ∈ S, σ ∈ Λ) (c : crystallineComparison.V f → ℂ) :
    0 ≤ (∑ σ ∈ S, ∑ σ' ∈ S, A0 Λ LIM Y κ U P Q (σ - σ') * c σ * conj (c σ')).re := by
  classical
  have qf : ∀ X : crystallineComparison.V f, 0 ≤ ∑ σ ∈ S, ∑ σ' ∈ S, phiRG Y κ U P Q (X + σ') (X + σ) * c σ * conj (c σ') := by
    intro X
    have hinj : Set.InjOn (fun σ => X + σ) S := fun a _ b _ h => add_left_cancel h
    have h := (phiRG_psd Y κ hκ U P Q hG.blk (S.image fun σ => X + σ)).dotProduct_mulVec_nonneg
      (fun t => c ((t : crystallineComparison.V f) - X))
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum] at h
    rw [Finset.sum_coe_sort (S.image fun σ => X + σ) (fun i => ∑ j : ↥(S.image fun σ => X + σ),
      star (c (i - X)) * (phiRG Y κ U P Q i j * c (j - X)))] at h
    rw [Finset.sum_image hinj] at h
    have e : ∀ x ∈ S, (∑ j : ↥(S.image fun σ => X + σ),
        star (c (X + x - X)) * (phiRG Y κ U P Q (X + x) ↑j * c (↑j - X))) =
        ∑ σ ∈ S, phiRG Y κ U P Q (X + x) (X + σ) * c σ * conj (c x) := by
      intro x _
      rw [Finset.sum_coe_sort (S.image fun σ => X + σ)
        (fun j => star (c (X + x - X)) * (phiRG Y κ U P Q (X + x) j * c (j - X))), Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [add_sub_cancel_left, Complex.star_def]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm] at h
    exact h
  obtain ⟨CR, hCR⟩ := hG.phiRG_bdd κ
  have hb : ∀ σ σ' : crystallineComparison.V f, crystallineComparison.Bdd (fun x : Λ =>
      phiRG Y κ U P Q ((x : crystallineComparison.V f) + σ') ((x : crystallineComparison.V f) + σ) * c σ * conj (c σ')) := fun σ σ' =>
    ⟨CR * ‖c σ‖ * ‖c σ'‖, fun x => by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      gcongr
      exact hCR _ _⟩
  have e1 : ∀ σ ∈ S, ∀ σ' ∈ S, A0 Λ LIM Y κ U P Q (σ - σ') * c σ * conj (c σ') =
      LIM (fun x : Λ => phiRG Y κ U P Q ((x : crystallineComparison.V f) + σ') ((x : crystallineComparison.V f) + σ) * c σ * conj (c σ')) := by
    intro σ _ σ' hσ'
    have hb0 : crystallineComparison.Bdd (fun x : Λ => phiRG Y κ U P Q ((x : crystallineComparison.V f) + σ') ((x : crystallineComparison.V f) + σ)) :=
      ⟨CR, fun _ => hCR _ _⟩
    rw [limit_average_translate_eq Λ LIM hG κ hL (hS σ' hσ'), mul_assoc, mul_comm, ← hL.2.1 _ _ hb0]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl (e1 σ hσ)]
  rw [Finset.sum_congr rfl fun σ _ => (lim_finset_sum_of_isMean Λ LIM hL S _ fun σ' _ => hb σ σ').symm]
  rw [← lim_finset_sum_of_isMean Λ LIM hL S _ fun σ _ => bdd_finset_sum S _ fun σ' _ => hb σ σ']
  refine (hL.2.2.1 _ (bdd_finset_sum S _ fun σ _ => bdd_finset_sum S _ fun σ' _ => hb σ σ') fun x => ?_).1
  have := Complex.le_def.mp (qf x)
  simp only [Complex.zero_re, Complex.zero_im] at this
  exact ⟨this.1, this.2.symm⟩
end Formalism.FourierDecayAlt.P.PBC

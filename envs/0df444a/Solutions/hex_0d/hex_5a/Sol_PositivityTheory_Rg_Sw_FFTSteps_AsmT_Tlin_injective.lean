-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.AsmT.Tlin_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:44:04.589532+00:00
-- url     : https://prove2.me/submissions/307d4a2b-1d37-4bfb-bd3d-3ed08c9cab05

import Definitions.hex_49.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyT
import Definitions.hex_57.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_Assembly
import Theorems.hex_f4.hex_c0.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmT_continuous_Mk
import Theorems.hex_69.hex_6f.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmT_Mk_psd
import Theorems.hex_ab.hex_55.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmT_Mk_one
import Theorems.hex_34.hex_f7.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmT_eval_Tf_inv
import Theorems.hex_c1.hex_3b.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmA_continuous_act_eval
import Theorems.hex_9d.hex_e7.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmA_eval_sub
import Theorems.hex_fa.hex_ff.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmA_exists_points
import Theorems.hex_68.hex_ee.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmA_gipL_apply
import Theorems.hex_0f.hex_25.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmA_totalDegree_sub_le
import Theorems.hex_e3.hex_a7.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmT_Tf_deg
import Theorems.hex_dd.hex_c6.Thm_PositivityTheory_Rg_Sw_FFTSteps_AsmT_integrable_eval_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped ComplexOrder Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.AsmT
open AsmA
attribute [local irreducible] Tf
variable {ι A B : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B]
namespace PositivityTheory.Rg.Sw.FFTSteps.AsmT
theorem _root_.solution (hS : Stable) (hE : Ext) (hA : Avg) (hP : Pos) (d : ℕ) :
    Function.Injective (Tlin (ι := ι) (A := A) (B := B) hS hA d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq0
  by_contra hne
  have hq : (q : PV ι A B) ≠ 0 := fun h => hne (Subtype.ext h)
  have hqI : IsInv (q : PV ι A B) := (Submodule.mem_inf.mp q.2).2
  have hqd : (q : PV ι A B).totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp (Submodule.mem_inf.mp q.2).1
  set W := restrictTotalDegree ((ι × A) ⊕ (ι × B)) ℂ d
  obtain ⟨c, hc⟩ := exists_points W ((gipL hP (q : PV ι A B)).comp W.subtype)
  have hsubW : ∀ k, sub 1 (Mk (ι := ι) (A := A) (B := B) k) (q : PV ι A B) ∈ W := fun k =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_sub_le _ _ _).trans hqd)
  have hΨ : ∀ k, gip (sub 1 (Mk (ι := ι) (A := A) (B := B) k) (q : PV ι A B)) (q : PV ι A B) =
      ∑ z ∈ c.support, c z * eval (act 1 (Mk (ι := ι) (A := A) (B := B) k) z) (q : PV ι A B) := by
    intro k
    have h := hc ⟨_, hsubW k⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, gipL_apply, Finsupp.sum] at h
    rw [h]
    simp only [AsmA.eval_sub]
  have hΨc : Continuous fun k => gip (sub 1 (Mk (ι := ι) (A := A) (B := B) k) (q : PV ι A B)) (q : PV ι A B) := by
    simp_rw [hΨ]
    exact continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_act_eval continuous_const continuous_Mk z _)
  have hint : Integrable (fun k => gip (sub 1 (Mk (ι := ι) (A := A) (B := B) k) (q : PV ι A B)) (q : PV ι A B))
      (Formalism.REAL.muK (fun _ : Fin (NN ι A B) => true)) :=
    integrableOn_univ.mp (hΨc.continuousOn.integrableOn_compact isCompact_univ)
  have hTW : Tf hA (q : PV ι A B) ∈ W := (mem_restrictTotalDegree _ _ _).mpr ((Tf_deg hA _).trans hqd)
  have hT0 : Tf hA (q : PV ι A B) = 0 := congrArg Subtype.val hq0
  have hgipT : gip (Tf hA (q : PV ι A B)) (q : PV ι A B) =
      ∫ k, gip (sub 1 (Mk (ι := ι) (A := A) (B := B) k) (q : PV ι A B)) (q : PV ι A B) ∂(Formalism.REAL.muK (fun _ : Fin (NN ι A B) => true)) := by
    have h := hc ⟨_, hTW⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, gipL_apply, Finsupp.sum] at h
    rw [h]
    simp_rw [hΨ]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [eval_Tf_inv hE hA hqI z, integral_const_mul]
    · intro z _
      exact (integrable_eval_act hA (fun _ => 1) (Mk (ι := ι) (A := A) (B := B)) continuous_const continuous_Mk z _).const_mul _
  have hgip0 : gip (Tf hA (q : PV ι A B)) (q : PV ι A B) = 0 := by
    rw [hT0]; simp [gip]
  have hre : 0 < ∫ k, (gip (sub 1 (Mk (ι := ι) (A := A) (B := B) k) (q : PV ι A B)) (q : PV ι A B)).re
      ∂(Formalism.REAL.muK (fun _ : Fin (NN ι A B) => true)) := by
    refine (Complex.continuous_re.comp hΨc).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))
      (fun k => (hP ι A B (Mk (ι := ι) (A := A) (B := B) k) (Mk_psd k) _).1) (x := 1) ?_
    have h1 := (hP ι A B (Mk (ι := ι) (A := A) (B := B) 1) (Mk_psd 1) (q : PV ι A B)).2.2 (by rw [Mk_one]; exact Matrix.PosDef.one) hq
    exact h1.ne'
  have hcomm : (∫ k, gip (sub 1 (Mk (ι := ι) (A := A) (B := B) k) (q : PV ι A B)) (q : PV ι A B)
      ∂(Formalism.REAL.muK (fun _ : Fin (NN ι A B) => true))).re =
      ∫ k, (gip (sub 1 (Mk (ι := ι) (A := A) (B := B) k) (q : PV ι A B)) (q : PV ι A B)).re
      ∂(Formalism.REAL.muK (fun _ : Fin (NN ι A B) => true)) := by
    have := Complex.reCLM.integral_comp_comm hint
    simpa using this.symm
  rw [← hgipT, hgip0] at hcomm
  simp at hcomm
  linarith
end PositivityTheory.Rg.Sw.FFTSteps.AsmT

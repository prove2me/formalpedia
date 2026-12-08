-- Prove2me | solution 1 for GlobalTheory.CuspQuot.hasCuspImage_of_splitInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:08:08.171576+00:00
-- url     : https://prove2.me/submissions/835098ae-4f5c-416f-b429-b1cc4fc177d1

import Mathlib
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
import Theorems.hex_09.hex_8b.Thm_GlobalTheory_CuspQuot_hasCuspImage_of_disjoint
import Theorems.hex_4b.hex_ba.Thm_GlobalTheory_CuspQuot_isKFinL2_toL2
import Theorems.hex_38.hex_40.Thm_GlobalTheory_CuspQuot_isKFinL2_map
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2a.hex_39.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_completeSpace
import Theorems.hex_84.hex_9d.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_orthogonal
import Theorems.hex_53.hex_38.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_starProjection_apply
import Theorems.hex_c9.hex_da.Thm_GlobalTheory_AutomorphicL2Unitary_isUnitaryRep_R
import Theorems.hex_12.hex_9e.Thm_GlobalTheory_CovolGL_finvol
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_CuspQuot_eq_zero_of_mem_weakIn
import Theorems.hex_9b.hex_cd.Thm_GlobalTheory_CuspQuot_isStable_weakIn
import Theorems.hex_10.hex_c3.Thm_GlobalTheory_CuspQuot_memL2_of_bound
import Theorems.hex_97.hex_02.Thm_GlobalTheory_CuspQuot_mem_weakIn
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_CuspRep_CuspidalL2GL_IsFinitePartOf_classes_le
import Theorems.hex_e6.hex_c0.Thm_GlobalTheory_CuspRep_CuspidalL2GL_isIrredSubrep_map
import Theorems.hex_db.hex_0b.Thm_GlobalTheory_CuspRep_CuspidalL2GL_leftInv_of_mem_cuspCont
import Theorems.hex_81.hex_9d.Thm_GlobalTheory_CuspRep_CuspidalL2GL_toL2_mem_classes
import Theorems.hex_97.hex_a3.Thm_GlobalTheory_DiscreteSum_eq_zero_of_isHilbertSum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_de.hex_ea.Thm_GlobalTheory_Published_CuspFiniteVectorsGL_of_Rcusp
import Theorems.hex_99.hex_ef.Thm_GlobalTheory_Published_CuspFormsBoundedGL_of_invariant
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.CuspQuot
theorem _root_.solution (hP : GlobalTheory.Published.CuspidalSpectrumGL) {φ : Sm E a} (h : IsCuspForm φ) (hne : φ ≠ 0)
    (hi : ∀ (t : ℝ) g, φ.1 (splitCentre E a t * g) = φ.1 g) : HasCuspImage φ := by
  let μ : Measure (GA E a) := Measure.haar
  obtain ⟨_, _⟩ := GlobalTheory.CovolGL.finvol E a μ
  have hc := mem_cuspCont_of_isCuspForm h hi
  obtain ⟨C, hC⟩ := hP.2.2.of_invariant h hi
  have hl := leftInv_of_mem_cuspCont hc
  have hm : MemL2Quotient (latticeGL E a) μ φ.1 := memL2_of_bound hc.1 hl hC
  have h0 : hm.toL2 ≠ 0 := toL2_ne_zero hm hc.1 fun e => hne (Subtype.ext e)
  obtain ⟨ι, W, hW, hs⟩ := (hP.1 E a μ).1
  obtain ⟨i, y, hy, hyi⟩ : ∃ i, ∃ y ∈ W i, ⟪y, (⟨hm.toL2, toL2_mem_cuspidal hm hc⟩ : L2cusp μ)⟫_ℂ ≠ 0 := by
    by_contra! h
    exact h0 (congrArg Subtype.val (GlobalTheory.DiscreteSum.eq_zero_of_isHilbertSum hs h))
  obtain ⟨π, hπ⟩ := hP.2.1.of_Rcusp (hW i)
  have hH := (isIrredSubrep_map (hW i)).1
  have hy' : y.1 ∈ (W i).map (L2cusp μ).subtype := ⟨y, hy, rfl⟩
  generalize (W i).map (L2cusp μ).subtype = H at hπ hH hy'
  have := hH.completeSpace
  have hu := isUnitaryRep_R (latticeGL E a) μ
  have hV : ∀ ψ ∈ π.V, Continuous ψ.1 ∧ LeftInv (latticeGL E a) ψ.1 ∧ ∃ C : ℝ, ∀ g, ‖ψ.1 g‖ ≤ C := fun ψ hψ =>
    have h1 := mem_cuspCont_of_isCuspForm (π.cusp ψ hψ) (hπ.normalised ψ hψ)
    ⟨h1.1, leftInv_of_mem_cuspCont h1, hP.2.2.of_invariant (π.cusp ψ hψ) (hπ.normalised ψ hψ)⟩
  obtain ⟨ψ, hψ, e⟩ := hπ.kfin _ (H.starProjection_apply_mem hm.toL2)
    (isKFinL2_map (hH.starProjection_apply hu) (isKFinL2_toL2 h.1 hm))
  obtain ⟨p1, p2, C', p3⟩ := hV ψ hψ
  refine hasCuspImage_of_disjoint π (isStable_weakIn (hH.orthogonal hu)) (Submodule.disjoint_def.2 fun x h1 h2 => ?_) hψ
    (fun e0 => hyi ?_) ?_
  · obtain ⟨q1, q2, C, q3⟩ := hV x h2
    exact eq_zero_of_mem_weakIn q1 q3 (mem_weakIn hH q1 q2 q3
      (hπ.classes_le (toL2_mem_classes h2 (hπ.finitePartMemL2 x h2))) (hπ.finitePartMemL2 x h2).lift_toL2_ae_eq) h1
  · subst e0
    have e1 : H.starProjection hm.toL2 = 0 :=
      l2DiscreteQuotient_ext_iff_lift_ae_eq.2 (e.trans (Filter.EventuallyEq.symm (ae_quotMeasure_iff.1 (Lp.coeFn_zero ℂ 2 _))))
    exact (Submodule.starProjection_apply_eq_zero_iff _).1 e1 y.1 hy'
  · exact mem_weakIn (C := C + C') (hH.orthogonal hu) (hc.1.sub p1)
      (fun γ hγ g => congrArg₂ (· - ·) (hl γ hγ g) (p2 γ hγ g))
      (fun g => (norm_sub_le _ _).trans (add_le_add (hC g) (p3 g))) (H.sub_starProjection_mem_orthogonal hm.toL2)
      (Filter.EventuallyEq.trans (ae_quotMeasure_iff.1 (Lp.coeFn_sub _ _)) (hm.lift_toL2_ae_eq.sub e))
end GlobalTheory.CuspQuot

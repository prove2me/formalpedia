-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelDimEq_full_4535df9d3339
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:17:09.046703+00:00
-- url     : https://prove2.me/submissions/caba91a0-93cf-4574-8303-e596eea77190

import Mathlib
import Definitions.hex_09.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherExtra
import Definitions.hex_78.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PReindexDim
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_4d.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSide
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Arith_Abelian_Jacobian_ringKrullDim_eq_trdeg
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_8e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ReindexDim_proof_2bc90f007790
import Theorems.hex_28.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_trdeg_chartRing_eq_f65fd691e273
import Theorems.hex_c1.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_quotient_mIdealOver_c3180b9b5657
import Theorems.hex_20.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_homogeneousComponent_mem_primeOf_077b7ab281b2
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelDimEq
theorem _root_.solution : ModelDimEq.Statement := by
  intro F _ K _ _ ι _ Ω _ _ y k₀ N e hmod d
  obtain ⟨hnz, hsame⟩ := hmod
  choose c hc using hnz
  obtain ⟨c', hc', htr⟩ := exists_trdeg_chartRing_eq y _ hsame c hc
  have hy := trdeg_quotient_mIdealOver (F := F) y c hc
  have hx := trdeg_quotient_mIdealOver (F := F) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) c' hc'
  rw [← htr, Fintype.card_unit] at hx

  have _ : (mIdealOver F y).IsPrime := RingHom.ker_isPrime _
  have _ : (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀))).IsPrime :=
    RingHom.ker_isPrime _
  have hfin := trdeg_lt_aleph0_of_finiteType (R := F) (S := MvPolynomial (Σ k, ι k) F ⧸ mIdealOver F y)
  rw [hy] at hfin
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 (lt_of_le_of_lt le_self_add hfin)
  have dimy : ringKrullDim (MvPolynomial (Σ k, ι k) F ⧸ mIdealOver F y) = ((t + Fintype.card K : ℕ) : ℕ∞) := by
    rw [GroundTheory.Arith.Abelian.Jacobian.ringKrullDim_eq_trdeg F, hy, ht]
    simp
  have dimx : ringKrullDim (Kleiman.Poly F N ⧸ Kleiman.primeOf (S := F) (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) =
      ((t + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← ReindexDim.proof F (ι k₀) Ω (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀) N e,
      GroundTheory.Arith.Abelian.Jacobian.ringKrullDim_eq_trdeg F, hx, ht]
    simp
  have hrel : relDim (mIdealOver F y) = ((t : ℕ) : WithBot (WithTop ℤ)) := by
    unfold relDim
    rw [dimy]
    have e₁ : WithBot.map (fun d : ℕ∞ => WithTop.map (fun e : ℕ => (e : ℤ) - Fintype.card K) d)
        ((((t + Fintype.card K : ℕ) : ℕ∞)) : WithBot ℕ∞) =
        (((((t + Fintype.card K : ℕ) : ℤ) - Fintype.card K : ℤ) : WithTop ℤ) : WithBot (WithTop ℤ)) := rfl
    rw [e₁, Nat.cast_add, add_sub_cancel_right]
    rfl
  rw [hrel]
  constructor
  · intro h
    have h' := h.dim
    rw [dimx] at h'
    have htd : t + 1 = d + 1 := by exact_mod_cast h'
    rw [show t = d by omega]
  · intro h
    have htd : t = d := by exact_mod_cast h
    refine ⟨inferInstance, fun p hp n => Kleiman.homogeneousComponent_mem_primeOf _ hp n, le_rfl,
      ⟨e (c k₀), ?_⟩, by rw [dimx, htd]⟩
    rw [Kleiman.mem_primeOf_of_isHomogeneous _ (isHomogeneous_X F _), aeval_X]
    simpa [IndefiniteRowSideFullHecke.Kleiman2.blockVec] using hc k₀
end ModelDimEq
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

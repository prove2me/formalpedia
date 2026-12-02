-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedGraphImage_fibre_deg_6188fbd1e77c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:16:00.782774+00:00
-- url     : https://prove2.me/submissions/282c522c-2cc3-4ad5-8220-e17641fb50e2

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_68.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphImage
import Theorems.hex_2f.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphImage_image_eq_3460d293b2bc
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_66.hex_91.Thm_P2M_GroundTheory_Heights__Heights_DualArithVar_proof_4a52428ded73
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b
import Theorems.hex_ed.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_DualLineSemipositive_proof_e177cbc37e01
import Theorems.hex_8b.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_DualTopSimpleStacked_proof_79d4b642ec4b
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
import Theorems.hex_e3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FsLineSmooth_proof_04d97fb10246
import Theorems.hex_6b.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_GrassArithVar_proof_8ad13730cde1
import Theorems.hex_73.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfModel_proof_a3d5592fe336
import Theorems.hex_04.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsomInvariance_proof_abfd41f7b4c0
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_f1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionCycle_proof_66fb8ab5357f
import Theorems.hex_1f.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFifth_proof_593927831470
import Theorems.hex_fb.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionIntegral_proof_f9409fa74240
import Theorems.hex_1d.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionSecond_proof_8115ad68639e
import Theorems.hex_7c.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Inter_ChartRankAdjoin_proof_6c9e7d5dfa01
import Theorems.hex_b0.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Inter_Conservation_proof_64ddc3fb2a9b
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_e9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_GenericPointExists_proof_ea6d93ea06df
import Theorems.hex_49.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_InductiveIntersectionFormula_proof_1eabbcf8aa5d
import Theorems.hex_92.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardArithIntersection_proof_f5a8d74a2887
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_f8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Inter_RatR_proof_123a7cd2d031
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_4c.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumIsFieldIntersection_proof_69885316002f
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_5d.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumRatSection_proof_1f2dabfb1efd
import Theorems.hex_be.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Numbers_proof_2e980415e0ce
import Theorems.hex_9e.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabDivCycle_proof_3cb2a32c78c1
import Theorems.hex_89.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabMultiHomogIdeal_proof_6afd59a7e16a
import Theorems.hex_4f.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VocabMultiHomog_proof_8751c6dffe37
import Theorems.hex_39.hex_92.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_C_mul_X_not_mem_c24d19045cdc
import Theorems.hex_ce.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_isMultiHomog_C_mul_4b872b3818b8
import Theorems.hex_f8.hex_70.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_isMultiHomog_X_int_8e863592d3d5
import Theorems.hex_8a.hex_05.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_linForm_stackedDiag_4d9d249cf914
import Theorems.hex_3a.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_minor_mem_2b64cbc16f0e
import Theorems.hex_81.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_second_not_mem_c52acafa4f4d
import Theorems.hex_f9.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedGraphImage
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
namespace GroundTheory.Heights₂.Heights.StackedGraphImage
theorem _root_.solution (hGr : GraphStatement) (hDim : FibreDimStatement) {F F' : HermLattice K i}
    {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hi : 1 ≤ i) (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K))
    (G : GenFibre inrV (stackedGraph b' a))
    (J : IFamily G.Φ (fibreIdx (stackedBlocks T) (Sum.inr : Unit → Unit ⊕ Unit)))
    (hJ : IsFieldIntersection J) :
    J (ReciprocityTheory.ChartRestriction.G.AI.I4.fibreIdeal Sum.inr G) 0 Fin.elim0 = 1 := by
  have hP' : IsArithVar (dualIdeal b') i :=
    DualArithVar.proof (CoordConeArithVar.proof IntDomainDim.proof) K i F' T b' hi
  have hP : IsArithVar (dualIdeal b) i :=
    DualArithVar.proof (CoordConeArithVar.proof IntDomainDim.proof) K i F T b hi
  have hprime : (dualIdeal b').IsPrime := hP'.2.1.1
  have ha : ∀ t, a t ≠ 0 := by
    intro t h0
    apply b.ne_zero t
    apply Subtype.ext
    rw [hab t, h0, zero_smul]
    rfl
  obtain ⟨t₀, ht₀⟩ := hP'.2.1.2.2 ()
  have hlin : (C (a t₀) * X ⟨(), t₀⟩ : MRing (dualBlocks T)) ∉ dualIdeal b' :=
    TopDualSimpleStacked.C_mul_X_not_mem hprime hP'.2.2.1 (ha t₀) ht₀
  have hform : ∀ q : Σ _ : Unit, T,
      IsMultiHomog (linForm (stackedDiag a) q) ((fun _ _ => 1 : Unit → Unit → ℕ) q.1) := by
    rintro ⟨u, t⟩
    cases u
    rw [TopDualSimpleStacked.linForm_stackedDiag]
    have h := TopDualSimpleStacked.isMultiHomog_C_mul
      (TopDualSimpleStacked.isMultiHomog_X_int (ι := dualBlocks T) () t) (a t)
    have he : (Pi.single () 1 : Unit → ℕ) = fun _ => 1 := by
      funext u
      cases u
      simp
    rwa [he] at h
  have hΓ : IsArithVar (stackedGraph b' a) i :=
    (hGr Unit (dualBlocks T) Unit (dualBlocks T) (dualIdeal b') i (linForm (stackedDiag a)) (fun _ _ => 1) hP'
      hform (fun _ => ⟨t₀, by rw [TopDualSimpleStacked.linForm_stackedDiag]; exact hlin⟩)).1
  have hIm : IsArithVar (imageZ inrV (stackedGraph b' a)) i := by
    rw [image_eq hab]
    exact hP
  have hpt : IsProjVarF (ReciprocityTheory.ChartRestriction.G.AI.I4.fibreIdeal Sum.inr G) 0 :=
    hDim Unit (dualBlocks T) (Unit ⊕ Unit) (stackedBlocks T) Sum.inr inrV _ i 0 G isBlockMap_inr hΓ hIm
  have hmem : ∀ f, f ∈ stackedGraph b' a ↔ aeval G.x' f = 0 := fun f => by
    rw [← RingHom.mem_ker, G.genericFibre_ker_target]

  have hx0 : G.x' ⟨Sum.inl (), t₀⟩ ≠ 0 := by
    intro h
    have hm : (X ⟨Sum.inl (), t₀⟩ : MRing (stackedBlocks T)) ∈ stackedGraph b' a :=
      (hmem _).2 (by rw [aeval_X]; exact h)
    rw [stackedGraph, graphIdeal, RingHom.mem_ker, graphMap, eval₂Hom_X'] at hm
    exact ht₀ (Ideal.Quotient.eq_zero_iff_mem.1 (C_eq_zero.1 hm))
  have hy0 : G.x' ⟨Sum.inr (), t₀⟩ ≠ 0 := by
    intro h
    exact TopDualSimpleStacked.second_not_mem hprime a hlin
      ((hmem _).2 (by rw [graphSecond, aeval_X]; exact h))

  have haΦ : ∀ t, (a t : G.Φ) ≠ 0 := by
    intro t h
    have hm : (C (a t) : MRing (dualBlocks T)) ∈ dualIdeal b := by
      rw [← image_eq hab, ← G.ker_x, RingHom.mem_ker, aeval_C]
      simpa using h
    have h2 : a t ∈ (dualIdeal b).comap (C : ℤ →+* MRing (dualBlocks T)) := hm
    rw [hP.2.2.1] at h2
    exact ha t (Ideal.mem_bot.mp h2)

  have hrat : ∀ t, G.x' ⟨Sum.inl (), t⟩ / G.x' ⟨Sum.inl (), t₀⟩ =
      algebraMap G.Φ G.Φ' ((a t₀ : G.Φ) * G.x ⟨(), t⟩ / ((a t : G.Φ) * G.x ⟨(), t₀⟩)) := by
    intro t
    have hm := (hmem _).1 (TopDualSimpleStacked.minor_mem (dualIdeal b') a t₀ t)
    simp only [graphFirst, graphSecond, map_sub, map_mul, aeval_X, eq_intCast, map_intCast] at hm
    have c1 : G.x' ⟨Sum.inr (), t⟩ = algebraMap G.Φ G.Φ' (G.x ⟨(), t⟩) := G.compat ⟨(), t⟩
    have c0 : G.x' ⟨Sum.inr (), t₀⟩ = algebraMap G.Φ G.Φ' (G.x ⟨(), t₀⟩) := G.compat ⟨(), t₀⟩
    have hat : (a t : G.Φ') ≠ 0 := by
      rw [← map_intCast (algebraMap G.Φ G.Φ')]
      exact (map_ne_zero _).2 (haΦ t)
    rw [map_div₀, map_mul, map_mul, map_intCast, map_intCast, ← c1, ← c0,
      div_eq_div_iff hx0 (mul_ne_zero hat hy0)]
    linear_combination hm

  let ch : (k : FibreBlock (Sum.inr : Unit → Unit ⊕ Unit)) → fibreIdx (stackedBlocks T) Sum.inr k := fun
    | ⟨Sum.inl _, _⟩ => t₀
    | ⟨Sum.inr u, h⟩ => absurd ⟨u, rfl⟩ h
  have hz : ∀ k : FibreBlock (Sum.inr : Unit → Unit ⊕ Unit), G.x' ⟨k.1, ch k⟩ ≠ 0 := by
    rintro ⟨(u | u), h⟩
    · cases u
      exact hx0
    · exact absurd ⟨u, rfl⟩ h
  have hch : IsChart (ReciprocityTheory.ChartRestriction.G.AI.I4.fibreIdeal Sum.inr G) ch := by
    intro k
    rw [ReciprocityTheory.ChartRestriction.G.AI.I4.fibreIdeal, RingHom.mem_ker, aeval_X]
    exact hz k
  rw [hJ.1 _ _ _ hpt hch]
  have hdeg := Inter.ChartRankAdjoin.proof (FibreBlock (Sum.inr : Unit → Unit ⊕ Unit))
    (fibreIdx (stackedBlocks T) Sum.inr) G.Φ G.Φ' (fun q => G.x' ⟨q.1.1, q.2⟩) ch hz hpt.1.2.1
  have hbot : IntermediateField.adjoin G.Φ (Set.range fun q : Σ k : FibreBlock (Sum.inr : Unit → Unit ⊕ Unit),
      fibreIdx (stackedBlocks T) Sum.inr k => G.x' ⟨q.1.1, q.2⟩ / G.x' ⟨q.1.1, ch q.1⟩) = ⊥ := by
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro _ ⟨⟨⟨(u | u), h⟩, t⟩, rfl⟩
    · cases u
      exact IntermediateField.mem_bot.2 ⟨_, (hrat t).symm⟩
    · exact absurd ⟨u, rfl⟩ h
  change ((ptDeg (ReciprocityTheory.ChartRestriction.G.AI.I4.fibreIdeal Sum.inr G) ch : ℕ) : ℤ) = 1
  rw [ReciprocityTheory.ChartRestriction.G.AI.I4.fibreIdeal, hdeg, hbot, IntermediateField.finrank_bot, Nat.cast_one]
end GroundTheory.Heights₂.Heights.StackedGraphImage

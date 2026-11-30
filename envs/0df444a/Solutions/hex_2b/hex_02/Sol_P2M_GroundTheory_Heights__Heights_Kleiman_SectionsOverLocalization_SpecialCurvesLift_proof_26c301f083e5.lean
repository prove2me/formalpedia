-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_proof_26c301f083e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:44:25.462204+00:00
-- url     : https://prove2.me/submissions/ccee4376-5965-4df2-ba98-0386a86e20f0

import Mathlib
import Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_b1.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionPoints
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_63.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesLift
import Theorems.hex_e3.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_homogeneousComponent_map__3cde00c69d10
import Theorems.hex_a7.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_weightedHomogeneousComponent_map__e82eb7a47a36
import Theorems.hex_5f.hex_57.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_weightedHomogeneousComponent_oneBlock_6b52c0b638e7
import Theorems.hex_01.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_cone_mul_eq_zero_iff_eeeb4241dd34
import Theorems.hex_27.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_exists_locIn_eq_of_eq_f25a99696a5f
import Theorems.hex_54.hex_db.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesLift_chartRingOver_oneBlock_comp_30ae8039fda3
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
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_6c.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RestrictionPoints_proof_6639e6189584
import Theorems.hex_ba.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mul_block_f05544e8d7c4
import Theorems.hex_ee.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_chartRing_6e2e5345f2b8
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_b0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_86581a543f69
import Theorems.hex_8c.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_mIdealOver_iff_242511b4a22d
import Theorems.hex_ea.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_algebraMap_1f732520c4b3
import Theorems.hex_d0.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_resMap_of_mem_beb554c01caf
import Theorems.hex_7a.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_Ample_proof_129e6c6908c2
import Theorems.hex_99.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_primeOf_of_isHomogeneous_ce26327b239d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts ResField)
noncomputable section
open SpecialCurvesLift
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SpecialCurvesLift
theorem _root_.solution : SpecialCurvesLift.Statement := by
  intro O _ _ _ K _ _ ι _ Ω _ _ _ _ y k₀ N e x hx hy P hP hxP
  classical
  let σ : Fin (N + 1) → (Σ _ : Unit, Fin (N + 1)) := fun i => ⟨(), i⟩
  let φ : Kleiman.Poly O N →+* NumbersDVR.MRing (fun _ : Unit => Fin (N + 1)) (IsLocalRing.ResidueField O) :=
    (rename σ).toRingHom.comp (MvPolynomial.map (IsLocalRing.residue O))
  have hφ : ∀ g, φ g = rename σ (MvPolynomial.map (IsLocalRing.residue O) g) := fun _ => rfl
  let pp : Ideal (Kleiman.Poly O N) := P.comap φ
  have : P.IsPrime := hP.isPrime
  have hpp : pp.IsPrime := Ideal.comap_isPrime _ _
  have hhom : ∀ p ∈ pp, ∀ d : ℕ, homogeneousComponent d p ∈ pp := by
    intro p hp d
    rw [Ideal.mem_comap, hφ, ← homogeneousComponent_map', rename_homogeneousComponent,
      ← weightedHomogeneousComponent_oneBlock]
    exact hP.multiHomog _ hp _
  have hle : Kleiman.primeOf (S := O) x ≤ pp := by
    intro f hf
    rw [Ideal.mem_comap, hφ, ← map_rename]
    apply hxP
    apply Ideal.mem_map_of_mem
    have hc : (mConeMapOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)).comp (rename σ) =
        ((Polynomial.toMvPolynomial ()).restrictScalars O).comp (Kleiman.cone (S := O) x) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [mConeMapOver, IndefiniteRowSideFullHecke.Kleiman2.oneBlock, Kleiman.cone, ReciprocityTheory.ChartRestriction.G.Geo.coneMap, σ]
    have h1 := AlgHom.congr_fun hc f
    rw [Kleiman.primeOf_eq, RingHom.mem_ker] at hf
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, map_zero] at h1
    exact h1
  obtain ⟨j, hXj⟩ := hP.relevant ()
  have hXj' : (X j : Kleiman.Poly O N) ∉ pp := by
    rw [Ideal.mem_comap, hφ, map_X, rename_X]
    exact hXj
  have hj : x j ≠ 0 := by
    intro h0
    apply hXj'
    apply hle
    rw [Kleiman.mem_primeOf_of_isHomogeneous x (isHomogeneous_X O j), aeval_X, h0]
  obtain ⟨hcp, hpt⟩ := Kleiman.PrimeFiltration.Point.proof O Ω N x pp hpp hhom hle j hj hXj'
  have := hcp

  have hA : chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => j) = Kleiman.chartRing O x (Kleiman.singleChart hj) :=
    chartRingOver_oneBlock_eq_chartRing x (fun _ => j) hj
  let A₂ := chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => j)
  let τ : A₂ ≃ₐ[O] Kleiman.chartRing O x (Kleiman.singleChart hj) := Subalgebra.equivOfEq _ _ hA
  let p₂ : Ideal A₂ := (Kleiman.chartPrime pp hj).comap τ
  have hp₂ : p₂.IsPrime := Ideal.comap_isPrime _ _
  let K' := ResField O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => j) p₂
  let ψ : Kleiman.chartRing O x (Kleiman.singleChart hj) →ₐ[O] K' :=
    { toRingHom := (algebraMap (A₂ ⧸ p₂) K').comp ((Ideal.Quotient.mk p₂).comp τ.symm.toRingEquiv.toRingHom)
      commutes' := fun a => by
        change algebraMap (A₂ ⧸ p₂) (FractionRing (A₂ ⧸ p₂)) (Ideal.Quotient.mk p₂ (τ.symm (algebraMap O _ a))) =
          algebraMap O (FractionRing (A₂ ⧸ p₂)) a
        rw [AlgEquiv.commutes]
        exact (IsScalarTower.algebraMap_apply O (A₂ ⧸ p₂) (FractionRing (A₂ ⧸ p₂)) a).symm }
  have hker : RingHom.ker ψ = Kleiman.chartPrime pp hj := by
    ext a
    rw [RingHom.mem_ker]
    change algebraMap (A₂ ⧸ p₂) (FractionRing (A₂ ⧸ p₂)) (Ideal.Quotient.mk p₂ (τ.symm a)) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
      AlgEquiv.apply_symm_apply]
  have hv := hpt K' ψ hker

  let z := locIn A₂ p₂
  have hA' : A₂ = chartRingOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => e.symm j) := by
    have h := chartRingOver_oneBlock_comp (S := O) (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀) e.symm j
    rw [← hx] at h
    exact h
  obtain ⟨p₃, hp₃, hz₃⟩ := exists_locIn_eq_of_eq hA' p₂
  have hxj : x j = y ⟨k₀, e.symm j⟩ := by rw [hx]; rfl
  have hzx : z ∈ modelPts O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) :=
    ⟨fun _ => e.symm j, fun _ => by change y ⟨k₀, e.symm j⟩ ≠ 0; rw [← hxj]; exact hj, p₃, hp₃, hz₃⟩
  have hSM : modelPts O y = modelPts O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) := hy.2
  rw [← hSM] at hzx
  obtain ⟨c', hc', p', hp', hz'⟩ := hzx
  have hmem : ∀ q : Σ k, ι k, y q / y ⟨q.1, c' q.1⟩ ∈ z := by
    intro q
    rw [hz']
    exact RestrictionPoints.mem_locIn_of_mem _ p' (RestrictionPoints.ratio_mem (S := O) y c' q)
  have hmemA : ∀ a ∈ A₂, a ∈ z := fun a ha => RestrictionPoints.mem_locIn_of_mem A₂ p₂ ha
  have hmemx : ∀ i, x i / x j ∈ z := fun i =>
    hmemA _ (RestrictionPoints.ratio_mem (S := O) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => j) ⟨(), i⟩)

  let R := resMap (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => j) p₂
  let yb : (Σ k, ι k) → K' := fun q => R ⟨_, hmem q⟩
  have hvR : ∀ i, ψ (Kleiman.ratio hj i) = R ⟨x i / x j, hmemx i⟩ :=
    fun i => (resMap_of_mem (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => j) p₂ (τ.symm (Kleiman.ratio hj i)) (hmemx i)).symm
  have hyb1 : ∀ k, yb ⟨k, c' k⟩ = 1 := by
    intro k
    have : (⟨_, hmem ⟨k, c' k⟩⟩ : z) = 1 := Subtype.ext (div_self (hc' k))
    change R _ = 1
    rw [this, map_one]
  let t : K' := yb ⟨k₀, e.symm j⟩
  have ht : t ≠ 0 := by
    have hb : y ⟨k₀, c' k₀⟩ / x j ∈ z := by
      have h := hmemx (e (c' k₀))
      have h2 : x (e (c' k₀)) = y ⟨k₀, c' k₀⟩ := by rw [hx]; simp [IndefiniteRowSideFullHecke.Kleiman2.blockVec]
      rwa [h2] at h
    have h1 : t * R ⟨_, hb⟩ = 1 := by
      change R _ * R _ = 1
      rw [← map_mul, ← map_one R]
      congr 1
      apply Subtype.ext
      change y ⟨k₀, e.symm j⟩ / y ⟨k₀, c' k₀⟩ * (y ⟨k₀, c' k₀⟩ / x j) = 1
      rw [hxj]
      have := hc' k₀
      have hj' : y ⟨k₀, e.symm j⟩ ≠ 0 := hxj ▸ hj
      field_simp
    exact left_ne_zero_of_mul_eq_one h1
  have hyv : ∀ i, yb ⟨k₀, e.symm i⟩ = ψ (Kleiman.ratio hj i) * t := by
    intro i
    rw [hvR]
    change R _ = R _ * R _
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    change y ⟨k₀, e.symm i⟩ / y ⟨k₀, c' k₀⟩ = x i / x j * (y ⟨k₀, e.symm j⟩ / y ⟨k₀, c' k₀⟩)
    have hxi : x i = y ⟨k₀, e.symm i⟩ := by rw [hx]; rfl
    rw [hxi, ← hxj]
    have := hc' k₀
    field_simp

  have hmO : ∀ a ∈ IsLocalRing.maximalIdeal O, algebraMap O K' a = 0 := by
    intro a ha
    have hC : (C a : Kleiman.Poly O N) ∈ pp := by
      rw [Ideal.mem_comap, hφ, map_C, rename_C]
      have h0 : IsLocalRing.residue O a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [h0, C_0]
      exact P.zero_mem
    rw [← hv, Kleiman.mem_primeOf_of_isHomogeneous _ (isHomogeneous_C _ a), aeval_C] at hC
    exact hC
  let lam : IsLocalRing.ResidueField O →+* K' :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal O) (algebraMap O K') hmO
  let _ : Algebra (IsLocalRing.ResidueField O) K' := lam.toAlgebra
  have hlam : ∀ a : O, algebraMap (IsLocalRing.ResidueField O) K' (IsLocalRing.residue O a) = algebraMap O K' a :=
    fun a => Ideal.Quotient.lift_mk _ _ _
  refine ⟨mIdealOver (IsLocalRing.ResidueField O) yb,
    isMultiProjPrime_mIdealOver yb (fun k => ⟨c' k, by rw [hyb1 k]; exact one_ne_zero⟩), ?_, ?_⟩
  ·
    let f0 : O →+* z := (algebraMap O Ω).codRestrict z (fun a => hmemA _ (A₂.algebraMap_mem a))
    have hR : (algebraMap (IsLocalRing.ResidueField O) K').comp (IsLocalRing.residue O) = R.comp f0 := by
      ext a
      rw [RingHom.comp_apply, hlam, RingHom.comp_apply]
      exact (resMap_algebraMap (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => j) p₂ a _).symm
    rw [NumbersDVR.specialIdeal, Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, mem_mIdealOver_iff]
    rw [mem_mIdealOver_iff] at hf
    intro b
    have hg := weightedHomogeneousComponent_isWeightedHomogeneous (w := NumbersDVR.blockWeight ι) b f
    have h0 : eval₂ f0 (fun q => (⟨_, hmem q⟩ : z)) (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b f) = 0 := by
      apply Subtype.ext
      change z.subtype _ = 0
      rw [eval₂_comp_left]
      have h1 : z.subtype.comp f0 = algebraMap O Ω := by ext a; rfl
      have h2 : (z.subtype ∘ fun q => (⟨_, hmem q⟩ : z)) = fun q => y q * (fun k => (y ⟨k, c' k⟩)⁻¹) q.1 := by
        funext q
        exact div_eq_mul_inv _ _
      rw [h1, h2, ← aeval_def]
      exact (aeval_mul_block y (fun k => (y ⟨k, c' k⟩)⁻¹) b _ hg).trans (by rw [hf b, zero_mul])
    rw [weightedHomogeneousComponent_map', aeval_def, eval₂_map, hR]
    change eval₂ (R.comp f0) (R ∘ fun q => (⟨_, hmem q⟩ : z)) _ = 0
    rw [← eval₂_comp_left, h0, map_zero]
  ·
    ext f
    rw [baseComap, Ideal.mem_comap]
    obtain ⟨g, rfl⟩ : ∃ g : Kleiman.Poly O N, φ g = f := by
      obtain ⟨g, hg⟩ := MvPolynomial.map_surjective (IsLocalRing.residue O) Ideal.Quotient.mk_surjective
        (rename (fun v : Σ _ : Unit, Fin (N + 1) => v.2) f)
      refine ⟨g, ?_⟩
      rw [hφ, hg, rename_rename]
      have hid : (σ ∘ fun v : Σ _ : Unit, Fin (N + 1) => v.2) = id := by
        funext ⟨⟨⟩, i⟩
        rfl
      rw [hid, rename_id]
      rfl
    let v'' : Fin (N + 1) → K' := fun i => yb ⟨k₀, e.symm i⟩
    have hkey : ((mConeMapOver (IsLocalRing.ResidueField O) yb).toRingHom.comp
        ((rename fun p : (Σ _ : Unit, Fin (N + 1)) => (⟨k₀, e.symm p.2⟩ : Σ k, ι k)).toRingHom.comp φ)) =
        (Polynomial.toMvPolynomial k₀).toRingHom.comp (Kleiman.cone (S := O) v'').toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [hφ, mConeMapOver, Kleiman.cone, ReciprocityTheory.ChartRestriction.G.Geo.coneMap, hlam, v'']
      · intro i
        simp [hφ, mConeMapOver, Kleiman.cone, ReciprocityTheory.ChartRestriction.G.Geo.coneMap, v'', σ]
    have hk := RingHom.congr_fun hkey g
    change mConeMapOver (IsLocalRing.ResidueField O) yb _ = 0 ↔ g ∈ pp
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk
    rw [hk, map_eq_zero_iff _ (Polynomial.toMvPolynomial_injective k₀), ← hv, Kleiman.primeOf_eq,
      RingHom.mem_ker]
    have hv'' : v'' = fun i => ψ (Kleiman.ratio hj i) * t := funext hyv
    rw [hv'']
    exact cone_mul_eq_zero_iff _ ht g
end SpecialCurvesLift
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

-- Prove2me | solution 1 for PI.AprimeInfAsm.aprimeInf_of_std
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:06.195371+00:00
-- url     : https://prove2.me/submissions/29d052fa-7db0-40f1-918f-e11bf70cb237

import Mathlib
import Definitions.hex_cf.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AprimeInfOfLeaves
import Definitions.hex_0b.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GinfTestHolds
import Definitions.hex_f6.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExInfHolds
import Definitions.hex_6f.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WeilInfOf
import Definitions.hex_30.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushTop
import Definitions.hex_e1.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstFin
import Definitions.hex_09.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstSm
import Definitions.hex_7e.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarLocalOfFibres
import Definitions.hex_90.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbAll
import Definitions.hex_10.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibNear
import Definitions.hex_dd.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacOneCOfCharts
import Definitions.hex_d9.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_UniInf
import Definitions.hex_25.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittNearP
import Definitions.hex_27.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExistsOrthonormalPerp
import Definitions.hex_3c.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamDer
import Definitions.hex_8c.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MuBridgeB
import Definitions.hex_23.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DKForm
import Definitions.hex_c3.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_RowsZP
import Definitions.hex_30.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetTHolds
import Definitions.hex_67.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ContinuousThetaInf
import Definitions.hex_79.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockGrp
import Definitions.hex_3d.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpTop
import Definitions.hex_99.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensEx
import Definitions.hex_c3.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceJacAllHolds
import Definitions.hex_e3.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_Assembly
import Theorems.hex_db.hex_49.Thm_PI_AprimeInfW_BJ_apply
import Theorems.hex_22.hex_21.Thm_PI_AprimeInfW_BJ_herm
import Theorems.hex_0c.hex_f4.Thm_PI_AprimeInfW_BJ_nondeg
import Theorems.hex_34.hex_52.Thm_PI_AprimeInfW_BJ_orth_sum
import Theorems.hex_e1.hex_c7.Thm_PI_AprimeInfW_BJ_self_real
import Theorems.hex_4c.hex_e7.Thm_PI_AprimeInfW_BJ_single
import Theorems.hex_a4.hex_87.Thm_PI_AprimeInfW_BJ_sum
import Theorems.hex_88.hex_81.Thm_PI_AprimeInfW_BR_smul
import Theorems.hex_75.hex_f3.Thm_PI_AprimeInfW_aprimeInf_of_leaves
import Theorems.hex_41.hex_c1.Thm_PI_AprimeInfW_card_true_ge
import Theorems.hex_ee.hex_ad.Thm_PI_AprimeInfW_constTest_of_polar_compact
import Theorems.hex_d7.hex_bb.Thm_PI_AprimeInfW_continuous_gramRP
import Theorems.hex_95.hex_1a.Thm_PI_AprimeInfW_dJ_ne
import Theorems.hex_d3.hex_46.Thm_PI_AprimeInfW_detNZ_holds
import Theorems.hex_f0.hex_70.Thm_PI_AprimeInfW_exInf_holds
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of
import Theorems.hex_20.hex_21.Thm_PI_AprimeInfW_fibEqI
import Theorems.hex_8e.hex_f7.Thm_PI_AprimeInfW_fibTrans
import Theorems.hex_c7.hex_ae.Thm_PI_AprimeInfW_goodChartEx_of_witt
import Theorems.hex_a8.hex_22.Thm_PI_AprimeInfW_gramMeas_holds
import Theorems.hex_93.hex_f1.Thm_PI_AprimeInfW_gramR_Y0_eq_TI
import Theorems.hex_06.hex_9e.Thm_PI_AprimeInfW_hinfFin_of
import Theorems.hex_82.hex_88.Thm_PI_AprimeInfW_htotInf_of
import Theorems.hex_bf.hex_fd.Thm_PI_AprimeInfW_indI_of_gram
import Theorems.hex_6a.hex_2d.Thm_PI_AprimeInfW_invFib_of
import Theorems.hex_9c.hex_4a.Thm_PI_AprimeInfW_invPush_holds
import Theorems.hex_8a.hex_30.Thm_PI_AprimeInfW_jacOneC_of_charts
import Theorems.hex_6d.hex_63.Thm_PI_AprimeInfW_kPos_holds
import Theorems.hex_4b.hex_ec.Thm_PI_AprimeInfW_lfFib_at
import Theorems.hex_04.hex_50.Thm_PI_AprimeInfW_lfFib_holds
import Theorems.hex_91.hex_96.Thm_PI_AprimeInfW_lfPush_of
import Theorems.hex_2c.hex_f4.Thm_PI_AprimeInfW_linIndW_holds
import Theorems.hex_b0.hex_90.Thm_PI_AprimeInfW_measurableSet_FbI
import Theorems.hex_56.hex_84.Thm_PI_AprimeInfW_measurable_orbM
import Theorems.hex_4e.hex_9d.Thm_PI_AprimeInfW_measurable_smul_tupI
import Theorems.hex_1a.hex_f4.Thm_PI_AprimeInfW_nearFacts_of
import Theorems.hex_8c.hex_78.Thm_PI_AprimeInfW_orbRep_of_witt
import Theorems.hex_e4.hex_4c.Thm_PI_AprimeInfW_orbUniq_of_compact
import Theorems.hex_a3.hex_db.Thm_PI_AprimeInfW_perpPosV
import Theorems.hex_5a.hex_ce.Thm_PI_AprimeInfW_polar_local_of_fibres
import Theorems.hex_27.hex_5f.Thm_PI_AprimeInfW_pushCont_of_compact
import Theorems.hex_01.hex_17.Thm_PI_AprimeInfW_pushInf_of
import Theorems.hex_10.hex_60.Thm_PI_AprimeInfW_pushLFin_of_compact
import Theorems.hex_af.hex_bd.Thm_PI_AprimeInfW_rmulFacts_holds
import Theorems.hex_f7.hex_28.Thm_PI_AprimeInfW_rmulT_one
import Theorems.hex_16.hex_e0.Thm_PI_AprimeInfW_sdTestI_holds
import Theorems.hex_f9.hex_21.Thm_PI_AprimeInfW_smul_neg_tup
import Theorems.hex_7a.hex_a2.Thm_PI_AprimeInfW_unimodInf_holds
import Theorems.hex_de.hex_b3.Thm_PI_AprimeInfW_unitsOpenTens
import Theorems.hex_db.hex_ea.Thm_PI_AprimeInfW_weilInf_of
import Theorems.hex_5b.hex_cd.Thm_PI_AprimeInfW_wittInf_holds
import Theorems.hex_b3.hex_e1.Thm_PI_AprimeInfW_wittNear_holds
import Theorems.hex_50.hex_0d.Thm_PI_UnitaryGroupMassFormula_HermConj_exists_orthogonal_family
import Theorems.hex_f9.hex_43.Thm_witt_extension_theorem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
private theorem selfDual_map_of_isAddHaarMeasure {V : Type} [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V]
    (μ : Measure V) (χ : V → V → ℂ) (em : V ≃ᵐ V) (hH : (μ.map em).IsAddHaarMeasure)
    (hχ : ∀ a b, χ (em a) (em b) = χ a b) (hneg : ∀ a, em (-a) = -(em a))
    (hcont : ∀ Φ : V → ℂ, Continuous Φ → HasCompactSupport Φ →
      Continuous (Φ ∘ em) ∧ HasCompactSupport (Φ ∘ em))
    (hμ : SelfDual μ χ) : SelfDual (μ.map em) χ := by
  refine ⟨hH, fun Φ hΦc hΦs hint z => ?_⟩
  obtain ⟨hc', hs'⟩ := hcont Φ hΦc hΦs
  have hinner : ∀ y, ∫ x, Φ x * χ x (em y) ∂(μ.map em) = ∫ x, (Φ ∘ em) x * χ x y ∂μ := by
    intro y
    rw [integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply, hχ]
  have hint' : Integrable (fun y => ∫ x, (Φ ∘ em) x * χ x y ∂μ) μ := by
    have h1 := (integrable_map_equiv em _).mp hint
    refine h1.congr (ae_of_all _ fun y => ?_)
    simp only [Function.comp_apply]
    exact hinner y
  have hz : ∀ y, χ (em y) z = χ y (em.symm z) := by
    intro y
    conv_lhs => rw [← em.apply_symm_apply z]
    exact hχ y (em.symm z)
  calc ∫ y, (∫ x, Φ x * χ x y ∂(μ.map em)) * χ y z ∂(μ.map em)
      = ∫ y, (∫ x, Φ x * χ x (em y) ∂(μ.map em)) * χ (em y) z ∂μ := integral_map_equiv em _
    _ = ∫ y, (∫ x, (Φ ∘ em) x * χ x y ∂μ) * χ y (em.symm z) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        show (∫ x, Φ x * χ x (em y) ∂(μ.map em)) * χ (em y) z =
          (∫ x, (Φ ∘ em) x * χ x y ∂μ) * χ y (em.symm z)
        rw [hinner y, hz y]
    _ = (Φ ∘ em) (-(em.symm z)) := hμ.2 (Φ ∘ em) hc' hs' hint' (em.symm z)
    _ = Φ (-z) := by simp only [Function.comp_apply, hneg, MeasurableEquiv.apply_symm_apply]
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
theorem selfDual_map {D : D7} (X : HidaSetting D) (ψ : AddChar (AF X.B.I.F) ℂ) (μ : Measure (TupI X))
    (hμ : SelfDual μ (fun X' Y' : TupI X => psiInf X.B.I.F ψ (BR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J X' Y'))) (g : HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) :
    SelfDual (μ.map (fun y => g • y)) (fun X' Y' : TupI X => psiInf X.B.I.F ψ (BR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J X' Y')) := by
  have hc : ∀ h : HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J, Continuous (fun y : TupI X => h • y) := by
    intro h
    first
    | fun_prop
    | (simp only [HSMul.hSMul, SMul.smul]; unfold actTup; fun_prop)
    | (simp only [HSMul.hSMul, SMul.smul]; unfold actTup;
        exact continuous_pi fun a => Continuous.matrix_mulVec continuous_const (continuous_apply a))
  let e : TupI X ≃ₜ TupI X :=
    { toEquiv := (smulAE X g).toEquiv
      continuous_toFun := hc g
      continuous_invFun := hc g⁻¹ }
  have hH : (μ.map e.toMeasurableEquiv).IsAddHaarMeasure := by
    haveI := hμ.1
    first
    | exact (smulAE X g).isAddHaarMeasure_map μ (hc g) (hc g⁻¹)
    | exact (smulAE X g).isAddHaarMeasure_map (hc g) (hc g⁻¹)
  exact selfDual_map_of_isAddHaarMeasure μ
    (fun X' Y' : TupI X => psiInf X.B.I.F ψ (BR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J X' Y'))
    e.toMeasurableEquiv hH
    (fun a b => by
      show psiInf X.B.I.F ψ (BR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (g • a) (g • b)) =
        psiInf X.B.I.F ψ (BR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J a b)
      rw [BR_smul])
    (fun a => smul_neg_tup X g a)
    (fun Φ hΦc hΦs => ⟨hΦc.comp e.continuous, hΦs.comp_homeomorph e⟩) hμ
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
private theorem eq_one_of_selfDual_smul {V : Type} [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V]
    (μ : Measure V) (c : ENNReal) (hctop : c ≠ ⊤) (χ : V → V → ℂ) (hμ : SelfDual μ χ)
    (hν : SelfDual (c • μ) χ) (Φ : V → ℂ) (hc : Continuous Φ) (hs : HasCompactSupport Φ)
    (hi : Integrable (fun y => ∫ x, Φ x * χ x y ∂μ) μ) (z : V) (hz : Φ (-z) ≠ 0) : c = 1 := by
  have hin : ∀ y, ∫ x, Φ x * χ x y ∂(c • μ) = (c.toReal : ℂ) * ∫ x, Φ x * χ x y ∂μ := by
    intro y
    rw [integral_smul_measure, Complex.real_smul]
  have hi' : Integrable (fun y => ∫ x, Φ x * χ x y ∂(c • μ)) (c • μ) := by
    simp only [hin]
    exact (hi.const_mul _).smul_measure hctop
  have key := hν.2 Φ hc hs hi' z
  simp only [hin] at key
  rw [integral_smul_measure, Complex.real_smul] at key
  simp only [mul_assoc] at key
  rw [integral_const_mul, hμ.2 Φ hc hs hi z] at key
  have h2 : ((c.toReal : ℂ) * c.toReal - 1) * Φ (-z) = 0 := by linear_combination key
  have h3 : (c.toReal : ℂ) * c.toReal = 1 := by
    have h3' := (mul_eq_zero.mp h2).resolve_right hz
    linear_combination h3'
  have h4 : c.toReal * c.toReal = 1 := by exact_mod_cast h3
  have h5 : c.toReal = 1 := by
    rcases mul_self_eq_one_iff.mp h4 with h | h
    · exact h
    · linarith [ENNReal.toReal_nonneg (a := c)]
  first
  | exact (ENNReal.toReal_eq_one_iff c).mp h5
  | rw [← ENNReal.ofReal_toReal hctop, h5, ENNReal.ofReal_one]
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
theorem sdInvG_of (hT : SdTestI) : SdInvG := by
  unfold SdInvG
  intro D X u' ψ hT' μinf νinf fibInf hP g
  have hμ : SelfDual μinf
      (fun X' Y' : TupI X => psiInf X.B.I.F ψ (BR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J X' Y')) :=
    hP.2.2.2.2.1
  obtain ⟨Φ, hΦc, hΦs, hΦi, z, hz⟩ := hT X u' ψ hT' μinf νinf fibInf hP
  have hν := selfDual_map X ψ μinf hμ g
  haveI := hμ.1
  haveI := hν.1
  obtain ⟨c, hctop, hc⟩ : ∃ c : ENNReal, c ≠ ⊤ ∧ μinf.map (fun y => g • y) = c • μinf := by
    refine ⟨(Measure.addHaarScalarFactor (μinf.map fun y => g • y) μinf : ENNReal), ENNReal.coe_ne_top,
      (Measure.isAddLeftInvariant_eq_smul (μinf.map fun y => g • y) μinf).trans ?_⟩
    ext s _
    simp [Measure.smul_apply]
  rw [hc] at hν
  rw [hc]
  have hc1 : c = 1 :=
    eq_one_of_selfDual_smul μinf c hctop _ hμ hν Φ hΦc hΦs hΦi z hz
  rw [hc1, one_smul]
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem fibAllT_holds : FibAllT := by
  intro D X u' ψ hT μinf νinf fibInf hP T
  refine ⟨fun g => ?_, lfFib_at X u' ψ hT μinf νinf fibInf hP T⟩
  have hfib := hP.2.2.2.2.2.2
  have h := fibEqI X ψ μinf νinf _ _ hP.2.2.2.2.1 hP.2.2.2.2.2.1
    (fibTrans X μinf νinf fibInf hfib g (sdInvG_of sdTestI_holds X u' ψ hT μinf νinf fibInf hP g)) hfib
  exact congrFun h T
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem fib_near (hR : RmulFacts) (hF : FibAllT) (hC : MassDataMassesW.HinfCompact) {D : D7} (X : HidaSetting D)
    (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ) hT μinf νinf fibInf
    (hP : PushHyp X u' ψ hT μinf νinf fibInf) (T : HmI X) (a : MfI X) (hunit : IsUnit a)
    (hgT : gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (rmulT X a (Y0 X u')) = (T : Matrix _ _ _))
    (hind : ∀ Y : TupI X, gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J Y = (T : Matrix _ _ _) → Y ∈ IndI X) :
    ∃ c : ENNReal, fibInf T = c • X.measG.μGinf.map (fun g => g • rmulT X a (Y0 X u')) := by
  obtain ⟨hmr, hcomp, hsmul, hgram, hcTmul, hcT1, hKm, hrc⟩ := hR X
  have hd := detNZ_holds X u' ψ hT μinf νinf fibInf hP
  have hfib := hP.2.2.2.2.2.2
  obtain ⟨hinvT, hlfT⟩ := hF X u' ψ hT μinf νinf fibInf hP T
  set b : MfI X := ↑hunit.unit⁻¹ with hb
  have hab : a * b = 1 := hunit.mul_val_inv
  have hba : b * a = 1 := hunit.val_inv_mul
  have hab' : ∀ Y, rmulT X a (rmulT X b Y) = Y := fun Y => by rw [hcomp, hba, rmulT_one]
  have hba' : ∀ Y, rmulT X b (rmulT X a Y) = Y := fun Y => by rw [hcomp, hab, rmulT_one]
  set ν := (fibInf T).map (rmulT X b) with hν
  have i1 : InvI X ν := by
    intro g
    rw [hν, Measure.map_map (measurable_smul_tupI X g) (hmr b)]
    have : ((fun y => g • y) ∘ rmulT X b) = rmulT X b ∘ (fun y => g • y) := funext fun y => hsmul g b y
    rw [this, ← Measure.map_map (hmr b) (measurable_smul_tupI X g), hinvT g]
  have hS : fibInf T (gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' {T.1} ∩ IndI X)ᶜ = 0 :=
    hfib.1 T
  have s1 : ν (FbI X u' hT)ᶜ = 0 := by
    rw [hν, Measure.map_apply (hmr b) (measurableSet_FbI X u' hT).compl]
    refine measure_mono_null ?_ hS
    intro y hy hy2
    apply hy
    have hg : gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (rmulT X b y) = ((TI X u' hT : HermR _ _ _) : Matrix _ _ _) := by
      rw [hgram, hy2.1, ← hgT, hgram, gramR_Y0_eq_TI X u' hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcTmul,
        Matrix.mul_assoc, hab, hcT1, Matrix.one_mul, Matrix.mul_one]
    exact ⟨hg, indI_of_gram X u' hT hd _ hg⟩
  have l1 : LFI X ν := by
    intro K hK hKI
    rw [hν, Measure.map_apply (hmr b) (hKm K hK)]
    have hpre : rmulT X b ⁻¹' K = rmulT X a '' K := by
      ext y
      constructor
      · intro hy; exact ⟨rmulT X b y, hy, hab' y⟩
      · rintro ⟨k, hk, rfl⟩; show rmulT X b (rmulT X a k) ∈ K; rw [hba']; exact hk
    rw [hpre]
    have hcl : IsClosed (gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' {T.1}) := by
      haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
      exact isClosed_singleton.preimage (continuous_gramRP (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J)
    have hK2 : IsCompact (rmulT X a '' K ∩ gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' {T.1}) :=
      (hK.image (hrc a)).inter_right hcl
    calc fibInf T (rmulT X a '' K)
        ≤ fibInf T (rmulT X a '' K ∩ gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' {T.1}) +
          fibInf T (rmulT X a '' K \ gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' {T.1}) :=
          measure_le_inter_add_sdiff _ _ _
      _ = fibInf T (rmulT X a '' K ∩ gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' {T.1}) := by
          have h0 : fibInf T (rmulT X a '' K \ gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J ⁻¹' {T.1}) = 0 := by
            refine measure_mono_null ?_ hS
            intro y hy hy2
            exact hy.2 hy2.1
          rw [h0, add_zero]
      _ < ⊤ := hlfT _ hK2 (fun y hy => hind y hy.2)
  obtain ⟨c, -, hc⟩ := orbRep_of_witt wittInf_holds hC X u' ψ hT μinf νinf fibInf hP ν i1 s1 l1
  refine ⟨c, ?_⟩
  have e1 : fibInf T = ν.map (rmulT X a) := by
    rw [hν, Measure.map_map (hmr a) (hmr b)]
    have : rmulT X a ∘ rmulT X b = id := funext hab'
    rw [this, Measure.map_id]
  have e2 : (fun g => g • rmulT X a (Y0 X u')) = rmulT X a ∘ orbM X u' :=
    funext fun g => hsmul g a (Y0 X u')
  rw [e1, hc, Measure.map_smul, e2, Measure.map_map (hmr a) (measurable_orbM X u')]
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
theorem fibOrbAt_of (hU : UnitsOpenTens) (hF : FibAllT) (hC : MassDataMassesW.HinfCompact) : FibOrbAt := by
  intro D X u' ψ hT μinf νinf fibInf hP Ω a hCh
  obtain ⟨Ω₁, hΩ₁, hn, hu⟩ := nearFacts_of hU X u' ψ hT μinf νinf fibInf hP Ω a hCh
  exact ⟨Ω₁, hΩ₁, hn, fun T hT1 => fib_near rmulFacts_holds hF hC X u' ψ hT μinf νinf fibInf hP T (a T)
    (hu T hT1).1 (hCh.2.2.2 T (hΩ₁ hT1)) (hu T hT1).2⟩
end PI.AprimeInfW
end
end
section
namespace PI.AprimeInfW
theorem fibOrbAt_of_compact (hC : MassDataMassesW.HinfCompact) : FibOrbAt :=
  fibOrbAt_of unitsOpenTens fibAllT_holds hC
end PI.AprimeInfW
end
section
noncomputable section
namespace PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
theorem invFib_holds : InvFib := invFib_of (sdInvG_of sdTestI_holds)
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
theorem pushInf_of_pushLFin_of_orbUniq_of_constTest (hL : PushLFin) (hU : OrbUniq) (hC : ConstTest) : PushInf :=
  pushInf_of invPush_holds invFib_holds (lfPush_of detNZ_holds hL) lfFib_holds hU hC
end PI.AprimeInfW
end
end
section
namespace PI.AprimeInfAsm
open PI.AprimeInfW
theorem aprimeInf_of_good (hC : MassDataMassesW.HinfCompact) (hG : GoodChartEx) :
    Formalism.L2.SG.Pf.NcReal.AprimeInf :=
  have hJ : JacOneC := jacOneC_of_charts kPos_holds unimodInf_holds wittNear_holds hG
  aprimeInf_of_leaves exInf_holds
    (pushInf_of_pushLFin_of_orbUniq_of_constTest (pushLFin_of_compact hC) (orbUniq_of_compact hC)
      (constTest_of_polar_compact
        (polar_local_of_fibres kPos_holds gramMeas_holds (fibOrbAt_of_compact hC) (pushCont_of_compact hC) hJ) hC))
    (weilInf_of (htotInf_of (hinfFin_of hC))) hC
end PI.AprimeInfAsm
end
section
noncomputable section
namespace PI.AprimeInfW
open Matrix Finset
section Lin
variable {n : ℕ} (ε : Fin n → Bool)
theorem exists_orthonormal_perp {m k : ℕ} (hn : n = m + k) (w : Fin m → Fin n → ℂ)
    (hpos : ∀ z : Fin n → ℂ, z ≠ 0 → (∀ b, BJ ε (w b) z = 0) → 0 < (BJ ε z z).re) :
    ∃ u : Fin k → Fin n → ℂ, (∀ j b, BJ ε (w b) (u j) = 0) ∧ ∀ i j, BJ ε (u i) (u j) = if i = j then 1 else 0 := by
  classical
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun b => BJ ε (w b)
  have hW : k ≤ Module.finrank ℂ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℂ (LinearMap.range L) ≤ m := by
      simpa using Submodule.finrank_le (LinearMap.range L)
    simp only [Module.finrank_fin_fun] at h1
    omega
  have hker : ∀ (x : LinearMap.ker L) b, BJ ε (w b) (x : Fin n → ℂ) = 0 := by
    intro x b
    have hx := x.2
    rw [LinearMap.mem_ker] at hx
    exact congrFun hx b
  obtain ⟨v, hvli, hvo⟩ := PI.UnitaryGroupMassFormula.HermConj.exists_orthogonal_family (starRingEnd ℂ)
    (Module.finrank ℂ (LinearMap.ker L)) (LinearMap.ker L) rfl
    (fun x y => BJ ε (x : Fin n → ℂ) (y : Fin n → ℂ))
    ⟨fun x y z => by simp, fun x a y => by simp, fun x y => by rw [starRingEnd_apply, BJ_herm]⟩
  refine ⟨fun j => ((Real.sqrt (BJ ε (v (Fin.castLE hW j)) (v (Fin.castLE hW j))).re)⁻¹ : ℂ) •
    ((v (Fin.castLE hW j) : LinearMap.ker L) : Fin n → ℂ), ?_, ?_⟩
  · intro j b
    rw [map_smul, hker, smul_zero]
  · intro i j
    dsimp only
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs with hij
    · subst hij
      set z := ((v (Fin.castLE hW i) : LinearMap.ker L) : Fin n → ℂ) with hzdef
      have hz : z ≠ 0 := fun h => hvli.ne_zero _ (Submodule.coe_eq_zero.mp h)
      have hp : 0 < (BJ ε z z).re := hpos z hz (fun b => hker _ b)
      have hb : BJ ε z z = ((BJ ε z z).re : ℂ) := (BJ_self_real ε z).symm
      set r := (BJ ε z z).re with hr
      rw [hb]
      have key : (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r) = 1 := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
      rw [map_inv₀, Complex.conj_ofReal]
      exact_mod_cast key
    · have hne : Fin.castLE hW i ≠ Fin.castLE hW j := fun h => hij (Fin.castLE_injective hW h)
      have h0 := hvo _ _ hne
      rw [h0]
      simp
end Lin
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open Matrix Finset
section Lin
variable {n : ℕ} (ε : Fin n → Bool)
private theorem wittLin_holds_lemma {k : ℕ} (a b : Fin k → Fin n → ℂ)
    (h : ∀ i j, BJ ε (a i) (a j) = BJ ε (b i) (b j)) (c d : Fin k → ℂ) :
    BJ ε (∑ i, c i • a i) (∑ j, d j • a j) = BJ ε (∑ i, c i • b i) (∑ j, d j • b j) := by
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, h]
end Lin
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open Matrix Finset
section Lin
variable {n : ℕ} (ε : Fin n → Bool)
private theorem wittLin_holds_lemma_2 (c : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (cᴴ * Formalism.REAL.Jm ε * c) i j = BJ ε (c *ᵥ Pi.single i 1) (c *ᵥ Pi.single j 1) := by
  rw [BJ_apply]
  unfold Formalism.REAL.Jm
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp [mulVec_diagonal, mulVec_single_one, dotProduct, conjTranspose_apply, mul_assoc]
end Lin
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open Matrix Finset
section Lin
variable {n : ℕ} (ε : Fin n → Bool)
theorem wittLin_holds : WittLin := by
  intro n m k hn ε w hli hpos
  classical
  have hpos' : ∀ z : Fin n → ℂ, z ≠ 0 → (∀ b, BJ ε (w b) z = 0) → 0 < (BJ ε z z).re := by
    intro z hz h
    rw [BJ_apply]
    exact hpos z hz (fun b => by rw [← BJ_apply]; exact h b)
  obtain ⟨u, hperp, huo⟩ := exists_orthonormal_perp ε hn w hpos'
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (card_true_ge ε u huo)
  have hST : ∀ i ∈ S, ε i = true := fun i hi => (Finset.mem_filter.mp (hSsub hi)).2
  let s : Fin k → Fin n := fun j => (S.equivFin.symm (Fin.cast hScard.symm j)).1
  have hs_mem : ∀ j, s j ∈ S := fun j => (S.equivFin.symm (Fin.cast hScard.symm j)).2
  have hs_inj : Function.Injective s := by
    intro a b hab
    have h1 := S.equivFin.symm.injective (Subtype.ext hab)
    exact Fin.cast_injective _ h1
  have hs_surj : ∀ i ∈ S, ∃ j, s j = i := by
    intro i hi
    refine ⟨Fin.cast hScard (S.equivFin ⟨i, hi⟩), ?_⟩
    simp [s]
  have hliu : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h1 := BJ_orth_sum ε u huo c j
    rw [hc, map_zero] at h1
    exact h1.symm
  let bU := Module.Basis.span hliu
  let f : Submodule.span ℂ (Set.range u) →ₗ[ℂ] (Fin n → ℂ) := bU.constr ℂ fun j => Pi.single (s j) 1
  have hfb : ∀ j, f (bU j) = Pi.single (s j) 1 := fun j => bU.constr_basis ℂ _ j
  have hx : ∀ x : Submodule.span ℂ (Set.range u), (x : Fin n → ℂ) = ∑ i, bU.repr x i • u i := by
    intro x
    conv_lhs => rw [← bU.sum_repr x]
    simp [bU, Module.Basis.span_apply]
  have hfx : ∀ x : Submodule.span ℂ (Set.range u), f x = ∑ i, bU.repr x i • Pi.single (s i) 1 := by
    intro x
    conv_lhs => rw [← bU.sum_repr x]
    rw [map_sum]
    simp only [map_smul, hfb]
  have hgram : ∀ i j, BJ ε (u i) (u j) = BJ ε (Pi.single (s i) 1) (Pi.single (s j) 1) := by
    intro i j
    rw [BJ_single, huo]
    by_cases hij : i = j
    · subst hij
      simp [Formalism.REAL.Jm, hST _ (hs_mem i)]
    · simp [Formalism.REAL.Jm, hij, hs_inj.ne hij]
  have hiso : ∀ x y : Submodule.span ℂ (Set.range u), BJ ε (f x) (f y) = BJ ε x y := by
    intro x y
    rw [hfx, hfx, hx, hx]
    exact (wittLin_holds_lemma ε u (fun j => Pi.single (s j) 1) hgram _ _).symm
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx0
    have hr : ∀ j, bU.repr x j = 0 := by
      intro j
      have h1 := congrFun ((hfx x).symm.trans hx0) (s j)
      simpa [Finset.sum_apply, Pi.single_apply, hs_inj.eq_iff] using h1
    have h2 : bU.repr x = 0 := Finsupp.ext hr
    simpa using h2
  obtain ⟨g, hg, hgU⟩ := witt_extension_theorem ℂ (Fin n → ℂ) (BJ ε) (BJ_herm ε) (BJ_nondeg ε) _ f hfinj hiso
  have hgu : ∀ j, g (u j) = Pi.single (s j) 1 := by
    intro j
    have h1 := hgU (bU j)
    rw [hfb, Module.Basis.span_apply] at h1
    exact h1
  let cM : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (g.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
  let dM : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
  have hcd : cM * dM = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext x
    simp
  have hdc : dM * cM = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext x
    simp
  let cU : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨cM, dM, hcd, hdc⟩
  have hmem : cU ∈ Formalism.REAL.UJ ε := by
    show Formalism.REAL.inUJ ε cM
    unfold Formalism.REAL.inUJ
    ext i j
    rw [wittLin_holds_lemma_2 ε cM i j, ← BJ_single ε i j]
    simp only [cM, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
    have h1 := hg (g.symm (Pi.single i 1)) (g.symm (Pi.single j 1))
    simp only [LinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  refine ⟨S, ⟨cU, hmem⟩, ⟨hScard, hST⟩, ?_⟩
  have hgw : ∀ b, Formalism.MainNotions.S.uMat (⟨cU, hmem⟩ : Formalism.REAL.UJ ε)⁻¹ *ᵥ w b = g (w b) := by
    intro b
    show dM *ᵥ w b = g (w b)
    exact LinearMap.toMatrix'_mulVec _ _
  simp only [hgw]
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    set x := g (w b) with hxb
    have hx0 : ∀ i ∈ S, x i = 0 := by
      intro i hi
      obtain ⟨j, rfl⟩ := hs_surj i hi
      have h1 : BJ ε (Pi.single (s j) 1) x = 0 := by
        rw [← hgu j, hxb, hg, ← BJ_herm, hperp j b, star_zero]
      rw [BJ_sum, Finset.sum_eq_single (s j)] at h1
      · simp only [Pi.single_eq_same, star_one, one_mul] at h1
        rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 (dJ_ne ε _)
        · exact h2
      · intro l _ hl
        simp [Pi.single_eq_of_ne hl]
      · intro h
        exact absurd (Finset.mem_univ _) h
    show x ∈ Submodule.span ℂ _
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [hx0 i hi, Pi.single_zero]
      exact Submodule.zero_mem _
    · have h1 : Pi.single i (x i) = x i • (Pi.single i 1 : Fin n → ℂ) := by
        ext l
        by_cases hl : l = i
        · subst hl
          simp
        · simp [Pi.single_eq_of_ne hl]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩)
  · have hl1 : LinearIndependent ℂ (fun b => g (w b)) := hli.map' g.toLinearMap g.ker
    rw [finrank_span_eq_card hl1, Fintype.card_fin]
    have hset : (fun i : Fin n => (Pi.single i 1 : Fin n → ℂ)) '' (↑S)ᶜ =
        ↑(Sᶜ.image fun i : Fin n => (Pi.single i 1 : Fin n → ℂ)) := by
      simp [Finset.coe_image, Finset.coe_compl]
    rw [hset]
    refine (finrank_span_finset_le_card _).trans ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_compl, Fintype.card_fin, hScard]
    omega
end Lin
end PI.AprimeInfW
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfAsm
open PI.AprimeInfW
theorem solution (hC : MassDataMassesW.HinfCompact) (hG : GrpStd) (hT : TupStd) :
    Formalism.L2.SG.Pf.NcReal.AprimeInf := by
  exact aprimeInf_of_good hC (goodChartEx_of_witt linIndW_holds perpPosV wittLin_holds hG hT)

-- Prove2me | solution 1 for GlobalTheory.SiegelWeilMean.measurable_term
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:47.377955+00:00
-- url     : https://prove2.me/submissions/46b0fe6b-87b0-4cdd-b367-6130168523c3

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueInfEmb
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianTermMeasurableAndStabilizerInvariant
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsOfFixedInt
import Definitions.hex_0c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProductStatement
import Definitions.hex_7a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramifiedStatement
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquivStatement
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_90.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualLatticeCompletionMaxOrderStatement
import Definitions.hex_0a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSchwartzBruhatIndicatorLocalLatticeCompletionStatement
import Definitions.hex_8c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLattStatement
import Definitions.hex_67.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndicatorCompletedLatticeEqFinprodLocalStatement
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicLatticeClosureIffSwapMemSpanStatement
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedAdditiveCharacterConductor
import Definitions.hex_dc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelMeanOfWeilSiegel
import Theorems.hex_4c.hex_d8.Thm_GlobalTheory_GaussMean_gauss_pos
import Theorems.hex_9a.hex_6c.Thm_GlobalTheory_StabUnfold_gaussAt_meas_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Count GlobalTheory.GaussMean
open Formalism.MainNotions.S (AutInst uMat)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SiegelWeilMean
theorem solution (I : AutInst) (y : Fin I.n → I.E) :
    Measurable fun x : I.GA => ENNReal.ofReal (term I x y) := by
  classical
  obtain ⟨h1, h2, -⟩ := GlobalTheory.StabUnfold.gaussAt_meas_inv I y
  have e : (fun x : I.GA => ENNReal.ofReal (term I x y)) = fun x => if x.2 ∈ {h : I.Gf | y ∈ lamX I (1, h)} then
      ∏ v, ENNReal.ofReal (gauss ((uMat (x.1 v))⁻¹ *ᵥ GlobalTheory.StabUnfold.infVec I v y)) else 0 := by
    funext x
    unfold term
    by_cases h : y ∈ lamX I x
    · rw [if_pos h, if_pos (show x.2 ∈ {h : I.Gf | y ∈ lamX I (1, h)} from h),
        ENNReal.ofReal_prod_of_nonneg fun v _ => (gauss_pos _).le]
      simp only [GlobalTheory.StabUnfold.infVec, Matrix.mulVec_mulVec]
    · rw [if_neg h, if_neg (show ¬ x.2 ∈ {h : I.Gf | y ∈ lamX I (1, h)} from h), ENNReal.ofReal_zero]
  rw [e]
  exact Measurable.ite (measurable_snd h1.measurableSet)
    (Finset.measurable_prod _ fun v _ => (h2 v).comp ((measurable_pi_apply v).comp measurable_fst)) measurable_const

-- Prove2me | solution 1 for GlobalTheory.ThetaSupport.exists_edge
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:10:25.888354+00:00
-- url     : https://prove2.me/submissions/44f86353-4822-4261-a28f-6f78d2ccc55f

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_6f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompact
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Theorems.hex_f6.hex_c5.Thm_GlobalTheory_AdeleCharConductor_conductor_of_scaling
import Theorems.hex_c4.hex_7a.Thm_GlobalTheory_AdeleCharConductor_exists_scaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory GlobalTheory.ThetaSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke
variable {D : D7}
theorem solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    ∃ x, psiV D.host.F ψ v x ≠ 1 ∧ ∀ y, Valued.v y < Valued.v x → psiV D.host.F ψ v y = 1 := by
  have : IsTotallyReal D.host.F := D.sp.cm.totReal
  obtain ⟨a, ha, hinf⟩ := GlobalTheory.AdeleCharConductor.exists_scaling hψ
  have h := GlobalTheory.AdeleCharConductor.conductor_of_scaling hψ ha hinf v
  generalize FractionalIdeal.count (↥D.host.F) v _ = m at h
  obtain ⟨z, hz⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective D.host.F v (WithZero.exp (m + 1))
  have h1 := (h z).not.2 (by rw [hz, WithZero.exp_le_exp]; omega)
  push Not at h1
  obtain ⟨s, hs, h1⟩ := h1
  refine ⟨z * s, h1, fun y hy => ?_⟩
  have h2 : Valued.v y < WithZero.exp (m + 1) := by
    refine hy.trans_le ?_
    rw [map_mul, hz]
    exact mul_le_of_le_one_right' hs
  have h3 : Valued.v y ≤ WithZero.exp m := by
    rcases eq_or_ne (Valued.v y) 0 with h0 | h0
    · rw [h0]; exact zero_le
    · rw [← WithZero.exp_log h0, WithZero.exp_lt_exp] at h2
      rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
      omega
  simpa only [mul_one] using (h y).2 h3 1 (one_mem _)

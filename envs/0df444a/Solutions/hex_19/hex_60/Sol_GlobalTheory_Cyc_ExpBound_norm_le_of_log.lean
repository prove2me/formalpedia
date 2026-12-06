-- Prove2me | solution 1 for GlobalTheory.Cyc.ExpBound.norm_le_of_log
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:20:18.893105+00:00
-- url     : https://prove2.me/submissions/42d3d573-dc68-4ba0-90c4-bba3476bec57

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundary
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDualExponentialLeOfAinfValued
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_Cyc_IsActC_continuous_orbit
import Theorems.hex_fb.hex_6d.Thm_GlobalTheory_Cyc_TwistKill_act_algebraMap
import Theorems.hex_b4.hex_10.Thm_GlobalTheory_Cyc_TwistKill_act_inC
import Theorems.hex_1c.hex_ef.Thm_GlobalTheory_Cyc_TwistKill_continuous_algMap
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_54.hex_e3.Thm_GlobalTheory_PadicLogUnits_logZl_hom
import Theorems.hex_93.hex_11.Thm_GlobalTheory_T_cocycle_eq_log_cyclotomic_smul_add_coboundary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill GlobalTheory.BdRQuot
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ExpBound
variable {l : ℕ} [Fact l.Prime]
theorem solution {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) {s : ℕ} (hs : Lev l s)
    (α : Om l) (hα : α ∈ Ks K s) (β : PadicComplex l)
    (h : ∀ σ ∈ Gj K s, ‖algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) *
      (α : PadicComplex l) + (act σ β - β)‖ ≤ 1) :
    ‖α‖ ≤ (l : ℝ) ^ (1 + s) := by
  obtain ⟨hn, hc, -⟩ := GlobalTheory.Cyc.cyc_basic l χ hχ
  obtain ⟨H1, H2⟩ := GlobalTheory.T.cocycle_eq_log_cyclotomic_smul_add_coboundary l act χ ha hχ K s hs
  obtain ⟨_, ⟨α', hα', rfl⟩, hn', b, e⟩ := H1 (fun σ =>
    algebraMap ℚ_[l] (PadicComplex l) (logZl l (χ σ : ℚ_[l])) * (α : PadicComplex l) + (act σ β - β))
    ⟨(((continuous_algMap.comp ((GlobalTheory.PadicLogUnits.logZl_hom l).2.1.comp_continuous hc hn)).mul
      continuous_const).add ((GlobalTheory.Cyc.IsActC.continuous_orbit l act ha β).sub
        continuous_const)).continuousOn, h, fun g hg g' _ => by
        have h2 := act_algebraMap ha g (logZl l (χ g' : ℚ_[l]))
        have h3 := act_inC ha hg (y := (α : PadicComplex l)) ⟨α, hα, rfl⟩
        simp only [map_mul χ, Units.val_mul, (GlobalTheory.PadicLogUnits.logZl_hom l).1 _ _ (hn g) (hn g'),
          map_add, map_mul, map_sub, h2, h3, RingAut.mul_apply]
        ring⟩
  have h0 := H2 ((α - α' : Om l) : PadicComplex l) ⟨α - α', sub_mem hα hα', rfl⟩ (b - β)
    (fun σ hσ => by
      have := e σ hσ
      simp only [map_sub, UniformSpace.Completion.coe_sub] at this ⊢
      linear_combination this)
  rw [UniformSpace.Completion.coe_sub, sub_eq_zero] at h0
  rw [← PadicComplex.norm_extends, h0]
  exact hn'

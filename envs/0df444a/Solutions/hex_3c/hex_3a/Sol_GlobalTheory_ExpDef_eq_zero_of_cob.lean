-- Prove2me | solution 1 for GlobalTheory.ExpDef.eq_zero_of_cob
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:43:55.131244+00:00
-- url     : https://prove2.me/submissions/4d60b743-38ba-4525-bf07-e777dda45970

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_2a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinfStatement
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_fe.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodDataStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Theorems.hex_7a.hex_20.Thm_GlobalTheory_ExpDef_act_mem
import Theorems.hex_98.hex_e5.Thm_GlobalTheory_ExpDef_fl_anti
import Theorems.hex_6c.hex_63.Thm_GlobalTheory_ExpDef_fl_pow
import Theorems.hex_31.hex_2d.Thm_GlobalTheory_ExpDef_fl_succ
import Theorems.hex_c3.hex_77.Thm_GlobalTheory_ExpDef_mul_mem_deRhamPeriodFiltration_of_mem_zero
import Theorems.hex_21.hex_a2.Thm_GlobalTheory_ExpDef_om_mem
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_ExpDef_q_mem
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_ExpDef_th_q
import Theorems.hex_d3.hex_9e.Thm_GlobalTheory_ExpDef_th_sub
import Theorems.hex_e3.hex_e0.Thm_GlobalTheory_ExpDef_th_tw
import Theorems.hex_a7.hex_91.Thm_GlobalTheory_ExpDef_tw_act
import Theorems.hex_93.hex_11.Thm_GlobalTheory_T_cocycle_eq_log_cyclotomic_smul_add_coboundary
import Theorems.hex_de.hex_01.Thm_GlobalTheory_T_tate_invariants_cyclotomic_twist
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
open GlobalTheory GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
variable {AI : LocAinf l P} (T : LocTied l P AI) (J : ThetaL P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s)
include J hs
theorem solution {e : ℕ} {α : Om l} (hα : α ∈ Ks K s) {b : P.R.BdR} (hb : b ∈ Fl P 0)
    (h : ∀ σ ∈ Gj K s, qB P (logZl l (P.χQ σ)) * (algebraMap (Om l) P.R.BdR α * tt P ^ e) -
        (cB P (-(e : ℤ)) σ * P.actQdR σ b - b) ∈ Fl P ((e : ℤ) + 1)) : α = 0 := by
  have h3 := fun σ => mul_mem_deRhamPeriodFiltration_of_mem_zero (q_mem (logZl l (P.χQ σ))) (om_mem (P := P) α)
  have key : ∀ i : ℕ, i ≤ e → ∃ y ∈ Fl P 0, b = tt P ^ i * y := by
    intro i hi
    induction i with
    | zero => exact ⟨b, hb, by simp⟩
    | succ i ih =>
      obtain ⟨y, hy, rfl⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ : ∃ d, e = i + 1 + d := Nat.exists_eq_add_of_le hi
      have h0 : J.θ y = 0 := by
        refine (GlobalTheory.T.tate_invariants_cyclotomic_twist l AI.actC P.χQ ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K s hs
          ((i : ℤ) - (i + 1 + d : ℕ)) _ fun σ hσ => ?_).1 (by omega)
        have h1 := mul_mem_deRhamPeriodFiltration_of_mem_zero (q_mem ((P.χQ σ ^ ((i : ℤ) - (i + 1 + d : ℕ)) : ℚ_[l]ˣ) : ℚ_[l])) (act_mem σ hy)
        rw [← th_tw J _ _ hy, ← sub_eq_zero, ← th_sub J h1 hy, ← fl_succ J i (sub_mem h1 hy)]
        have h4 := (fl_pow J 0 (i + 1 + d) _).2 ⟨_, h3 σ, rfl⟩
        have h5 := sub_mem (fl_anti (a := i + 1) d (by simpa using h4))
          (fl_anti (a := i + 1) (d + 1) (by convert h σ hσ using 2; push_cast; ring))
        convert h5 using 1
        rw [mul_sub, ← tw_act]
        ring
      have := (fl_succ J i hy).2 h0
      exact (fl_pow J 0 (i + 1) _).1 (by simpa using this)
  obtain ⟨y, hy, rfl⟩ := key e le_rfl
  have := (GlobalTheory.T.cocycle_eq_log_cyclotomic_smul_add_coboundary l AI.actC P.χQ ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K s hs).2 α ⟨α, hα, rfl⟩
    (J.θ y) fun σ hσ => by
      have h1 := act_mem σ hy
      rw [← J.θ_Om, ← th_q J _ (om_mem α), ← J.θ_act σ y hy, ← th_sub J h1 hy, ← sub_eq_zero,
        ← th_sub J (h3 σ) (sub_mem h1 hy), ← fl_succ J e (sub_mem (h3 σ) (sub_mem h1 hy))]
      convert h σ hσ using 1
      rw [tw_act, sub_self]
      simp only [cB, zpow_zero, Units.val_one, map_one]
      ring
  exact (algebraMap (Om l) (PadicComplex l)).injective (this.trans (map_zero _).symm)

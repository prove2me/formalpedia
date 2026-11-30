-- Prove2me | solution 1 for Formalism.L2.Th1.D.OrbitCoverLemmas.odd_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:21.80544+00:00
-- url     : https://prove2.me/submissions/974241ff-0b45-4e72-8ae7-2f50dd6609f1

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_81.hex_5c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_GramExists
import Definitions.hex_6f.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NormLeInvOfLtOne
import Definitions.hex_55.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_GramMatrixExists
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_4a.hex_76.Thm_Formalism_InvariantFactorPaths_G7_CoboundarySeries_subst_single_var
import Theorems.hex_6e.hex_2e.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_subst_single_var
import Theorems.hex_ab.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_subst_single_var
import Theorems.hex_a6.hex_d6.Thm_Formalism_InvariantFactorPaths_G7_ScaledSeriesSubstitution_subst_C_mul
import Theorems.hex_e4.hex_2d.Thm_Formalism_L2_Th1_D_Pair_cc_lgF
import Theorems.hex_51.hex_58.Thm_Formalism_L2_Th1_D_Pair_cc_ps
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero
import Theorems.hex_26.hex_80.Thm_Formalism_L2_Th1_D_Pair_ps_comp
import Theorems.hex_bb.hex_94.Thm_Formalism_L2_Th1_D_Pair_subst_single_var
import Theorems.hex_a4.hex_c9.Thm_Formalism_L2_Th1_D_Pair_subst_sum
import Theorems.hex_7b.hex_72.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_C_mul
import Theorems.hex_3d.hex_97.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_single_var
import Theorems.hex_af.hex_6b.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_sum
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 UnrOK)
open Formalism.L2.Th1.D.OrbitCoverLemmas
namespace Formalism.L2.Th1.D.OrbitCoverLemmas
theorem _root_.solution {K : Type} [Field K] {l : ℕ} (hl : 2 ≤ l) {ι : Type} [Fintype ι]
    (M : ι → ι → K) (e : K) (w : ι → K) (h : ∀ r, e * w r = ∑ r', M r' r * w r') :
    MvPowerSeries.subst (fun x : Bool × ι => if x.1 = true then
        PowerSeries.subst (∑ r, MvPowerSeries.C (M x.2 r) * at1 (true, r) (lgF K l)) (expF K l)
        else (MvPowerSeries.X x : MvPowerSeries (Bool × ι) K))
        (∑ r, MvPowerSeries.C (w r) * at1 (true, r) (lgF K l)) =
      MvPowerSeries.C e * ∑ r, MvPowerSeries.C (w r) * at1 (true, r) (lgF K l) := by
  have hE := expSpec K l hl
  have hsum0 : ∀ r', MvPowerSeries.constantCoeff
      (∑ r, MvPowerSeries.C (M r' r) * at1 ((true, r) : Bool × ι) (lgF K l)) = 0 := by
    intro r'
    rw [map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_mul, Pair.constantCoeff_inVar_eq_zero _ (Pair.cc_lgF hl), mul_zero]
  obtain ⟨φ, hφdef⟩ : ∃ φ : Bool × ι → MvPowerSeries (Bool × ι) K, φ = fun x : Bool × ι =>
      if x.1 = true then
        PowerSeries.subst (∑ r, MvPowerSeries.C (M x.2 r) * at1 (true, r) (lgF K l)) (expF K l)
        else (MvPowerSeries.X x : MvPowerSeries (Bool × ι) K) := ⟨_, rfl⟩
  rw [← hφdef]
  have hφ0 : ∀ x, MvPowerSeries.constantCoeff (φ x) = 0 := by
    intro x
    rw [hφdef]
    dsimp only
    split_ifs
    · exact Pair.cc_ps (hsum0 _) hE.1
    · simp
  have hφ : MvPowerSeries.HasSubst φ := MvPowerSeries.hasSubst_of_constantCoeff_zero hφ0
  rw [Pair.subst_sum hφ, Finset.mul_sum]
  have h1 : ∀ r', MvPowerSeries.subst φ
      (MvPowerSeries.C (w r') * at1 (true, r') (lgF K l)) =
      MvPowerSeries.C (w r') *
        ∑ r, MvPowerSeries.C (M r' r) * at1 (true, r) (lgF K l) := by
    intro r'
    rw [TorusDerivation.subst_C_mul hφ, Pair.subst_single_var hφ]
    congr 1
    have e : φ (true, r') = PowerSeries.subst
        (∑ r, MvPowerSeries.C (M r' r) * at1 (true, r) (lgF K l)) (expF K l) := by
      rw [hφdef]
      exact if_pos rfl
    rw [e, Pair.ps_comp (hsum0 r') hE.1, hE.2.1,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (hsum0 r'))]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, ← map_mul, h r, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [map_mul]
  ring
end Formalism.L2.Th1.D.OrbitCoverLemmas

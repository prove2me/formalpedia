-- Prove2me | solution 1 for GlobalTheory.OnePlace.Unr.adjoint_substLogarithmsIntoParameters_of_logExponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:37.474126+00:00
-- url     : https://prove2.me/submissions/279b3cfb-73a1-494a-be69-a8239cc713a2

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Definitions.hex_f8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdjointSubstLogarithmsIntoParametersOfLogExponen
import Theorems.hex_c6.hex_f5.Thm_GlobalTheory_OnePlace_Unr_simeqW_map_iff
import Theorems.hex_01.hex_21.Thm_GlobalTheory_OnePlace_Unr_map_lg
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_OnePlace_Unr_map_pair
import Theorems.hex_bb.hex_d0.Thm_GlobalTheory_OnePlace_Unr_subst_inPar
import Theorems.hex_68.hex_23.Thm_GlobalTheory_OnePlace_Unr_subst_lubinTateLog_of_isMul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_2f.hex_87.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_map_pair
import Theorems.hex_e4.hex_2d.Thm_Formalism_L2_Th1_D_Pair_cc_lgF
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_CompareInert_mem_Wp_of_kur
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompareInert_norm_l_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.ThStr GlobalTheory.ThBe0 MvPowerSeries
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D Formalism.L2.Th1.D.Pair
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 DivAB d1 swap2 in3 UnrOK IsLawOfLog)
open GlobalTheory.CompareInert (mem_Wp_of_kur Wp_subset_Kur exists_pow_norm_le norm_l_lt)
open GlobalTheory GlobalTheory.OnePlace GlobalTheory.OnePlace.Unr
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.OnePlace.Unr
theorem _root_.solution {σ : ℂ_[l] →+* ℂ_[l]} {τ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l}
    (hτ : ∀ x, (MaximalUnramifiedExtension l).subtype (τ x) = σ ((MaximalUnramifiedExtension l).subtype x))
    {b : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)} (hb : IsBe0 σ (map (MaximalUnramifiedExtension l).subtype b)) : F2 l τ (inPar l b) := by
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hL : ∀ i : Fin 2, constantCoeff (at1 i (lgF (MaximalUnramifiedExtension l) l)) = 0 := fun i => constantCoeff_inVar_eq_zero _ (cc_lgF hl)
  have hLc : ∀ (c : MaximalUnramifiedExtension l) (i : Fin 2), constantCoeff (C c * at1 i (lgF (MaximalUnramifiedExtension l) l)) = 0 := fun c i => by
    rw [map_mul, hL, mul_zero]
  intro α hα hfix e e' he he'
  rw [subst_inPar hl b (constantCoeff_inVar_eq_zero _ he.1) (constantCoeff_X _), subst_inPar hl b (constantCoeff_X _) (constantCoeff_inVar_eq_zero _ he'.1),
    subst_lubinTateLog_of_isMul he, subst_lubinTateLog_of_isMul he']
  have h := hb.conj ((MaximalUnramifiedExtension l).subtype α) (mem_Wp_of_kur α.2 hα) (by rw [← hτ, ← hτ, hfix])
  rw [← hτ, ← map_lg, ← map_lg, ← map_C, ← map_C, ← map_mul, ← map_mul, ← map_pair b (hLc _ _) (hL _),
    ← map_pair b (hL _) (hLc _ _), simeqW_map_iff] at h
  exact h
end GlobalTheory.OnePlace.Unr

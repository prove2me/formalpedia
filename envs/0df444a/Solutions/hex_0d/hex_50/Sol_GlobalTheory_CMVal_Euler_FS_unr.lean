-- Prove2me | solution 1 for GlobalTheory.CMVal.Euler.FS_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:06:35.772746+00:00
-- url     : https://prove2.me/submissions/1262311e-4558-4449-bbfc-2d6bd2caa861

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallLocInShift
import Definitions.hex_61.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsInCMFieldTwoPrimesDegreeOneStatement
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplitStatement
import Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCosetsUnitIdelesCompletedOrderStatement
import Definitions.hex_5f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSectionIntegralFiniteIdeleUpToUnitsStatement
import Definitions.hex_a7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitRepresentativesSplitPrimeStatement
import Definitions.hex_6c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserSplitPlaceCmOrderNonunitStatement
import Definitions.hex_6c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceUniformiserIdeleStatement
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPairStatement
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConductorTimesSplitPrimesExponentsStatement
import Definitions.hex_95.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIntegralIdelesEulerProduct
import Theorems.hex_0a.hex_f7.Thm_GlobalTheory_CMVal_Euler_FS_union
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_CMVal_Euler_FS_step
import Theorems.hex_ef.hex_16.Thm_GlobalTheory_CMVal_Euler_FS_resid
import Theorems.hex_67.hex_ec.Thm_GlobalTheory_CMVal_Euler_update_le
import Theorems.hex_fc.hex_05.Thm_GlobalTheory_CMVal_Euler_mem_aboveF
import Theorems.hex_5d.hex_15.Thm_GlobalTheory_CMVal_Euler_omega_unifAt
import Theorems.hex_eb.hex_08.Thm_GlobalTheory_CMVal_Euler_one_sub_omega_ne
import Theorems.hex_b1.hex_c0.Thm_GlobalTheory_CMVal_Euler_over_iff_under
import Theorems.hex_bd.hex_97.Thm_GlobalTheory_T_heckeChar_unramified_inverse_split_pair
import Theorems.hex_57.hex_93.Thm_GlobalTheory_T_splitsInCMField_two_primes_degree_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal Filter Topology
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]
variable {c : Ideal (OF E)} {χ : HChar E} {S : ℂ} (hω : ∀ u ∈ hatOUnits c, omega χ S u = 1)
  (hB : Summable (cs (hatOUnits c) (omega χ S) intI)) (hu : IsUnitary χ) (hS : 0 < S.re)
  {m : HeightOneSpectrum (OF E) → ℕ} (hm : ∀ v, m v ≤ expIn c v) [IsCMField E]
include hω hB hu hS hm
open Classical
namespace GlobalTheory.CMVal.Euler
theorem _root_.solution (hF : TrivOnF χ) (T : Finset (HeightOneSpectrum (𝓞 E))) {v : HeightOneSpectrum (OF E)} (hv : Splits v)
    (hk : m v = 1) (hT : ∀ w ∈ T, ¬ Over w v) {P : HeightOneSpectrum (𝓞 E)} (hP : Over P v) (h : UnrAt χ P)
    (hl : ∀ w, Over w v → LevelLe χ w 1) :
    FS c χ S m T = eFactor χ S v P * (∏ w ∈ fib v, eulerFactor χ S w) * FS c χ S m (fib v ∪ T) := by
  obtain ⟨P', hP', hne⟩ : ∃ P', Over P' v ∧ P ≠ P' := by
    obtain ⟨A, B, hAB, hA, hB⟩ := hv
    by_cases e : P = A
    · exact ⟨B, hB, e ▸ hAB⟩
    · exact ⟨A, hA, e⟩
  obtain ⟨s1, s2⟩ := GlobalTheory.T.splitsInCMField_two_primes_degree_one E v hv
  obtain ⟨h', hval⟩ := GlobalTheory.T.heckeChar_unramified_inverse_split_pair E χ v P P' hF hv hP hP' hne (hl P' hP') h
  have hfib : fib v = {P, P'} := by
    ext w
    rw [mem_aboveF, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨s1 P P' hP hP' hne w, by rintro (rfl | rfl) <;> assumption⟩
  have h1 := FS_union hω hB hu hS (update_le hm v hk) T (fib v) fun w hw => by
    have hw' := (mem_aboveF w v).1 hw
    refine ⟨by rw [(over_iff_under _ _).1 hw', Function.update_self], fun e => hT w e hw', ?_⟩
    rcases s1 P P' hP hP' hne w hw' with rfl | rfl <;> assumption
  have h2 := FS_resid hω hB hm (fib v ∪ T) hv hP h hk fun w hw => Finset.mem_union_left _ ((mem_aboveF w v).2 hw)
  have e1 := one_sub_omega_ne hu hS P
  have e2 := one_sub_omega_ne hu hS P'
  rw [omega_unifAt, (s2 P hP).1] at e1
  rw [omega_unifAt, (s2 P' hP').1, hval, Units.val_inv_eq_inv_val] at e2
  rw [FS_step hω hB hm hF T hv hk hT, h1, h2]
  conv => enter [1, 2, 2, 1]; rw [hfib]
  conv => enter [2, 1, 2]; rw [hfib]
  rw [Finset.prod_pair hne, eulerFactor, eulerFactor, if_pos h, if_pos h', (s2 P hP).1, (s2 P' hP').1, hval,
    Units.val_inv_eq_inv_val, eFactor]
  generalize (1 - (val χ P : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-S)) = a at *
  generalize (1 - (val χ P : ℂ)⁻¹ * (Ideal.absNorm v.asIdeal : ℂ) ^ (-S)) = b at *
  field_simp
end GlobalTheory.CMVal.Euler

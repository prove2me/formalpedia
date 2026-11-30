-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBr2.real_characters_input
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:39:23.981047+00:00
-- url     : https://prove2.me/submissions/b52f1e53-ee6c-4cbb-acde-a754f8871832

import Definitions.hex_7e.hex_8e.Def_Formalism_SizeWindowBrackets_SmoothedRemainderRealIntegralFormula
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Theorems.hex_8c.hex_c6.Thm_Formalism_LFunctionChainParameters_LBr2_dirChar_zero
import Theorems.hex_f0.hex_a6.Thm_Formalism_LFunctionChainParameters_LBr2_sameChar_prim
import Theorems.hex_0d.hex_98.Thm_Formalism_LFunctionChainParameters_LBr2_chi_eight_primitive
import Theorems.hex_f9.hex_41.Thm_Formalism_LFunctionChainParameters_LBr2_component_two_one
import Theorems.hex_98.hex_0d.Thm_Formalism_LFunctionChainParameters_LBr2_change_level_one
import Theorems.hex_0b.hex_5e.Thm_Formalism_LFunctionChainParameters_LBr2_H_gen
import Theorems.hex_11.hex_e7.Thm_Formalism_LFunctionChainParameters_LBr2_psi_H_pow
import Theorems.hex_c9.hex_c1.Thm_Formalism_LFunctionChainParameters_LBr2_component_two_neg
import Theorems.hex_7e.hex_27.Thm_Formalism_LFunctionChainParameters_LBr2_real_cases
import Theorems.hex_79.hex_57.Thm_Formalism_FrobeniusOrbits_hostGroup
import Theorems.hex_fe.hex_32.Thm_Formalism_LFunctionChainParameters_LHost_dirChar_unit
import Theorems.hex_66.hex_33.Thm_Formalism_LFunctionChainParameters_LHost_dirichlet_character_injective
import Theorems.hex_e1.hex_0d.Thm_Formalism_LFunctionChainParameters_LHost_recSurjective_valid


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology ArithmeticFunction DirichletCharacter
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBr2
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2
namespace Formalism.LFunctionChainParameters.LBr2
theorem _root_.solution : HostRealChars := by
  intro e q d _ _ h ψ hsq
  have hD : dirChar (recMap e q d) ψ ^ 2 = 1 := by
    rw [← changeLevel_primitiveCharacter (dirChar (recMap e q d) ψ), ← map_pow,
      show (dirChar (recMap e q d) ψ).primitiveCharacter ^ 2 = 1 from hsq, map_one]
  have hreal : ∀ g : E0 × HA e, ψ g = 1 ∨ ψ g = -1 := by
    intro g
    obtain ⟨u, hu⟩ := recSurjective_valid e q d h (Multiplicative.ofAdd g)
    have h1 := DFunLike.congr_fun hD (u : ZMod (hostN e q d))
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, dirChar_unit, hu, toAdd_ofAdd] at h1
    exact mul_self_eq_one_iff.1 (by rw [← sq]; exact h1)
  rcases hreal ((0, 0), Additive.ofMul (FrobeniusOrbits.hcl e (TwoAdicCyclotomicDecomposition.u5 (e + 2)))) with h5 | h5
  · have hall : ∀ t : HA e, ψ ((0, 0), t) = 1 := by
      intro t
      obtain ⟨k, hk⟩ := H_gen e (Additive.toMul t)
      have : t = Additive.ofMul ((FrobeniusOrbits.hcl e (TwoAdicCyclotomicDecomposition.u5 (e + 2))) ^ k) := by rw [← hk]; rfl
      rw [this, psi_H_pow, h5, one_pow]
    have h2 : ∀ u : (ZMod (hostN e q d))ˣ,
        changeLevel ((one_dvd (2 ^ (e + 2))).trans (two_dvd_hostN e q d)) one1 (u : ZMod _)
          = ψ ((0, 0), Additive.ofMul (FrobeniusOrbits.hcl e (ZMod.unitsMap (two_dvd_hostN e q d) u))) := by
      intro u
      rw [change_level_one]
      exact component_two_one ψ hall u
    rcases real_cases h ψ one1 (one_dvd _) isPrimitive_one_level_one h2 with c | c | c | c
    · left
      rw [change_level_one, ← dirChar_zero e q d] at c
      exact dirichlet_character_injective e q d h c
    · exact Or.inr (Or.inr (Or.inl c))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))))
  · have he : e ≠ 0 := by
      rintro rfl
      obtain ⟨-, -, -, -, -, -, -, ho, -⟩ := FrobeniusOrbits.hostGroup 0
      rw [pow_zero, orderOf_eq_one_iff] at ho
      rw [ho] at h5
      have h0 : ψ ((0, 0), Additive.ofMul (1 : FrobeniusOrbits.HGrp 0)) = 1 := AddChar.map_zero_eq_one ψ
      rw [h0] at h5
      norm_num at h5
    have h8 : 8 ∣ 2 ^ (e + 2) := by
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      exact ⟨2 ^ e', by rw [Nat.succ_eq_add_one]; ring⟩
    rcases real_cases h ψ chi8 h8 chi_eight_primitive (component_two_neg ψ h8 h5) with c | c | c | c
    · exact Or.inr (Or.inl (sameChar_prim _ _ _ chi_eight_primitive c))
    · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c))))))
end Formalism.LFunctionChainParameters.LBr2

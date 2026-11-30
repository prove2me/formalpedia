-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBr2.valuesIff_valid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:05:13.442944+00:00
-- url     : https://prove2.me/submissions/23cdb995-23ac-47b9-ad95-5c6d42ca52c5

import Definitions.hex_7e.hex_8e.Def_Formalism_SizeWindowBrackets_SmoothedRemainderRealIntegralFormula
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Theorems.hex_64.hex_bf.Thm_Formalism_LFunctionChainParameters_LBr2_ell_is_log_derivative
import Theorems.hex_7e.hex_26.Thm_Formalism_LFunctionChainParameters_LBr2_g_psi_at_modulus
import Theorems.hex_7e.hex_53.Thm_Formalism_LFunctionChainParameters_LBr2_same_character_g
import Theorems.hex_8f.hex_95.Thm_Formalism_LFunctionChainParameters_LBr2_quadratic_characters_input
import Theorems.hex_5f.hex_0c.Thm_Formalism_LFunctionChainParameters_LBr2_quad_ne_zero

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
theorem _root_.solution : ValuesIff := by
  intro e q d _ _ h x ε C
  obtain ⟨s1, s2, s3⟩ := quadratic_characters_input e q d h
  obtain ⟨n1, n2, n3⟩ := quad_ne_zero e
  obtain ⟨l1, g1, -⟩ := same_character_g _ _ _ _ s1
  obtain ⟨l2, g2, -⟩ := same_character_g _ _ _ _ s2
  obtain ⟨l3, g3, -⟩ := same_character_g _ _ _ _ s3
  have hG := (g_psi_at_modulus e q d).1
  have hL := ell_is_log_derivative e q d
  constructor
  · intro hv
    have v1 := hv psC (Or.inl rfl)
    have v2 := hv chC (Or.inr (Or.inl rfl))
    have v3 := hv chpsC (Or.inr (Or.inr rfl))
    rw [hG _ n1, hL, g1, l1] at v1
    rw [hG _ n2, hL, g2, l2] at v2
    rw [hG _ n3, hL, g3, l3] at v3
    exact ⟨v1, v2, v3⟩
  · rintro ⟨v1, v2, v3⟩ ψ (rfl | rfl | rfl)
    · rw [hG _ n1, hL, g1, l1]; exact v1
    · rw [hG _ n2, hL, g2, l2]; exact v2
    · rw [hG _ n3, hL, g3, l3]; exact v3
end Formalism.LFunctionChainParameters.LBr2

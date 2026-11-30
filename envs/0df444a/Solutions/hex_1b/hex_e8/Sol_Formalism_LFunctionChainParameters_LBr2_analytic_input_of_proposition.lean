-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBr2.analytic_input_of_proposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:21:03.930517+00:00
-- url     : https://prove2.me/submissions/f40125db-2a26-4a62-9f3e-a3eaa09b290e

import Definitions.hex_7e.hex_8e.Def_Formalism_SizeWindowBrackets_SmoothedRemainderRealIntegralFormula
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Theorems.hex_f5.hex_8b.Thm_Formalism_LFunctionChainParameters_LBr2_character_of_facts
import Theorems.hex_94.hex_10.Thm_Formalism_LFunctionChainParameters_LBr2_thin_iff
import Theorems.hex_7e.hex_53.Thm_Formalism_LFunctionChainParameters_LBr2_same_character_g
import Theorems.hex_40.hex_bd.Thm_Formalism_LFunctionChainParameters_LBr2_valuesIff_valid
import Theorems.hex_54.hex_f6.Thm_Formalism_LFunctionChainParameters_LBr2_prime_congruence_conditions
import Theorems.hex_0b.hex_55.Thm_Formalism_LFunctionChainParameters_LBr2_real_characters_input
import Theorems.hex_19.hex_83.Thm_Formalism_LFunctionChainParameters_LBr2_modulus_formula
import Theorems.hex_db.hex_46.Thm_Formalism_LFunctionChainParameters_LBr2_zeroFreeBox_same
import Theorems.hex_5c.hex_3c.Thm_Formalism_LFunctionChainParameters_LBr2_thin_one_of
import Theorems.hex_36.hex_15.Thm_Formalism_LFunctionChainParameters_LBr2_thin_of_no_exceptional_zero
import Theorems.hex_7e.hex_e4.Thm_Formalism_LFunctionChainParameters_LBr2_no_exceptional_zero_of_real
import Theorems.hex_2f.hex_c4.Thm_Formalism_LFunctionChainParameters_LBr2_chi_eight_ne_one
import Theorems.hex_b1.hex_bd.Thm_Formalism_LFunctionChainParameters_LBr2_box_real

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
theorem _root_.solution : AnalyticInputsFromPNT := by
  intro hG hZ hP hRS hD hR hNR hNE
  obtain ⟨c₁, hc₁, hc₁', hNo⟩ := no_exceptional_zero_of_real hZ
  refine ⟨c₁ / 256, by positivity, fun ε A hε hA => ?_⟩
  obtain ⟨x1, hT⟩ := thin_of_no_exceptional_zero hP hRS hD hR ε c₁ hε hc₁ hc₁'
  obtain ⟨x2, hL⟩ := hNE ε A hε hA
  obtain ⟨x3, hO⟩ := thin_one_of hG ε (c₁ / 256) hε
  refine ⟨max (max x1 x2) x3, fun x hx C q d _ _ h25 => ?_⟩
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨h8, h16, w1, w2, w3, w4, hs, hsp, g1, g2, g3, g4, g5, g6, v1, v2, v3⟩ := h25
  have hH := prime_congruence_conditions q d Fact.out Fact.out h8 h16 hs
  refine ⟨hH, fun e he => ⟨?_, (valuesIff_valid e q d hH x ε C).2 ⟨v1, v2, v3⟩⟩⟩
  refine (thin_iff e q d _ _).2 ⟨fun ψ hψ y hy => ?_, fun y hy => hO x hx3 y hy⟩
  have hX1 : 0 < X1 ε x := Real.exp_pos _
  have hX2 : 0 < X2 ε x := Real.exp_pos _
  have hQ1 : 0 ≤ 8 * X1 ε x := by positivity
  have hQ2 : 0 ≤ 8 * X1 ε x * X2 ε x := by positivity
  obtain ⟨-, ⟨hdvd, -⟩, hne⟩ := character_of_facts e q d hH ψ
  have hlq : Real.log (condOf e q d ψ) ≤ 2 * x ^ (ε / 5) * Real.log x ^ 2 := by
    have hup := (hL x hx2 (2 ^ e) q d Nat.one_le_two_pow he w1 w2 w3 w4).2.2.2.2
    rw [← modulus_formula e q d] at hup
    refine le_trans (Real.log_le_log ?_ ?_) hup
    · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (condOf e q d ψ))
    · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (hostN e q d))) hdvd
  refine hT x hx1 _ (chiOf e q d ψ) (hne hψ).1 (hNo _ _ ?_) hlq y hy
  intro hsq σ hσ
  rcases real_characters_input e q d hH ψ hsq with c | c | c | c | c | c | c | c
  · exact absurd c hψ
  · rw [(same_character_g _ _ _ _ c).2.2.2.1]
    by_cases h1 : σ < 1
    · exact hNR.2 σ (by linarith) h1
    · exact LFunction_ne_zero_of_one_le_re chi8 (Or.inl chi_eight_ne_one) (by simpa using not_lt.1 h1)
  · exact box_real hQ1 (zeroFreeBox_same c g1.2.2.2) σ hσ
  · exact box_real hQ1 (zeroFreeBox_same c g2.2.2.2) σ hσ
  · exact box_real hQ2 (zeroFreeBox_same c g3.2.2.2) σ hσ
  · exact box_real hQ2 (zeroFreeBox_same c g4.2.2.2) σ hσ
  · exact box_real hQ2 (zeroFreeBox_same c g5.2.2.2) σ hσ
  · exact box_real hQ2 (zeroFreeBox_same c g6.2.2.2) σ hσ
end Formalism.LFunctionChainParameters.LBr2

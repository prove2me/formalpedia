-- Prove2me | solution 1 for Formalism.L2.Col.xi_unit_at_gaussian_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:14:23.018102+00:00
-- url     : https://prove2.me/submissions/0e736ce0-a1b1-4828-a128-c50e72f0cfd9

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_2f.hex_e2.Thm_Formalism_L2_Col_ciConjPiG_ne_zero
import Theorems.hex_15.hex_92.Thm_Formalism_L2_Col_prime_generator_formula
import Theorems.hex_ab.hex_84.Thm_Formalism_L2_Col_highest_weight_element_ne
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution : ciXiUnitG (toyPrimes LL hLL) (nd2Xi LL hLL) := by
  have hPr := examplePrimes_ok LL hLL
  intro i
  refine ⟨-(nd2B i), ?_, fun w hw => ?_⟩
  · have h1 : ¬ ((toyFirstParameter : ℕ) : ℤ) ∣ -(((Examples₂.H0.condN : ℕ) : ℤ) * 18) := by decide +kernel
    have h2 : ¬ ((toySecondParameter : ℕ) : ℤ) ∣ -(((Examples₂.H0.condN : ℕ) : ℤ) * 768) := by decide +kernel
    fin_cases i
    · exact h1
    · exact h2
  · have hc : (nd2X LL hLL).conjO ((toyPrimes LL hLL).piG i) ∈ w.asIdeal := (mem_divs (ciConjPiG_ne_zero hPr i) w).1 hw
    rw [prime_generator_formula, conjO_hz _ _ _ _ example_discriminant_pos] at hc
    have hs : hwO Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL) ∉ w.asIdeal := by
      intro hm
      apply one_notMem w
      have e : (1 : 𝓞 (nd2X LL hLL).E) = hz Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL) 1 (-nd2B i) -
          ((-nd2B i : ℤ) : 𝓞 (nd2X LL hLL).E) * hwO Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL) := by
        unfold hz; push_cast; ring
      rw [e]
      exact sub_mem hc (Ideal.mul_mem_left _ _ hm)
    refine redP_eq w (r := -1) hs ?_ ?_
    · show hwE Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL) * nd2Xi LL hLL = _
      unfold nd2Xi
      rw [map_neg, map_one, mul_div_cancel₀ _ (highest_weight_element_ne LL hLL)]
    · rw [← map_intCast (Ideal.Quotient.mk w.asIdeal), ← map_mul, Ideal.Quotient.eq]
      have e : hwO Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL) * ((-nd2B i : ℤ) : 𝓞 (nd2X LL hLL).E) - (-1) =
          hz Examples₂.H0.toHostRaw ndIota LL (exampleField_le_cyclotomic.trans hLL) 1 (-nd2B i) := by
        unfold hz; push_cast; ring
      rw [e]
      exact hc
end Formalism.L2.Col

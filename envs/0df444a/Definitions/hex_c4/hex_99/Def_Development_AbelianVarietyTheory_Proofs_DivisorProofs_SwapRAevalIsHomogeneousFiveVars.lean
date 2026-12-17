-- Prove2me | Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapRAevalIsHomogeneousFiveVars
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapRAevalIsHomogeneousFiveVars
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:04:11.172311+00:00
-- url     : https://prove2.me/theorems/c499c759-1269-5910-a034-413972bf905f
-- title:
--   Swap RAeval Is Homogeneous Five Vars
-- statement:
--   Definitions and structural lemmas for Swap RAeval Is Homogeneous Five Vars, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapRAevalIsHomogeneousFiveVars.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ArInt
namespace GlobalTheory.CovTest.SwapLine
def linearSum (a b : ℤ) : MvPolynomial (Fin 2) ℝ := C ((a : ℝ) + b) * X 0 + C 2 * X 1
def quadraticPart (a b : ℤ) : MvPolynomial (Fin 2) ℝ := C ((a : ℝ) * b) * X 0 ^ 2 + C ((a : ℝ) + b) * (X 0 * X 1) + X 1 ^ 2
noncomputable def swapPow (a b : ℤ) : ℕ → Polynomial (MvPolynomial (Fin 2) ℝ)
  | 0 => Polynomial.C (C 2)
  | 1 => Polynomial.C (linearSum a b)
  | n + 2 => Polynomial.C (linearSum a b) * swapPow a b (n + 1) -
      (Polynomial.C (quadraticPart a b) + Polynomial.C (C (((a : ℝ) - b) ^ 2)) * Polynomial.X) * swapPow a b n
def swapR (d : ℕ) (a b : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℝ := (swapPow a b (d + 2)).coeff i
def swapP (d : ℕ) (a b : ℤ) : MvPolynomial (Fin 5) ℝ :=
  ∑ i ∈ Finset.range (d + 3), (∑ k ∈ Finset.range i, (X 3 * X 4) ^ k * (X 0 * (X 3 + X 4 - X 0)) ^ (i - 1 - k)) *
    aeval ![X 3 + X 4, X 2] (swapR d a b i)
def fibPoly (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (m + 1), C ((m.choose j : ℝ) *
    ∫ t in (0 : ℝ)..1, (t * (1 - t)) ^ j * (1 - 4 * (t * (1 - t))) ^ (m - j)) * (X 0 ^ (2 * j) * X 1 ^ (m - j))
def swapG : ℕ → ℤ → ℤ → MvPolynomial (Fin 3) ℝ
  | 0, _, _ => 0
  | d + 1, a, b => C (1 / 2 : ℝ) * X 0 * ∑ i ∈ Finset.range (d + 3), ∑ k ∈ Finset.range i,
      (X 0 * X 1) ^ k * aeval ![X 0 + X 1, X 0 * X 1] (fibPoly (i - 1 - k)) * aeval ![X 0 + X 1, X 2] (swapR d a b i)
section Universal
open GlobalTheory.LineForm
end Universal
end GlobalTheory.CovTest.SwapLine
end



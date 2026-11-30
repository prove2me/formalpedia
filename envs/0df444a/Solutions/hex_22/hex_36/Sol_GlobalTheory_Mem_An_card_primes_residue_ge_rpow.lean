-- Prove2me | solution 1 for GlobalTheory.Mem.An.card_primes_residue_ge_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:12:47.391057+00:00
-- url     : https://prove2.me/submissions/07187ea2-07bd-47f8-afb4-0275d66e4754

import Mathlib
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_c5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimesAPIntervalOfTzRat
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Theorems.hex_d9.hex_92.Thm_Formalism_HermitianLattices_GL2PrimeSums_primesInProgressionCountLowerBound
import Theorems.hex_2c.hex_ca.Thm_GlobalTheory_Mem_An_primesAPInterval_of_tzRat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
namespace GlobalTheory.Mem.An
theorem _root_.solution :
    GlobalTheory.Mem.An.TZRat → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ m₀ a₀ : ℕ, 3 ≤ m₀ → Nat.Coprime a₀ m₀ → ∀ X : ℝ, 0 < X → (1 / 4) * Real.log x ^ 2 * Real.log m₀ ≤ Real.log X → x ^ (eps / 6) ≤ Real.log X → X ^ ((9 : ℝ) / 10) ≤ ((Formalism.HermitianLattices.GL2PrimeSums.PP m₀ a₀ X).card : ℝ) := by
  intro h eps h0 h1
  obtain ⟨C₀, Cr, cr, c, hC₀, hCr, hcr, hc, hP⟩ := GlobalTheory.Mem.An.primesAPInterval_of_tzRat h
  exact Formalism.HermitianLattices.GL2PrimeSums.primesInProgressionCountLowerBound C₀ Cr cr c hC₀ hCr hcr hc hP eps h0 (by linarith)
end GlobalTheory.Mem.An

-- Prove2me | Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:12:41.990201+00:00
-- url     : https://prove2.me/theorems/ba816edc-4c76-46d3-b19d-31d68d87c68d
-- title:
--   Squarefree Prime Sum Exceptional
-- statement:
--   Definitions and structural lemmas for Squarefree Prime Sum Exceptional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquarefreePrimeSumExceptional.lean

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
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
namespace GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)
def cls (m₀ s a₀ : ℕ) : Finset ℕ := (range (m₀ * s)).filter (fun b => b ≡ a₀ [MOD m₀] ∧ Nat.Coprime b s)
def Exc (m₀ a₀ : ℕ) (lo : ℝ) (s : ℕ) : Prop :=
  ∃ (_ : NeZero (m₀ * s)) (χ : DirichletCharacter ℂ (m₀ * s)) (β : ℝ), IsExcRat χ β ∧ lo < β ∧
    ∑ b ∈ cls m₀ s a₀, (jacobiSym (b : ℤ) s : ℂ) * χ (b : ZMod (m₀ * s)) ≠ 0
end GlobalTheory.Mem.An.JacobiMean
namespace GlobalTheory.Mem.An
open JacobiMean
end GlobalTheory.Mem.An



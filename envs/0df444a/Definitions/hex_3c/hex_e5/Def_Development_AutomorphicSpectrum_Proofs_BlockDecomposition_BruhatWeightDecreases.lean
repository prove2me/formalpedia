-- Prove2me | Definitions.hex_3c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:25:33.123158+00:00
-- url     : https://prove2.me/theorems/3ce59299-c561-5030-af2b-93c1b01933e1
-- title:
--   Bruhat Weight Decreases
-- statement:
--   Definitions and structural lemmas for Bruhat Weight Decreases, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_9a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IwahoriEntryBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
namespace GlobalTheory.CompanionTheory.SatPow.Triang
section Basic
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Basic
section Minor
open scoped Pointwise
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
def IwEnt (M : Matrix (Fin n) (Fin n) L) : Prop :=
  (∀ i j, Valued.v (M i j) ≤ 1) ∧ ∀ i j, j < i → Valued.v (M i j) < 1
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end Minor
section Block
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
abbrev Up (n m : ℕ) : Type := {a : Fin n // m ≤ a.val}
end Block
end GlobalTheory.CompanionTheory.SatPow.Triang
namespace GlobalTheory.CompanionTheory.SatPow
end GlobalTheory.CompanionTheory.SatPow
end



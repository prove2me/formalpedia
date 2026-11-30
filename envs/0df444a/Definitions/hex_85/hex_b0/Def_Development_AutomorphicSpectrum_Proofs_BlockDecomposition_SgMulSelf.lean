-- Prove2me | Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:21.081665+00:00
-- url     : https://prove2.me/theorems/85b0afc1-0379-534e-8a58-bd33b5a08bc5
-- title:
--   Sg Mul Self
-- statement:
--   Definitions and structural lemmas for Sg Mul Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace GlobalTheory.CompanionTheory.RealMult.BdSqProof
open GlobalTheory.CompanionTheory.RealMult
open CompanionTheory.D.LK (Pos key tc)
open Formalism.REAL (GlRel)
section Ring
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℂ R]
  (c : ι → ι → ι → ℂ) (L an cr : ι → R)
end Ring
section Constants
variable {n : ℕ}
end Constants
section Letters
variable {n : ℕ}
def tw (i j : Ix n) : ℂ := if keyR j < keyR i then -1 else 1
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Letters
end GlobalTheory.CompanionTheory.RealMult.BdSqProof



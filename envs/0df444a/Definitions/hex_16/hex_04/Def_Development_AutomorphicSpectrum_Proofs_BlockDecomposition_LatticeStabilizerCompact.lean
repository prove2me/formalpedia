-- Prove2me | Definitions.hex_16.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerCompact
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeStabilizerCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:43.401762+00:00
-- url     : https://prove2.me/theorems/1604c647-0f22-5db7-9beb-179b63a7e719
-- title:
--   Lattice Stabilizer Compact
-- statement:
--   Definitions and structural lemmas for Lattice Stabilizer Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeStabilizerCompact.lean

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.CompanionTheory.KFin.CompactStab
section Abstract
variable {R : Type} [CommRing R] {O : Subring R} {n : ℕ}
variable [TopologicalSpace R] [IsTopologicalRing R]
variable [T2Space R]
end Abstract
section Place
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Place
end GlobalTheory.CompanionTheory.KFin.CompactStab



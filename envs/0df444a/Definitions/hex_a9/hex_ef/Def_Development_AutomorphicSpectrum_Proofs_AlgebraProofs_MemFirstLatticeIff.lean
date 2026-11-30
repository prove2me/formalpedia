-- Prove2me | Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:28:13.48448+00:00
-- url     : https://prove2.me/theorems/a9eff063-e84a-54df-b757-967cc7d39d1c
-- title:
--   Mem First Lattice Iff
-- statement:
--   Definitions and structural lemmas for Mem First Lattice Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}
section dId
variable [DecidableEq F]
end dId
end GlobalTheory.CompanionTheory.Ar.Num.PtDx



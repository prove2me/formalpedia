-- Prove2me | Definitions.hex_e3.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ExistsMulConjTransposeEqOfPosDef
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ExistsMulConjTransposeEqOfPosDef
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:38:05.638932+00:00
-- url     : https://prove2.me/theorems/e3a473fc-3095-5aad-b568-c8126d44b773
-- title:
--   Exists Mul Conj Transpose Eq Of Pos Def
-- statement:
--   Definitions and structural lemmas for Exists Mul Conj Transpose Eq Of Pos Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ExistsMulConjTransposeEqOfPosDef.lean

import Definitions.hex_e8.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CRSecB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open scoped ComplexOrder ContDiff
namespace PositivityTheory.Rg.Sw.HSt.CRSec
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.LVs.HolB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def bO (a0 V : Mn n) : Mn n := a0 * (1 + imaginary V)
def sec (a0 V : Mn n) : M2 n := (fromBlocks 1 (reP V) 0 1 : M2 n) * fromBlocks (bO a0 V) 0 0 ((bO a0 V)ᴴ)⁻¹
end PositivityTheory.Rg.Sw.HSt.CRSec
namespace PositivityTheory.Rg.Sw.HSt
end PositivityTheory.Rg.Sw.HSt



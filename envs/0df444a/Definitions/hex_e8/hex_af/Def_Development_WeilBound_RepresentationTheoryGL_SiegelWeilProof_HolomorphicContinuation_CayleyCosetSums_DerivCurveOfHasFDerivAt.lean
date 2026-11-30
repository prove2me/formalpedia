-- Prove2me | Definitions.hex_e8.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DerivCurveOfHasFDerivAt
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DerivCurveOfHasFDerivAt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T02:46:28.819511+00:00
-- url     : https://prove2.me/theorems/e8afea6b-7c44-56e1-8582-eb42aec36156
-- title:
--   Deriv Curve Of Has FDeriv At
-- statement:
--   Definitions and structural lemmas for Deriv Curve Of Has FDeriv At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DerivCurveOfHasFDerivAt.lean

import Mathlib
import Definitions.hex_32.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LocTauAlt
import Definitions.hex_dd.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MatInv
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
namespace PositivityTheory.Rg.Sw.HSt.MI
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def Z1 (Z : M2 n) : M2 n := (1 / 2 : ℂ) • (Z + sig Z)
def Z2 (Z : M2 n) : M2 n := (1 / (2 * Complex.I)) • (Z - sig Z)
end PositivityTheory.Rg.Sw.HSt.MI



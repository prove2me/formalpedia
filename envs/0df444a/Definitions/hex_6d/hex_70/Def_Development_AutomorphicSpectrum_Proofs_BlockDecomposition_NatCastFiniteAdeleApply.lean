-- Prove2me | Definitions.hex_6d.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastFiniteAdeleApply
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastFiniteAdeleApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:09.551136+00:00
-- url     : https://prove2.me/theorems/6d70c622-ef88-59a2-a822-e1308a0e6311
-- title:
--   Nat Cast Finite Adele Apply
-- statement:
--   Definitions and structural lemmas for Nat Cast Finite Adele Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatCastFiniteAdeleApply.lean

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.RgEis PositivityTheory.RgEis.TF
open WithZero Multiplicative
namespace GlobalTheory.CompanionTheory.EisTF
variable {k : Type} [Field k] [NumberField k]
end GlobalTheory.CompanionTheory.EisTF



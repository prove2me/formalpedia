-- Prove2me | Definitions.hex_41.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToIdeleMulSelf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToIdeleMulSelf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:35:42.56015+00:00
-- url     : https://prove2.me/theorems/4164554b-10f0-5582-81d2-d9381daa3787
-- title:
--   To Idele Mul Self
-- statement:
--   Definitions and structural lemmas for To Idele Mul Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ToIdeleMulSelf.lean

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
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical
namespace GlobalTheory.CompanionTheory.RgEisAsm
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.CompanionTheory.RgEisAsm



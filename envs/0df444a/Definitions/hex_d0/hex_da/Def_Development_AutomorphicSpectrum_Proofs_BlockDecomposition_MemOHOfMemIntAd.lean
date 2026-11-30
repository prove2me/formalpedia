-- Prove2me | Definitions.hex_d0.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOHOfMemIntAd
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOHOfMemIntAd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:15.54169+00:00
-- url     : https://prove2.me/theorems/d0da807c-cd92-5180-a3b3-7c787ddb7122
-- title:
--   Mem OHOf Mem Int Ad
-- statement:
--   Definitions and structural lemmas for Mem OHOf Mem Int Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemOHOfMemIntAd.lean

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
open NumberField IsDedekindDomain Matrix Topology
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.EisCol
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
def finPart : 𝔸[k] →+* FiniteAdeleRing (𝓞 k) k := RingHom.snd _ _
end GlobalTheory.CompanionTheory.EisCol



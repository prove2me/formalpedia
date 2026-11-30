-- Prove2me | Definitions.hex_61.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInfiniteIdeleInclusion
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInfiniteIdeleInclusion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:35:09.519728+00:00
-- url     : https://prove2.me/theorems/611a118e-45e9-563f-9acf-49dd66d13e8a
-- title:
--   Continuous Infinite Idele Inclusion
-- statement:
--   Definitions and structural lemmas for Continuous Infinite Idele Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInfiniteIdeleInclusion.lean

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.EisTestFun
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup PositivityTheory.RgEis PositivityTheory.RgEis.TF
variable {k : Type} [Field k] [NumberField k]
end GlobalTheory.CompanionTheory.EisTestFun



-- Prove2me | Definitions.hex_5f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapMemKGL
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapMemKGL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:45:52.899957+00:00
-- url     : https://prove2.me/theorems/5f6fcf2b-d933-5465-adb3-2c53cd102315
-- title:
--   Map Mem KGL
-- statement:
--   Definitions and structural lemmas for Map Mem KGL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So
namespace GlobalTheory.CompanionTheory.RgEisSo.JIwaAd
section Dg
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
end Dg
section Ad
variable {E R : Type} [Field E] [CommRing R] (A : Ad E R)
variable {n : Type} [Fintype n] [DecidableEq n]
end Ad
section Main
open GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R] [TopologicalSpace R]
end Main
end GlobalTheory.CompanionTheory.RgEisSo.JIwaAd



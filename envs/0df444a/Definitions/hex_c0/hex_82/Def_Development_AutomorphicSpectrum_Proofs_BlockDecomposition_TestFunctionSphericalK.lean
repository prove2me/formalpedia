-- Prove2me | Definitions.hex_c0.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionSphericalK
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionSphericalK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:38.345131+00:00
-- url     : https://prove2.me/theorems/c0820a46-23a7-5d2b-b2e5-2b1c3506dec3
-- title:
--   Test Function Spherical K
-- statement:
--   Definitions and structural lemmas for Test Function Spherical K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionSphericalK.lean

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing Pointwise
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic
namespace GlobalTheory.CompanionTheory.EisTestK
section Concrete
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G]
end Concrete
end GlobalTheory.CompanionTheory.EisTestK



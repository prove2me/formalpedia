-- Prove2me | Definitions.hex_2a.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermConvergence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermConvergence
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:44.225645+00:00
-- url     : https://prove2.me/theorems/2af37cd8-9c93-5de5-af17-0319bf417654
-- title:
--   Side Term Convergence
-- statement:
--   Definitions and structural lemmas for Side Term Convergence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SideTermConvergence.lean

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
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
namespace GlobalTheory.CompanionTheory.RgEisSide
variable {G : Type} [Group G] [TopologicalSpace G]
  {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.CompanionTheory.RgEisSide



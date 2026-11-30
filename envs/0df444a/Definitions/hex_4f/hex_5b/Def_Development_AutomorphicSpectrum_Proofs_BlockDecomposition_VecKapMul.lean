-- Prove2me | Definitions.hex_4f.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VecKapMul
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VecKapMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:34:42.295648+00:00
-- url     : https://prove2.me/theorems/4f5bff15-13e8-5572-9f33-43250b1438c3
-- title:
--   Vec Kap Mul
-- statement:
--   Definitions and structural lemmas for Vec Kap Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VecKapMul.lean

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
open scoped NumberField.AdeleRing
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
namespace GlobalTheory.CompanionTheory.RgEisTerm
section Lin
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
end Lin
section ZetaNonvanishing₂
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
end ZetaNonvanishing₂
section Main
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G]
end Main
end GlobalTheory.CompanionTheory.RgEisTerm



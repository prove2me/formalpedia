-- Prove2me | Definitions.hex_1f.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscOrbitBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscOrbitBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:36:03.167007+00:00
-- url     : https://prove2.me/theorems/1f7c5aa0-70f3-5fd1-a40d-92938e1b1f45
-- title:
--   Holomorphic Disc Orbit Bound
-- statement:
--   Definitions and structural lemmas for Holomorphic Disc Orbit Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicDiscOrbitBound.lean

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
namespace GlobalTheory.CompanionTheory.Ar.Plug.Disc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.FinHolAtlas
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Atlas
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end Atlas
variable {P J : Ideal (MRing ι)} {e : ℕ}
end GlobalTheory.CompanionTheory.Ar.Plug.Disc
namespace GlobalTheory.CompanionTheory.Ar.Plug
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.FinHolAtlas GlobalTheory.CompanionTheory.Ar.Plug.Disc
end GlobalTheory.CompanionTheory.Ar.Plug



-- Prove2me | Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:07.768805+00:00
-- url     : https://prove2.me/theorems/c60b9a76-e8ed-52ee-af66-dfcc753c4dcf
-- title:
--   Principal Identity Assembly
-- statement:
--   Definitions and structural lemmas for Principal Identity Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrincipalIdentityAssembly.lean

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
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
namespace GlobalTheory.CompanionTheory.EisCore
section Abstract
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
end Abstract
section ModPow
variable {k : Type} [Field k] [NumberField k]
end ModPow
section Fam
variable {G : Type} [Group G] [TopologicalSpace G] {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
end Fam
end GlobalTheory.CompanionTheory.EisCore



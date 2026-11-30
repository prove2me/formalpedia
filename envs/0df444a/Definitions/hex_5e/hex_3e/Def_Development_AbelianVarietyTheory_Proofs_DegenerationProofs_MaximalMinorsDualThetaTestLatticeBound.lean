-- Prove2me | Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MaximalMinorsDualThetaTestLatticeBound
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MaximalMinorsDualThetaTestLatticeBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:13:27.13106+00:00
-- url     : https://prove2.me/theorems/5e3ee41b-0d15-59f8-b0c0-57294aca04b4
-- title:
--   Maximal Minors Dual Theta Test Lattice Bound
-- statement:
--   Definitions and structural lemmas for Maximal Minors Dual Theta Test Lattice Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/MaximalMinorsDualThetaTestLatticeBound.lean

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
namespace GlobalTheory.ZH
namespace MinorTest
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p}
end MinorTest
end GlobalTheory.ZH



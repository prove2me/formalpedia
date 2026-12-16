-- Prove2me | Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:05:48.410677+00:00
-- url     : https://prove2.me/theorems/a7982837-ef06-5c04-a386-ef118a78a046
-- title:
--   Lattice Completion Eq Lattice Vector Add Nsmul
-- statement:
--   Definitions and structural lemmas for Lattice Completion Eq Lattice Vector Add Nsmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionEqLatticeVectorAddNsmul.lean

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LKGeo.LaHatMod
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.LKGeo.LaHatMod
namespace GlobalTheory.LKGeo
end GlobalTheory.LKGeo



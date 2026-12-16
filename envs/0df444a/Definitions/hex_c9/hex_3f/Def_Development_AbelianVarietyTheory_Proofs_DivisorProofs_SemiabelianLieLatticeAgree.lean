-- Prove2me | Definitions.hex_c9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLieLatticeAgree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLieLatticeAgree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:16:03.007691+00:00
-- url     : https://prove2.me/theorems/c93f3a3a-e3a7-5381-9335-b14b9567ee68
-- title:
--   Semiabelian Lie Lattice Agree
-- statement:
--   Definitions and structural lemmas for Semiabelian Lie Lattice Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianLieLatticeAgree.lean

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_ce.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleAwayFromPEqZeroOfDivisibleCoprimeStatement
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
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LKGeo.ModZero
end GlobalTheory.LKGeo.ModZero



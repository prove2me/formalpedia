-- Prove2me | Definitions.hex_1c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieMultiplicitySquareZeroLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieMultiplicitySquareZeroLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:41:29.184736+00:00
-- url     : https://prove2.me/theorems/1c34d486-9bbd-596c-8ad4-196191838a1d
-- title:
--   Harris Taylor Lie Multiplicity Square Zero Lift
-- statement:
--   Definitions and structural lemmas for Harris Taylor Lie Multiplicity Square Zero Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieMultiplicitySquareZeroLift.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
namespace GlobalTheory.HTLiftLie
end GlobalTheory.HTLiftLie



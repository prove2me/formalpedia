-- Prove2me | Definitions.hex_2d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionMapOfThetaMatching
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionMapOfThetaMatching
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:03:31.622839+00:00
-- url     : https://prove2.me/theorems/2d4d2a8a-0b82-58d7-bb50-0fed2365e949
-- title:
--   Exists Torsion Map Of Theta Matching
-- statement:
--   Definitions and structural lemmas for Exists Torsion Map Of Theta Matching, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorsionMapOfThetaMatching.lean

import Mathlib
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.Ex.AbPartIso
noncomputable section
namespace GlobalTheory.Ex.TorsMatch
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ} (mt : Match N N' n)
end GlobalTheory.Ex.TorsMatch
end



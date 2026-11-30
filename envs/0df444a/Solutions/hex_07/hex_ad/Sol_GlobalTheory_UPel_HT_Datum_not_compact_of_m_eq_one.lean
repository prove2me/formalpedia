-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.not_compact_of_m_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:14:42.824251+00:00
-- url     : https://prove2.me/submissions/7822f101-10b6-484c-9d39-1b75290df32e

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
attribute [instance] Datum.fld Datum.nf Datum.cm Datum.rng Datum.alg _root_.GlobalTheory.UPel.HT.Datum.acg Datum.modO
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (D : Datum p) (hm : D.m = 1) (hn : 2 ≤ D.n)
    (ha : Module.finrank ℚ D.F ≤ 2 * D.a) : ¬ D.Compact := by
  rintro (h | ⟨-, h⟩) <;> omega
end Datum
end GlobalTheory.UPel.HT

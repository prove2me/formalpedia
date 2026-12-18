-- Prove2me | solution 1 for GlobalTheory.T.exists_p_divisible_group_torsion_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:34:46.503933+00:00
-- url     : https://prove2.me/submissions/9e3db577-1163-4303-92c7-0abc7dcb6a4f

import Mathlib
import Definitions.hex_39.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivisibleGroupTorsionTower
import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_43.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivisibleGroupTorsionTowerStatement
import Theorems.hex_d6.hex_60.Thm_GlobalTheory_GroupBplus_Closed_exists_torsionTower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (t : SAB H (Sp k)) (p : ℕ) [Fact p.Prime], IsProper t.G.hom → ∃ GG : PDivGroup p k, Nonempty (GG.TorsionTower t.G) := by
  first | exact @GlobalTheory.GroupBplus.Closed.exists_torsionTower | exact GlobalTheory.GroupBplus.Closed.exists_torsionTower | (intros; apply GlobalTheory.GroupBplus.Closed.exists_torsionTower <;> assumption)
end _root_.GlobalTheory.T

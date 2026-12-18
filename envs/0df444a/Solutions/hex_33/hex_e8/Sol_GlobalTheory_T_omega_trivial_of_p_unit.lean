-- Prove2me | solution 1 for GlobalTheory.T.omega_trivial_of_p_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:09:06.435174+00:00
-- url     : https://prove2.me/submissions/17221ae1-4acf-44e0-92cd-f6b1d894fa57

import Mathlib
import Definitions.hex_bc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaTrivialOfPUnit
import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_cc.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaTrivialOfPUnitStatement
import Theorems.hex_f0.hex_80.Thm_GlobalTheory_GroupBplus_Closed_isOmega_zero_of_isUnit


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
theorem _root_.solution : ∀ {O : Type} [CommRing O] {p : ℕ} [Fact p.Prime] {A : Over (Sp O)} [GrpObj A] {G : PDivGroup p O} (θ : TorsionMap A G), IsUnit (p : O) → Subsingleton G.omega ∧ θ.IsOmega 0 := by
  first | exact @GlobalTheory.GroupBplus.Closed.isOmega_zero_of_isUnit | exact GlobalTheory.GroupBplus.Closed.isOmega_zero_of_isUnit | (intros; apply GlobalTheory.GroupBplus.Closed.isOmega_zero_of_isUnit <;> assumption)
end _root_.GlobalTheory.T

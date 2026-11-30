-- Prove2me | solution 1 for GlobalTheory.T.exists_degenerationValues_of_rescaled_twisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:09:14.24386+00:00
-- url     : https://prove2.me/submissions/099adb15-0c6e-4445-9310-f0812cbc476d

import Mathlib
import Definitions.hex_34.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfRescaledTwisted
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_31.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOfRescaledTwistedStatement
import Theorems.hex_c0.hex_89.Thm_GlobalTheory_RescaleValues_exists_numOf_rescale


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
open GlobalTheory.ModelData
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F] (N : NumD F) (ν : NumOf D F N) (k : ℕ) (β : N.Form k) (u : Fˣ) (q : D.X → (FractionRing R)ˣ), (∀ y, algebraMap (FractionRing R) F (q (ν.eX y)) = ((u ^ (β.be y y / 2) : Fˣ) : F)) → ∃ ν' : NumOf (TauTwist.rescale D q) F (N.twist β u), (∀ y : N.X, ν'.eX y = ν.eX y) ∧ ∀ x : N.A, ν'.eA x = ν.eA x := by
  first | exact @GlobalTheory.RescaleValues.exists_numOf_rescale | exact GlobalTheory.RescaleValues.exists_numOf_rescale | (intros; apply GlobalTheory.RescaleValues.exists_numOf_rescale <;> assumption)
end _root_.GlobalTheory.T

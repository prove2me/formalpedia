-- Prove2me | solution 1 for GlobalTheory.AlphaPair.DegenDir.mult_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:48:06.265463+00:00
-- url     : https://prove2.me/submissions/cbe94ed5-962d-436e-b0b8-0b2a12fe9717

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_AlphaPair_DegenDir_formalAdd_mem
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_50.hex_4d.Thm_GlobalTheory_AlphaPair_IsAlpha_zero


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ}
namespace GlobalTheory.AlphaPair.DegenDir
theorem _root_.solution {F : Fin d → PS R 2 d} (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0) {I : Ideal A}
    (hI : ∀ x ∈ I, IsNilpotent x) {a : Fin d → A} (ha : ∀ j, a j ∈ I) (i : ℕ) : ∀ j, mult F a i j ∈ I := by
  induction i with
  | zero => exact fun _ => I.zero_mem
  | succ i ih => exact formalAdd_mem hF hI ih ha
end GlobalTheory.AlphaPair.DegenDir

-- Prove2me | solution 1 for GlobalTheory.TauTwist.IsScalarForm.refine_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:52.068265+00:00
-- url     : https://prove2.me/submissions/e1bf06ee-a2e3-4345-93f7-f9264e78747f

import Mathlib
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_38.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsHomDivMulRefine
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Theorems.hex_8f.hex_78.Thm_GlobalTheory_TauTwist_IsScalarForm_neg_right
import Theorems.hex_84.hex_f6.Thm_GlobalTheory_TauTwist_IsScalarForm_neg_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable (O : Type) [CommRing O] [StarRing O] {X : Type} [AddCommGroup X] [Module O X] {U U' : Type} [CommGroup U]
  [CommGroup U']
variable {O}
open GlobalTheory.TauTwist.IsScalarForm
variable {t s : X → X → U} (ht : IsScalarForm O t)
include ht
namespace GlobalTheory.TauTwist.IsScalarForm
theorem _root_.solution (w : O) (a : X) : t (-a) (w • -a) = t a (w • a) := by
  rw [smul_neg, ht.neg_left, ht.neg_right, inv_inv]
end GlobalTheory.TauTwist.IsScalarForm

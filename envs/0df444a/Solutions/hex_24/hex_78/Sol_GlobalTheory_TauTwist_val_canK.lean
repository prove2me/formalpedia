-- Prove2me | solution 1 for GlobalTheory.TauTwist.val_canK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:59:47.347074+00:00
-- url     : https://prove2.me/submissions/5411ffbc-3ca2-49d6-af13-5273d3c4ba45

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Theorems.hex_a0.hex_73.Thm_GlobalTheory_TauTwist_val_canGen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {n : ℕ} (hc : ∀ y, D.c y ^ n = 1)
include hc
namespace GlobalTheory.TauTwist
theorem _root_.solution (y y' : D.X) {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J} (hJ : Good D.P.L z J) :
    val (canK hc y y') κ.left z J = cubN (th D z J) n 1 (cP D T y) (cP D T y') ^ n := by
  refine (val_pull hJ _ _ _).trans ?_
  rw [← Over.comp_left, comp_toUnit]
  exact val_canGen hc y y' T hJ
end GlobalTheory.TauTwist

-- Prove2me | solution 1 for GlobalTheory.TauTwist.val_tau_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:21:55.671832+00:00
-- url     : https://prove2.me/submissions/8aa29167-d094-45d5-adf0-b86f133967b1

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Theorems.hex_eb.hex_91.Thm_GlobalTheory_TauTwist_val_tau_add
import Theorems.hex_e0.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_nsmul
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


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
variable {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J)
include hJ
variable (hB : D.TauBimult)
include hB
namespace GlobalTheory.TauTwist
theorem _root_.solution (k : ℕ) (a b : D.X) :
    val (D.tau (k • a) b) κ.left z J * cubN (th D z J) k 1 (cP D T a) (cP D T b) = val (D.tau a b) κ.left z J ^ k := by
  have C : IsCub (th D (T := T) z J) := isCub_cubV D.cub hJ
  induction k with
  | zero =>
    have e := val_tau_add κ hJ hB 0 0 b
    rw [add_zero, cPoint_zero, C.face, _root_.mul_one] at e
    rw [zero_nsmul, pow_zero, mul_eq_left.1 e.symm]
    exact _root_.mul_one _
  | succ k ih =>
    have e := val_tau_add κ hJ hB (k • a) a b
    rw [cPoint_nsmul] at e
    rw [succ_nsmul, cubN, Finset.prod_range_succ, mul_comm (∏ _ ∈ _, _), ← _root_.mul_assoc, _root_.one_mul, e, pow_succ,
      ← ih, cubN, mul_right_comm]
end GlobalTheory.TauTwist

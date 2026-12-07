-- Prove2me | solution 1 for GlobalTheory.T.exists_generic_frame_liesOver_of_y_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:37.344164+00:00
-- url     : https://prove2.me/submissions/a5150f3f-70f4-4174-9575-9bf0bd045bc8

import Mathlib
import Definitions.hex_d5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAdicSumAtImageOfZeroPair
import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_10.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAdicSumAtImageOfZeroPairStatement
import Theorems.hex_a1.hex_32.Thm_GlobalTheory_Poinc_Tors_ValPair_liesOver_of_qkToAkU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (I : Ideal R), AdmBase R I → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (U : Unif I D A G) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (w₀ : W0 U.toUnifPre), w₀.IsGen → ∀ (k : ℕ), 1 ≤ k → ∀ (p : QkPt D.toPre F k) (x : TFK (R := R) F ⟶ A.A), p.y = 0 → QkToAkU U.toUnifPre F k p x → ∃ (w : Frm D.toPre F 1 p.g.b) (fr : FrAt x), w.IsGen ∧ fr.IsGen ∧ GlobalTheory.Poinc.Tors.LiesOver U.toUnifPre w₀ p.g w x fr := by
  first | exact @GlobalTheory.Poinc.Tors.ValPair.liesOver_of_qkToAkU | exact GlobalTheory.Poinc.Tors.ValPair.liesOver_of_qkToAkU | (intros; apply GlobalTheory.Poinc.Tors.ValPair.liesOver_of_qkToAkU <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:05:25.668587+00:00
-- url     : https://prove2.me/theorems/e405b2ff-6b96-4f0d-98fb-e466aea344ca
-- title:
--   Theta1
-- statement:
--   Definitions and structural lemmas for Theta1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ExtensionDescent/Theta1.lean

import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.Out.InhVV
open Semi Inh
variable (S : Scheme.{0}) (T : Over S)
def rig1 : LB.Gen ((zeroPolAV S).L.pull (eSec (zeroPolAV S).A)) := ⟨fun _ => 1⟩
def one1 (x : T ⟶ (zeroPolAV S).A) (k : ℤ) :
    LB.Gen (LB.LinComb (zeroPolAV S).L (Y := T.left) (K := Fin 1) (fun _ => x.left) (fun _ => k)) :=
  ⟨fun _ => 1⟩
example : IsTorsFrame (zeroPolAV S) (rig1 S) 3 (1 : T ⟶ (zeroPolAV S).A) (one1 S T 1 1) := by
  refine ⟨one_pow _, ?_, ⟨fun _ => 1⟩, ?_, ?_, ?_⟩
  · intro i j
    erw [linComb_triv_g, _root_.one_mul]; dsimp only [one1]; repeat erw [map_one]
  · intro i j
    erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
  · intro j j' _ _ _
    dsimp only [LB.pullGen, LB.mulGen, LB.invGen, rigPow, rig1]
    ((repeat (first | erw [map_one] | erw [one_zpow] | erw [one_pow] | erw [inv_one] | erw [_root_.mul_one] | erw [_root_.one_mul])))
  · intro j j' _ _ _
    dsimp only [LB.pullGen, LB.mulGen, rigT, powFrame, rig1, one1]
    ((repeat (first | erw [map_one] | erw [one_zpow] | erw [one_pow] | erw [inv_one] | erw [_root_.mul_one] | erw [_root_.one_mul])))
def theta1 (k : ℤ) : ThetaGrp (zeroPolAV S).A (zeroPolAV S).L k T where
  pt := 1
  φ := ⟨fun _ => 1⟩
  isGen := by
    intro i j
    erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
example (k : ℤ) : IsThetaFrame (zeroPolAV S) (rig1 S) k (theta1 S T k) ⟨fun _ => 1⟩ := by
  refine ⟨?_, ?_⟩
  · intro i j
    erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
  · intro j j' _ _ _
    dsimp only [LB.pullGen, LB.mulGen, rigT, rig1]
    erw [show (theta1 S T k).φ.s = fun _ => 1 from rfl]
    ((repeat (first | erw [map_one] | erw [one_zpow] | erw [one_pow] | erw [inv_one] | erw [_root_.mul_one] | erw [_root_.one_mul])))
example (a : ℤ) : (fun _ => 1) ∈ SecM (zeroPolAV S).A (zeroPolAV S).L a T := by
  intro i j
  erw [linComb_triv_g]; simp only [Units.val_one]; ((repeat (first | erw [map_one] | erw [one_zpow] | erw [one_pow] | erw [inv_one] | erw [_root_.mul_one] | erw [_root_.one_mul]))); rfl
def oneSec (a : ℤ) (T : Over S) : LB.Sec (LPow (zeroPolAV S).A (zeroPolAV S).L a T) :=
  ⟨fun _ => 1, by intro i j; erw [linComb_triv_g]; simp only [Units.val_one]; ((repeat (first | erw [map_one] | erw [one_zpow] | erw [one_pow] | erw [inv_one] | erw [_root_.mul_one] | erw [_root_.one_mul]))); rfl⟩
example (N m : ℕ) : (oneSec S (N : ℤ) T).f ∈ VVsub (zeroPolAV S) N m T := by
  refine Submodule.subset_span ⟨(oneSec S N T).compat, ?_⟩
  intro p
  refine ⟨⊤, trivial, oneSec S N _, ?_, ?_⟩
  · intro j
    simp only [SecM.toSec, oneSec]
    (repeat erw [map_one])
  · refine ⟨1, fun _ => 1, fun _ => oneSec S N _, fun _ => ?_, ?_⟩
    · refine ⟨oneSec S 1 _, oneSec S N _, ⟨fun _ => 1⟩, theta1 S _ N, ?_, ?_, ?_⟩
      · intro i j
        erw [linComb_triv_g, _root_.one_mul]; repeat erw [map_one]
      · intro j
        simp only [oneSec, Units.val_one]
        (repeat erw [map_one]); (try erw [_root_.one_mul])
      · intro j
        simp only [oneSec, Units.val_one]
        (repeat erw [map_one]); (try erw [_root_.one_mul])
    · intro j
      dsimp only [oneSec]
      simp only [liftFun, map_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
        _root_.mul_one]
example : de (zeroPolAV S) T := 0
end ReciprocityTheory.ChartRestriction.G.Out.InhVV



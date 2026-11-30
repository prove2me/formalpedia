-- Prove2me | solution 1 for GlobalTheory.KerPow.locGen_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:25:44.491667+00:00
-- url     : https://prove2.me/submissions/5ea29bbc-d251-4105-af58-c56090a54d9c

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_49.hex_fb.Thm_GlobalTheory_KerPow_locGen_of_trivial
import Theorems.hex_05.hex_0e.Thm_GlobalTheory_KerPow_translPt_one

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KerPow
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.KerPow
theorem _root_.solution {L : LB A.left} (hL : L.IsLB) {T : Over S}
    (sq : ∀ x y : T ⟶ A, LocGen L (K := Fin 4) (fst T A).left
      ![(translPt A (x * y)).left, (snd T A).left, (translPt A x).left, (translPt A y).left] ![1, 1, -1, -1])
    (x : T ⟶ A) (N : ℕ) :
    LocGen L (K := Fin 3) (fst T A).left ![(translPt A (x ^ N)).left, (snd T A).left, (translPt A x).left]
      ![-1, 1 - (N : ℤ), (N : ℤ)] := by
  induction N with
  | zero =>
    refine locGen_of_trivial hL fun U _ h => ?_
    rw [pow_zero, translPt_one, Fin.prod_univ_three]
    simp
  | succ n ih =>
    refine ih.comb hL (sq (x ^ n) x) fun U _ h => ?_
    rw [pow_succ x n, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_four]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    simp
    module
end GlobalTheory.KerPow

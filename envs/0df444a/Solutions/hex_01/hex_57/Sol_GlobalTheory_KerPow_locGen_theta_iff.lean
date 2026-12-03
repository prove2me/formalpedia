-- Prove2me | solution 1 for GlobalTheory.KerPow.locGen_theta_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T06:50:45.786047+00:00
-- url     : https://prove2.me/submissions/cb82c810-7260-4fd7-9a6d-d808e6f85926

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_49.hex_fb.Thm_GlobalTheory_KerPow_locGen_of_trivial
import Theorems.hex_05.hex_0e.Thm_GlobalTheory_KerPow_translPt_one
import Theorems.hex_43.hex_d5.Thm_GlobalTheory_KerPow_locGen_pow
import Theorems.hex_a3.hex_b5.Thm_GlobalTheory_KerPow_eq_one_of_locGen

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
theorem _root_.solution {L : LB A.left} (hL : L.IsLB) (hK : KTriv A L) {T : Over S}
    (sq : ∀ x y : T ⟶ A, LocGen L (K := Fin 4) (fst T A).left
      ![(translPt A (x * y)).left, (snd T A).left, (translPt A x).left, (translPt A y).left] ![1, 1, -1, -1])
    (x : T ⟶ A) (N : ℕ) :
    LocGen L (K := Fin 2) (fst T A).left ![(snd T A).left, (translPt A x).left] ![(N : ℤ), -(N : ℤ)] ↔ x ^ N = 1 := by
  have triv : LocGen L (K := Fin 0) (fst T A).left ![] ![] := locGen_of_trivial hL fun U _ h => by simp
  have P := triv.comb hL (locGen_pow hL sq x N)
    (φ'' := ![(translPt A (x ^ N)).left, (snd T A).left, (translPt A x).left]) (ε'' := ![1, (N : ℤ) - 1, -(N : ℤ)])
    fun U _ h => by
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
      simp
      module
  constructor
  · intro H
    refine eq_one_of_locGen hK _ (P.comb hL H fun U _ h => ?_)
    rw [Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    simp
    module
  · intro H
    refine P.comb hL triv fun U _ h => ?_
    rw [H, translPt_one, Fin.prod_univ_three, Fin.prod_univ_two]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    simp
    module
end GlobalTheory.KerPow

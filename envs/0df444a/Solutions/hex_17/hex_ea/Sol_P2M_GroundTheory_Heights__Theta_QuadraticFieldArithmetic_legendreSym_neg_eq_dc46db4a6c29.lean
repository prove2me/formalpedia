-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_legendreSym_neg_eq_dc46db4a6c29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:43:14.036137+00:00
-- url     : https://prove2.me/submissions/43a59eaa-6a5d-4fa8-9d82-b291c68b3f5b

import Mathlib
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Definitions.hex_04.hex_ba.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmStatements
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
open NumberField Module Polynomial
namespace GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
theorem _root_.solution {p d : ℕ} [Fact p.Prime] [Fact d.Prime] (hp2 : p ≠ 2) (hd4 : d % 4 = 3) :
    legendreSym p (-(d : ℤ)) = legendreSym d p := by
  have hd2 : d ≠ 2 := by omega
  rw [neg_eq_neg_one_mul, legendreSym.mul p (-1) d, legendreSym.at_neg_one hp2,
    legendreSym.quadratic_reciprocity' hd2 hp2]
  have hpo : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  have hd' : (d / 2) % 2 = 1 := by omega
  rcases Nat.odd_mod_four_iff.mp hpo with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h]
    have he : Even (d / 2 * (p / 2)) := by
      rw [Nat.even_mul]; right; rw [Nat.even_iff]; omega
    rw [he.neg_one_pow]; ring
  · rw [ZMod.χ₄_nat_three_mod_four h]
    have ho : Odd (d / 2 * (p / 2)) := by
      rw [Nat.odd_mul, Nat.odd_iff, Nat.odd_iff]; omega
    rw [ho.neg_one_pow]; ring
end GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic

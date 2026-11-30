-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.glAct_pow_eq_factorial_divPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:20:07.459908+00:00
-- url     : https://prove2.me/submissions/851eceaa-acf3-49b3-9ebd-41d5747501f5

import Definitions.hex_23.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerSumSucc
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Theorems.hex_e3.hex_44.Thm_Formalism_MainNotions_G_GLWeightTheory_glAct_comp_divPow
import Theorems.hex_b2.hex_92.Thm_P2M_Formalism_MainNotions_G_GLWeightTheory_divPow_zero__1059b23e90ae

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (LL : Letters ι) (S : Set ι) (a b : Fin n) (hab : a ≠ b) (k : ℕ) :
    (glAct R LL S a b : Module.End R (MvPolynomial (ι × Fin n) R)) ^ k = k.factorial • divPow R LL S a b k := by
  induction k with
  | zero => rw [pow_zero, divPow_zero', Nat.factorial_zero, one_smul]; rfl
  | succ k ih =>
    rw [pow_succ', ih, Module.End.mul_eq_comp, LinearMap.comp_smul, glAct_comp_divPow LL S a b hab k,
      smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    ring
end Formalism.MainNotions.G.GLWeightTheory

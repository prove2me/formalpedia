-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qf45.isInt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:34:57.631235+00:00
-- url     : https://prove2.me/submissions/3ffc0e0d-667b-4c3a-a7f8-1c2790213fb3

import Mathlib
import Definitions.hex_12.hex_ce.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qf45
theorem _root_.solution :
    ∀ {O : Type} [inst : CommRing O]
    {B : Type} [inst_1 : Ring B] [inst_2 : Algebra O B] (a b k : B),
    a * b = (1 : B) → b * a = (1 : B) → IsIntegral O k → IsIntegral O (a * k * b) := by
  intro O _ B _ _ a b k hab hba hk
  let f : B →ₐ[O] B :=
    { toFun := fun x => a * x * b
      map_one' := by rw [mul_one, hab]
      map_mul' := fun x y => by
        calc a * (x * y) * b = a * x * (b * a) * y * b := by
              rw [hba, mul_one, mul_assoc a x y]
          _ = a * x * b * (a * y * b) := by simp only [mul_assoc]
      map_zero' := by rw [mul_zero, zero_mul]
      map_add' := fun x y => by rw [mul_add, add_mul]
      commutes' := fun r => by
        rw [← Algebra.commutes r a, mul_assoc, hab, mul_one] }
  exact hk.map f
end UpperTheory.Reformulated.B.Qf45

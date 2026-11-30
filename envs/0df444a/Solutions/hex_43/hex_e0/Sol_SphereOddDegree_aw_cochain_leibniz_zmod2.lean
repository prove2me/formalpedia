-- Prove2me | solution 1 for SphereOddDegree.aw_cochain_leibniz_zmod2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:49:06.481485+00:00
-- url     : https://prove2.me/submissions/83913409-f023-4ac5-87bd-def02e553613

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_b3.hex_62.Thm_SphereOddDegree_cochainCoboundary_eval
import Theorems.hex_9b.hex_42.Thm_SphereOddDegree_cochainCast_eval_awCastSimplex
import Theorems.hex_80.hex_34.Thm_SphereOddDegree_cochainCast_eval_right
import Theorems.hex_d4.hex_d6.Thm_SphereOddDegree_frontSimplex_faceSimplex_of_le
import Theorems.hex_86.hex_87.Thm_SphereOddDegree_backSimplex_faceSimplex_of_le
import Theorems.hex_6b.hex_85.Thm_SphereOddDegree_frontSimplex_faceSimplex_endpoint
import Theorems.hex_2c.hex_f8.Thm_SphereOddDegree_backSimplex_faceSimplex_endpoint
import Theorems.hex_7d.hex_79.Thm_SphereOddDegree_sum_split_char2
import Theorems.hex_ea.hex_ef.Thm_SphereOddDegree_neg_one_pow_zmod2
import Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ
import Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ
import Theorems.hex_51.hex_92.Thm_SphereOddDegree_AlexanderWhitney_backSimplex_faceSimplex_of_gt
import Theorems.hex_58.hex_d2.Thm_SphereOddDegree_AlexanderWhitney_frontSimplex_faceSimplex_of_gt
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_6f.hex_56.Thm_SphereOddDegree_cochain_ext
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainEval_add



set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {X : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) X p) (ψ : singularCochainGroup (ZMod 2) X q) :
    cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ ψ)
      = cochainCast (aw_degree_left_succ p q)
          (cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p φ) ψ)
        + cochainCast (aw_degree_right_succ p q)
            (cochainCup p (q + 1) φ (cochainCoboundary (ZMod 2) X q ψ)) := by
  apply cochain_ext
  intro σ
  rw [cochainEval_add]
  rw [show cochainEval (p + q + 1)
        (cochainCoboundary (ZMod 2) X (p + q) (cochainCup p q φ ψ)) σ
      = ∑ k : Fin (p + q + 2),
          cochainEval p φ (frontSimplex X p q (faceSimplex X (p + q) k σ))
            * cochainEval q ψ (backSimplex X p q (faceSimplex X (p + q) k σ)) from ?_]
  · rw [show cochainEval (p + q + 1) (cochainCast (aw_degree_left_succ p q)
            (cochainCup (p + 1) q (cochainCoboundary (ZMod 2) X p φ) ψ)) σ
        = ∑ i : Fin (p + 2),
            cochainEval p φ (faceSimplex X p i (frontSimplex X (p + 1) q (awCastSimplex X p q σ)))
              * cochainEval q ψ (backSimplex X (p + 1) q (awCastSimplex X p q σ)) from ?_]
    · rw [show cochainEval (p + q + 1) (cochainCast (aw_degree_right_succ p q)
              (cochainCup p (q + 1) φ (cochainCoboundary (ZMod 2) X q ψ))) σ
          = ∑ j : Fin (q + 2),
              cochainEval p φ (frontSimplex X p (q + 1) σ)
                * cochainEval q ψ (faceSimplex X q j (backSimplex X p (q + 1) σ)) from ?_]
      · apply sum_split_char2 (by decide)
        · intro k hk
          rw [frontSimplex_faceSimplex_of_le X p q k hk, backSimplex_faceSimplex_of_le X p q k hk]
        · intro k hk
          rw [frontSimplex_faceSimplex_of_gt X p q k hk, backSimplex_faceSimplex_of_gt X p q k hk]
        · rw [frontSimplex_faceSimplex_endpoint X p q, backSimplex_faceSimplex_endpoint X p q]
      · rw [cochainCast_eval_right, cochainCup_eval, cochainCoboundary_eval, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; rw [neg_one_pow_zmod2, one_mul]
    · rw [cochainCast_eval_awCastSimplex, cochainCup_eval, cochainCoboundary_eval, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [neg_one_pow_zmod2, one_mul]
  · rw [cochainCoboundary_eval]
    apply Finset.sum_congr rfl; intro k _; rw [neg_one_pow_zmod2, one_mul, cochainCup_eval]
end SphereOddDegree

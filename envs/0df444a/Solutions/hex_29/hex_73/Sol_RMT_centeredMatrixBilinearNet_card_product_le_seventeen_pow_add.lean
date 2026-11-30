-- Prove2me | solution 1 for RMT.centeredMatrixBilinearNet_card_product_le_seventeen_pow_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:38.323762+00:00
-- url     : https://prove2.me/submissions/9b7ae47f-cbf6-4f58-84ae-aba8ec57fed8

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_38.hex_a7.Thm_RMT_centeredMatrixBilinearNet_domain_card_le_seventeen_pow
import Theorems.hex_00.hex_d5.Thm_RMT_centeredMatrixBilinearNet_codomain_card_le_seventeen_pow

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN_domain :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))))
    (hN_codomain :
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m)))) :
    (((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ)) ≤ 17 ^ (m + n) := by
  have hdomain :=
    centeredMatrixBilinearNet_domain_card_le_seventeen_pow hn N hN_domain
  have hcodomain :=
    centeredMatrixBilinearNet_codomain_card_le_seventeen_pow hm N hN_codomain
  calc
    (((N.domainNet.card * N.codomainNet.card : ℕ) : ℝ))
        = (N.domainNet.card : ℝ) * (N.codomainNet.card : ℝ) := by norm_num
    _ ≤ 17 ^ n * 17 ^ m := by
          exact mul_le_mul hdomain hcodomain (Nat.cast_nonneg _)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 17) n)
    _ = 17 ^ (m + n) := by
          rw [pow_add]
          ring
end RMT

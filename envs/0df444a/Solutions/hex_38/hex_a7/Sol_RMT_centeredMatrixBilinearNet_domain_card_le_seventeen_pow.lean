-- Prove2me | solution 1 for RMT.centeredMatrixBilinearNet_domain_card_le_seventeen_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:31:10.145914+00:00
-- url     : https://prove2.me/submissions/85dbd63d-de2b-4b8c-b8cb-d671ad6e74ed

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_06.hex_c0.Thm_RMT_finset_card_le_seventeen_pow_of_card_le_euclideanBall_coveringNumber

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} (hn : 0 < n)
    (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n)))) :
    (N.domainNet.card : ℝ) ≤ 17 ^ n :=
  finset_card_le_seventeen_pow_of_card_le_euclideanBall_coveringNumber hn hN
end RMT

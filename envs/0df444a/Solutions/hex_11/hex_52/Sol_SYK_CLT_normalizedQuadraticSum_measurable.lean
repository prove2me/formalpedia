-- Prove2me | solution 1 for SYK.CLT.normalizedQuadraticSum_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:37.866207+00:00
-- url     : https://prove2.me/submissions/a54ca148-6d61-4dc3-a0ec-397b0ce41e8a

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
attribute [local fun_prop] SYK.CLT.centeredGaussianSquare_measurable

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution (N q : ℕ) :
    Measurable (normalizedQuadraticSum N q) := by
  unfold normalizedQuadraticSum
  fun_prop
end SYK.CLT

-- Prove2me | solution 1 for SYK.CLT.Setting.sum_integral_Y_mul_sq_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:44:01.482963+00:00
-- url     : https://prove2.me/submissions/3aacc157-c290-4128-9609-8ef95e580d4a

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Theorems.hex_16.hex_99.Thm_SYK_CLT_Setting_meanZ_hasDerivAt
public import Theorems.hex_ad.hex_54.Thm_SYK_CLT_Setting_sum_integral_Z_mul_sq_sub_one
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    (∑ I : InteractionIndex (S.N n) q,
      ∫ g : InteractionIndex (S.N n) q → ℝ,
        S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
          ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
      β * deriv (fun b => Real.log (S.meanZ b n)) β := by
  have hdiv (g : InteractionIndex (S.N n) q → ℝ) (I : InteractionIndex (S.N n) q) :
      S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1) =
        (S.Z β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)) / S.meanZ β n := by
    unfold Setting.Y
    ring
  simp_rw [hdiv, integral_div]
  rw [← Finset.sum_div, S.sum_integral_Z_mul_sq_sub_one]
  have hlog := (S.meanZ_hasDerivAt β n).log (S.partition_moments β n).2.2.ne'
  rw [hlog.deriv, (S.meanZ_hasDerivAt β n).deriv]
  ring
end Setting
end SYK.CLT

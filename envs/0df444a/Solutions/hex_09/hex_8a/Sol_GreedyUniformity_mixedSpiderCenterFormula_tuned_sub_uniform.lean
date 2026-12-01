-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderCenterFormula_tuned_sub_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:09:44.442356+00:00
-- url     : https://prove2.me/submissions/a3823821-5bf6-4c87-af33-02226b2e7334

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Theorems.hex_5c.hex_73.Thm_GreedyUniformity_mixedSpiderUniformMass_eq
public import Theorems.hex_1f.hex_e6.Thm_GreedyUniformity_binomialAverageQ_const
public import Theorems.hex_1e.hex_e4.Thm_GreedyUniformity_binomialAverageQ_sub
public import Theorems.hex_ce.hex_e1.Thm_GreedyUniformity_binomialAverageQ_const_mul
public import Theorems.hex_24.hex_14.Thm_GreedyUniformity_binomialAverageQ_W_eq_zero
public import Theorems.hex_58.hex_47.Thm_GreedyUniformity_mixedSpiderCenterFormula_tuned_eq_average
public import Theorems.hex_2d.hex_26.Thm_GreedyUniformity_mixedSpider_nat_lt_two_pow


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    mixedSpiderCenterFormula k (mixedSpiderTunedL k) -
        mixedSpiderUniformMass k =
      binomialAverageQ k
        (fun j =>
          mixedSpiderW k j ^ 2 /
            (mixedSpiderA k ^ 2 *
              (mixedSpiderA k + mixedSpiderW k j))) := by
  rw [mixedSpiderUniformMass_eq,
    mixedSpiderCenterFormula_tuned_eq_average hk]
  have hconst :=
    binomialAverageQ_const k (1 / mixedSpiderA k)
  have hrewrite :
      binomialAverageQ k
          (fun j => 1 / (mixedSpiderA k + mixedSpiderW k j)) -
          1 / mixedSpiderA k =
        binomialAverageQ k
          (fun j =>
            1 / (mixedSpiderA k + mixedSpiderW k j) -
              1 / mixedSpiderA k) := by
    rw [binomialAverageQ_sub, hconst]
  rw [hrewrite]
  have hpoint :
      (fun j =>
        1 / (mixedSpiderA k + mixedSpiderW k j) -
          1 / mixedSpiderA k) =
      (fun j =>
        mixedSpiderW k j ^ 2 /
            (mixedSpiderA k ^ 2 *
              (mixedSpiderA k + mixedSpiderW k j)) -
          (1 / mixedSpiderA k ^ 2) * mixedSpiderW k j) := by
    funext j
    have hA : mixedSpiderA k ≠ 0 := by
      unfold mixedSpiderA
      positivity
    have hklt : (k : ℚ) < (2 ^ k : ℚ) := by
      exact_mod_cast mixedSpider_nat_lt_two_pow k
    have hjnonneg : 0 ≤ (j : ℚ) := by positivity
    have hAW : mixedSpiderA k + mixedSpiderW k j ≠ 0 := by
      unfold mixedSpiderA mixedSpiderW
      nlinarith
    field_simp [hA, hAW]
    ring
  rw [hpoint, binomialAverageQ_sub,
    binomialAverageQ_const_mul, binomialAverageQ_W_eq_zero hk]
  ring
end GreedyUniformity

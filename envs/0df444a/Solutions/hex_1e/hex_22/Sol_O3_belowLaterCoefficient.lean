-- Prove2me | solution 1 for O3.belowLaterCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:51:11.664255+00:00
-- url     : https://prove2.me/submissions/8910bc96-da9d-4069-99a2-566424d2272d

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Theorems.hex_d7.hex_1e.Thm_O3_belowWeightIncrement_eq_tau_mul
import Theorems.hex_5f.hex_87.Thm_O3_belowWeight_eq_one_sub_tau_mul_succ
import Theorems.hex_a3.hex_38.Thm_O3_belowTau_equation
import Theorems.hex_30.hex_7c.Thm_O3_belowTau_lt_one
import Theorems.hex_66.hex_50.Thm_O3_belowWeight_pos


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M lambda sigma : ℝ}
    (hM : 0 < M) (hlambda : 0 < lambda) (hsigma : 0 < sigma)
    {k : ℕ} (hk : 1 ≤ k) :
    M * (belowWeightIncrement M (belowTau M lambda sigma) k) ^ 2 /
        belowWeight M (belowTau M lambda sigma) (k + 1) =
      lambda * sigma * belowWeight M (belowTau M lambda sigma) k := by
  let tau := belowTau M lambda sigma
  have htau_lt : tau < 1 := belowTau_lt_one hM hlambda hsigma
  have htau_ne : tau ≠ 1 := ne_of_lt htau_lt
  have hApos : 0 < belowWeight M tau (k + 1) :=
    belowWeight_pos hM htau_lt (by omega)
  change M * (belowWeightIncrement M tau k) ^ 2 /
      belowWeight M tau (k + 1) =
    lambda * sigma * belowWeight M tau k
  rw [belowWeightIncrement_eq_tau_mul htau_ne hk]
  have hrec := belowWeight_eq_one_sub_tau_mul_succ
    (M := M) (tau := tau) htau_ne hk
  have heq : M * tau ^ 2 = lambda * sigma * (1 - tau) :=
    belowTau_equation hM hlambda hsigma
  calc
    M * (tau * belowWeight M tau (k + 1)) ^ 2 /
          belowWeight M tau (k + 1) =
        (M * tau ^ 2) * belowWeight M tau (k + 1) := by
          field_simp [hApos.ne']
    _ = (lambda * sigma * (1 - tau)) *
          belowWeight M tau (k + 1) := by rw [heq]
    _ = lambda * sigma * belowWeight M tau k := by rw [hrec]; ring
end O3

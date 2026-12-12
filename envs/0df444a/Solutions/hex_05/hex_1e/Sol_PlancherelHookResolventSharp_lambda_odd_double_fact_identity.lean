-- Prove2me | solution 1 for PlancherelHookResolventSharp.lambda_odd_double_fact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:11:42.886987+00:00
-- url     : https://prove2.me/submissions/a3d9f5a1-8628-4025-b2e3-655b65f2fec4

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96
import Theorems.hex_ab.hex_ec.Thm_PlancherelHookResolventSharp_even_fact_eq_pow2_mul_fact_mul_odf
import Theorems.hex_89.hex_c7.Thm_PlancherelHookResolventSharp_pow4_eq_pow2_mul_pow2

open PlancherelHookResolventSharp

theorem solution (k : Nat) :
    (fact (2 * k) * fact (2 * k + 1)) * (k + 1) =
    (4 ^ k) * fact k * fact (k + 1) * oddDoubleFact k * oddDoubleFact (k + 1) := by
  have h0 := even_fact_eq_pow2_mul_fact_mul_odf k
  have h1 : fact (2 * k + 1) = (2 * k + 1) * fact (2 * k) := rfl
  have h2 : oddDoubleFact (k + 1) = (2 * k + 1) * oddDoubleFact k := rfl
  have h4 := pow4_eq_pow2_mul_pow2 k
  have hfk1 : fact (k + 1) = (k + 1) * fact k := rfl
  rw [h1, h0, h2, h4, hfk1]
  ac_rfl

-- Prove2me | solution 1 for ReputationExit.repeated_value_series
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:58:13.676752+00:00
-- url     : https://prove2.me/submissions/4633e286-8a56-428e-9ec8-6b9101ce2807

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false



namespace ReputationExit.RVSAux

open Set

theorem series_main {R Y : Type*} (E : Env R Y) (δ : ℝ) (r : R) (c : E.C)
    (hδ : 0 ≤ δ) (hs : 0 ≤ E.surv r c) (hlt : δ * E.surv r c < 1) :
    HasSum (fun t : ℕ => δ ^ t * E.surv r c ^ t * E.pay r c) (E.repeatedValue δ r c) ∧
    ∑' t : ℕ, δ ^ t * E.surv r c ^ t * E.pay r c = E.repeatedValue δ r c := by
  have hg : HasSum (fun t : ℕ => (δ * E.surv r c) ^ t) (1 - δ * E.surv r c)⁻¹ :=
    hasSum_geometric_of_lt_one (mul_nonneg hδ hs) hlt
  have h : HasSum (fun t : ℕ => δ ^ t * E.surv r c ^ t * E.pay r c) (E.repeatedValue δ r c) := by
    unfold Env.repeatedValue
    rw [div_eq_inv_mul, mul_comm]
    have e : (fun t : ℕ => δ ^ t * E.surv r c ^ t * E.pay r c) =
        fun t : ℕ => E.pay r c * (δ * E.surv r c) ^ t := by
      funext t; rw [mul_pow]; ring
    rw [e]; exact hg.mul_left (E.pay r c)
  exact ⟨h, h.tsum_eq⟩

end ReputationExit.RVSAux


open Set ReputationExit in
theorem solution {R Y : Type*} (E : Env R Y) (δ : ℝ) (r : R) (c : E.C)
    (hδ : 0 ≤ δ) (hs : 0 ≤ E.surv r c) (hlt : δ * E.surv r c < 1) :
    HasSum (fun t : ℕ => δ ^ t * E.surv r c ^ t * E.pay r c) (E.repeatedValue δ r c) ∧
    ∑' t : ℕ, δ ^ t * E.surv r c ^ t * E.pay r c = E.repeatedValue δ r c :=
  ReputationExit.RVSAux.series_main E δ r c hδ hs hlt

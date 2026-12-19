-- Prove2me | Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
-- name    : CVQKD_Fock_KernelEvaluation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:29.424884+00:00
-- url     : https://prove2.me/theorems/e85c7ce7-2b0e-5733-8582-63bc6d8b686f
-- title:
--   CVQKD definitions for Fock / KernelEvaluation
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.KernelEvaluation` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Evaluation of the actual scalar kernel coefficients. The mixed evaluation theorem exposes its summability hypothesis; the two-root theorem proves summability under strict scalar norm bounds. No physical Fock overlap or invariant-space identification is assumed. Specifically, it provides `hasSum_kernelCoeff_roots`, `hasSum_kernelCoeff_roots_of_pos`, `hasSum_linear_kernel` (3 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.KernelEvaluation` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/KernelEvaluation.lean#L60-L92

import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Evaluation of the actual scalar kernel coefficients.
The mixed evaluation theorem exposes its summability hypothesis; the
two-root theorem proves summability under strict scalar norm bounds.
No physical Fock overlap or invariant-space identification is assumed. -/

namespace CVQKD.FockKernelSeries
open PowerSeries

 theorem hasSum_linear_kernel (d : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => ((d + k).choose k : ℂ) * x ^ k) ((1 - x)⁻¹ ^ (d + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one d hx
  have hcoeff (k : ℕ) : ((d + k).choose k : ℂ) = ((k + d).choose d : ℂ) := by
    rw [Nat.add_comm d k, Nat.choose_symm_add]
  simpa only [hcoeff, one_div, inv_pow] using h

/-- Actual convergence and evaluation for two strict-contraction roots.
The positive exponent `d+1` includes the one-copy case; roots may vanish or
coincide. There is no unproved convergence premise in this statement. -/
theorem hasSum_kernelCoeff_roots (d : ℕ) {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (kernelCoeff (d + 1) (x + y) (x * y))
      (((1 - x) * (1 - y))⁻¹ ^ (d + 1)) := by
  have hxs := hasSum_linear_kernel d hx
  have hys := hasSum_linear_kernel d hy
  have h := hasSum_sum_range_mul_of_summable_norm hxs.summable.norm hys.summable.norm
  rw [hxs.tsum_eq, hys.tsum_eq] at h
  convert! h using 1
  · funext k
    rw [kernelCoeff_eq_binomial_convolution]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · rw [mul_inv, mul_pow]

/-- The same convergence statement indexed by an arbitrary positive copy count. -/
theorem hasSum_kernelCoeff_roots_of_pos {n : ℕ} (hn : 0 < n) {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (kernelCoeff n (x + y) (x * y)) (((1 - x) * (1 - y))⁻¹ ^ n) := by
  cases n with
  | zero => omega
  | succ d => exact hasSum_kernelCoeff_roots d hx hy

end CVQKD.FockKernelSeries



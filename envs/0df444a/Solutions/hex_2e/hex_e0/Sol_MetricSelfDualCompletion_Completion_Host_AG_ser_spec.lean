-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ser_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:18:10.258081+00:00
-- url     : https://prove2.me/submissions/fba155a9-f5cf-4247-a041-68bb310b9b63

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows
import Theorems.hex_64.hex_ac.Thm_MetricSelfDualCompletion_Completion_Host_AG_asRoot_spec
open QEC.Coding MetricSelfDualCompletion.Completion.Host.AG PowerSeries
namespace SerSpec
theorem ptc_eq {h : ℕ} (p : Fin (h + 1) → F256) (i : Fin (h + 1)) : ptc p i = p i := by
  unfold ptc; rw [dif_pos i.2]
theorem cc_phiS (y : PowerSeries F256) :
    constantCoeff (phiS y) = constantCoeff y ^ 16 / (constantCoeff y ^ 15 + 1) := by
  unfold phiS
  rw [map_mul, map_pow, PowerSeries.constantCoeff_inv, map_add, map_pow, map_one, div_eq_mul_inv]
theorem cc_ser (h : ℕ) (P : Pt h) : ∀ n (hn : n < h + 1),
    constantCoeff (ser P.1 n) = P.1 ⟨n, hn⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn
    simp only [ser, map_add, constantCoeff_C, constantCoeff_X, add_zero]
    exact ptc_eq P.1 ⟨0, hn⟩
  | succ n ih =>
    intro hn
    have hrel : P.1 ⟨n + 1, hn⟩ ^ 16 + P.1 ⟨n + 1, hn⟩ =
        P.1 ⟨n, by omega⟩ ^ 16 / (P.1 ⟨n, by omega⟩ ^ 15 + 1) := P.2.2 ⟨n, by omega⟩
    have hA : constantCoeff (phiS (ser P.1 n)) = ptc P.1 (n + 1) ^ 16 + ptc P.1 (n + 1) := by
      rw [cc_phiS, ih (by omega), ptc_eq P.1 ⟨n + 1, hn⟩]
      exact hrel.symm
    show constantCoeff (asRoot _ _) = _
    rw [(asRoot_spec _ _ hA).2, ptc_eq P.1 ⟨n + 1, hn⟩]
end SerSpec
open SerSpec in
theorem solution (h : ℕ) (P : Pt h) :
    (∀ i : Fin (h + 1), PowerSeries.constantCoeff (ser P.1 i) = P.1 i) ∧
    ∀ i : Fin h, ser P.1 ((i : ℕ) + 1) ^ 16 + ser P.1 ((i : ℕ) + 1) = phiS (ser P.1 i) := by
  refine ⟨fun i => cc_ser h P i i.2, fun i => ?_⟩
  have hrel : P.1 ⟨(i : ℕ) + 1, by omega⟩ ^ 16 + P.1 ⟨(i : ℕ) + 1, by omega⟩ =
      P.1 ⟨i, by omega⟩ ^ 16 / (P.1 ⟨i, by omega⟩ ^ 15 + 1) := P.2.2 i
  have hA : constantCoeff (phiS (ser P.1 i)) = ptc P.1 ((i : ℕ) + 1) ^ 16 + ptc P.1 ((i : ℕ) + 1) := by
    rw [cc_phiS, cc_ser h P i (by omega), ptc_eq P.1 ⟨(i : ℕ) + 1, by omega⟩]
    exact hrel.symm
  exact (asRoot_spec _ _ hA).1

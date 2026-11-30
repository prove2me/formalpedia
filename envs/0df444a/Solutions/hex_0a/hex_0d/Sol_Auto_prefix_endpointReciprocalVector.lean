-- Prove2me | solution 1 for Auto.prefix_endpointReciprocalVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:07:44.700185+00:00
-- url     : https://prove2.me/submissions/b8585d9d-036f-45c0-bd4b-c7a0b1d93a1c

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_c2.hex_ae.Thm_Auto_prefix_endpointWeight

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (m k : ℕ) (hk : k ≤ m) (hlt : k < m) :
    prefixSum (endpointReciprocalVector m) k hk =
      1 / 2 - (2 : ℝ) ^ (m - k) / (2 : ℝ) ^ (m + 1) := by
  unfold prefixSum endpointReciprocalVector
  rw [← Finset.sum_div, ← Nat.cast_sum]
  change (prefixWeight m k hk : ℝ) / (2 : ℝ) ^ (m + 1) = _
  rw [prefix_endpointWeight m k hk hlt]
  have hpowNat : 2 ^ (m - k) ≤ 2 ^ m := by
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.sub_le _ _
  rw [Nat.cast_sub hpowNat]
  push_cast
  field_simp
  rw [pow_succ]
  ring
end Auto

-- Prove2me | solution 1 for Auto.exponent_polytope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:08:51.367545+00:00
-- url     : https://prove2.me/submissions/38bfc1fe-9d9a-4deb-8b89-d2ee37225aaa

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
public import Theorems.hex_4e.hex_2c.Thm_Auto_mem_convexHull_perm_iff_lower_subset_bounds
public import Theorems.hex_fc.hex_cb.Thm_Auto_endpointReciprocalVector_sum
public import Theorems.hex_b3.hex_c8.Thm_Auto_endpointReciprocalVector_lower
public import Theorems.hex_0a.hex_0d.Thm_Auto_prefix_endpointReciprocalVector
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {m : ℕ} (hm : 2 ≤ m) (x : Fin m → ℝ) :
    x ∈ endpointPolytope m ↔
      (∑ i, x i) = 1 / 2 ∧
        ∀ I : Finset (Fin m), I.Nonempty →
          (2 : ℝ) ^ I.card / (2 : ℝ) ^ (m + 1) ≤ ∑ i ∈ I, x i := by
  let b := endpointReciprocalVector m
  let lower : ℕ → ℝ := fun r ↦ (2 : ℝ) ^ r / (2 : ℝ) ^ (m + 1)
  have hbSum : (∑ i, b i) = 1 / 2 := by
    exact endpointReciprocalVector_sum m (by omega)
  have hendpoint : ∀ σ : Equiv.Perm (Fin m),
      (∑ i, b (σ i)) = 1 / 2 ∧ ∀ I : Finset (Fin m), I.Nonempty →
        lower I.card ≤ ∑ i ∈ I, b (σ i) := by
    intro σ
    constructor
    · rw [Equiv.sum_comp]
      exact hbSum
    · intro I hI
      let J : Finset (Fin m) := I.map σ.toEmbedding
      have hJ : J.Nonempty := by
        rcases hI with ⟨i, hi⟩
        exact ⟨σ i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
      have hlower := endpointReciprocalVector_lower m (by omega) J hJ
      have hcard : J.card = I.card := by simp [J]
      have hsum : (∑ j ∈ J, b j) = ∑ i ∈ I, b (σ i) := by
        exact Finset.sum_map I σ.toEmbedding b
      rw [← hcard, ← hsum]
      simpa only [b, lower] using hlower
  have hprefix : ∀ (k : ℕ) (hk : k ≤ m), k < m →
      prefixSum b k hk = 1 / 2 - lower (m - k) := by
    intro k hk hlt
    exact prefix_endpointReciprocalVector m k hk hlt
  simpa only [endpointPolytope, b, lower] using
    (mem_convexHull_perm_iff_lower_subset_bounds b x (1 / 2) lower hbSum hendpoint hprefix)
end Auto

-- Prove2me | solution 1 for CoherentZThreshold.d_le_dZ
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:17:58.67701+00:00
-- url     : https://prove2.me/submissions/4e8a7421-bf4f-4352-aa59-2dc3b9b89e62

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology
open CoherentZThreshold

/-- **`d ≤ d_Z`** (Sec. II B, after Eq. (16), p. 4). For a CSS code with `k ≥ 1`, the code distance
`d` (minimum weight of a Pauli operator in `N(S) \ (S·Z)`) is at most `d_Z`, the minimum weight of a
nontrivial logical Z operator. -/
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (hk : 1 ≤ k) :
    C.distance ≤ C.dZ := by
  have hne : {w : ℕ | ∃ e : F2Vec n, C.HX *ᵥ e = 0 ∧ C.OX *ᵥ e ≠ 0 ∧ w = wt e}.Nonempty := by
    let i0 : Fin k := ⟨0, hk⟩
    refine ⟨_, C.OZ i0, ?_, ?_, rfl⟩
    · funext j
      have h2 := congrFun (congrFun C.OZ_HX i0) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h2
    · intro h
      have h1 := congrFun h i0
      have h2 := congrFun (congrFun C.OX_OZ i0) i0
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct] at h1 h2
      rw [h1] at h2
      exact absurd h2 (by decide)
  obtain ⟨e, he1, he2, hw⟩ := Nat.sInf_mem hne
  rw [show C.dZ = wt e from hw]
  apply Nat.sInf_le
  refine ⟨0, e, by simp, he1, ?_, ?_⟩
  · rintro ⟨_, y', hy'⟩
    apply he2
    rw [← hy', ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, C.OX_HZ, Matrix.zero_mulVec]
  · unfold wt supp pauliWt
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
      not_true_eq_false, false_or]
    generalize e j = a
    revert a; decide



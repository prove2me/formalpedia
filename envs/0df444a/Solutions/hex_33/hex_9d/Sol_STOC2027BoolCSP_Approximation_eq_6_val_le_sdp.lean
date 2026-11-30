-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.eq_6_val_le_sdp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:35:24.201797+00:00
-- url     : https://prove2.me/submissions/70b3e80b-2788-4467-a6ff-d74ec072a870

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

open Matrix STOC2027BoolCSP.Approximation

namespace PipeEq6

variable {k : ℕ}

/-- Every feasible Gram matrix has `0 ≤ q_C ≤ 1`. -/
theorem q_bounds (C : ConjInstance k) (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ)
    (hG : C.Feasible G) (c : Fin C.M) :
    0 ≤ G (zIdx c) (zIdx c) ∧ G (zIdx c) (zIdx c) ≤ 1 := by
  obtain ⟨⟨hsymm, hdiag, hez, -⟩, hpsd⟩ := hG
  refine ⟨hpsd.diag_nonneg, ?_⟩
  set q := G (zIdx c) (zIdx c)
  have hee : G eIdx eIdx = 1 := hdiag 0
  have hze : G (zIdx c) eIdx = q := by
    have := congrFun (congrFun hsymm (zIdx c)) eIdx
    rw [Matrix.transpose_apply] at this
    rw [← this]; exact hez c
  have h2 := (hpsd.submatrix (![eIdx, zIdx c] : Fin 2 → Idx C.n C.M)).dotProduct_mulVec_nonneg
    ![q, -1]
  simp [Fin.sum_univ_two, dotProduct, mulVec, hee, hez c, hze] at h2
  nlinarith [hpsd.diag_nonneg (i := zIdx c)]

theorem bddAbove_objective (C : ConjInstance k) :
    BddAbove (C.objective '' {G | C.Feasible G}) := by
  refine ⟨∑ c, |(C.w c : ℝ)|, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  unfold ConjInstance.objective
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨h0, h1⟩ := q_bounds C G hG c
  calc (C.w c : ℝ) * G (zIdx c) (zIdx c) ≤ |(C.w c : ℝ)| * G (zIdx c) (zIdx c) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |(C.w c : ℝ)| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |(C.w c : ℝ)| := mul_one _

/-- The vector solution of an assignment: `e = 1`, `d_i = ±1`, `z_C = 1[C(x)]`. -/
noncomputable def uvec (C : ConjInstance k) (x : Fin C.n → Bool) : Idx C.n C.M → ℝ
  | Sum.inl i => Fin.cases 1 (fun i => sgnOf (x i)) i
  | Sum.inr c => if C.sat x c then 1 else 0

theorem sgnOf_sq (s : Bool) : sgnOf s * sgnOf s = 1 := by cases s <;> simp [sgnOf]

end PipeEq6

open PipeEq6 in
theorem solution (k : ℕ) (C : STOC2027BoolCSP.Approximation.ConjInstance k)
    (x : Fin C.n → Bool) : C.val x ≤ C.sdpValue := by
  set u := uvec C x with hu
  set G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ := Matrix.vecMulVec u u with hG
  have hGab : ∀ a b, G a b = u a * u b := fun a b => rfl
  have hz : ∀ c, u (zIdx c) * u (zIdx c) = u (zIdx c) := by
    intro c; simp only [hu, zIdx, uvec]; split_ifs <;> norm_num
  have hfeas : C.Feasible G := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · ext a b; simp [hGab, mul_comm]
    · intro i
      rw [hGab]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hu, uvec]
      · simp only [hu, uvec, Fin.cases_succ]; exact sgnOf_sq _
    · intro c
      rw [hGab, hGab, hz]
      simp [hu, uvec, eIdx]
    · intro c j
      rw [hGab, hGab, hz]
      by_cases hs : C.sat x c = true
      · have hsj : x ((C.clause c).vars j) = (C.clause c).sign j := by
          have := of_decide_eq_true hs
          exact this j
        simp [hu, uvec, dIdx, zIdx, hs, hsj]
      · simp [hu, uvec, dIdx, zIdx, hs]
    · simpa [hG] using Matrix.posSemidef_vecMulVec_self_star u
  have hobj : C.objective G = C.val x := by
    unfold ConjInstance.objective ConjInstance.val
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hGab, hz]
    simp [hu, uvec, zIdx]
  rw [← hobj]
  exact le_csSup (bddAbove_objective C) ⟨G, hfeas, rfl⟩

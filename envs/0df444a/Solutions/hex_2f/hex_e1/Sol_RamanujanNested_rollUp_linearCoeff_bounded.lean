-- Prove2me | solution 1 for RamanujanNested.rollUp_linearCoeff_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:56:51.545054+00:00
-- url     : https://prove2.me/submissions/69c39c2d-ed96-4ab5-b0eb-77128e9f480d

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution :
    ∀ (d : ℕ) (m N T : ℝ), 1 ≤ m → 2 * m ≤ N → 0 ≤ T → T ≤ N →
      0 ≤ rollUp (linearCoeff m N) T d ∧ rollUp (linearCoeff m N) T d ≤ N := by
  intro d
  induction d with
  | zero =>
    intro m N T _ _ hT0 hTN
    exact ⟨hT0, hTN⟩
  | succ n ih =>
    intro m N T hm hN hT0 hTN
    have hN1 : 2 * m ≤ N + m := by linarith
    have hTN1 : T ≤ N + m := by linarith
    obtain ⟨_, hhi⟩ := ih m (N + m) T hm hN1 hT0 hTN1
    have hshift : (fun k => linearCoeff m N (k + 1)) = linearCoeff m (N + m) := by
      funext k
      unfold linearCoeff
      push_cast
      ring
    have ha1 : linearCoeff m N 1 = N - m := by
      unfold linearCoeff
      push_cast
      ring
    have ha1_nonneg : 0 ≤ linearCoeff m N 1 := by
      rw [ha1]; linarith
    rw [rollUp_succ, hshift]
    have hradicand_le :
        1 + linearCoeff m N 1 * rollUp (linearCoeff m (N + m)) T n ≤ N ^ 2 := by
      rw [ha1]
      have hmul : (N - m) * rollUp (linearCoeff m (N + m)) T n ≤ (N - m) * (N + m) :=
        mul_le_mul_of_nonneg_left hhi (by linarith)
      nlinarith [hmul, sq_nonneg (m - 1), sq_nonneg (m + 1)]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    calc Real.sqrt (1 + linearCoeff m N 1 * rollUp (linearCoeff m (N + m)) T n)
        ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt hradicand_le
      _ = N := Real.sqrt_sq (by linarith)
end RamanujanNested

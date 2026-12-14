-- Prove2me | solution 1 for BoundedPrimeGap.bounded_prime_gap_246_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T16:25:54.175208+00:00
-- url     : https://prove2.me/submissions/68982254-0169-4953-ac9d-4986098adf85
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_32.hex_bc.Thm_BoundedPrimeGap_dhl_50_2_v2

open BoundedPrimeGap

/-- The Engelsma 50-tuple in the Engelsma–Sutherland table, normalized to start at zero. -/
private def offset (i : Fin 50) : ℕ :=
  #[0, 4, 6, 16, 30, 34, 36, 46, 48, 58, 60, 64, 70, 78, 84, 88, 90, 94,
    100, 106, 108, 114, 118, 126, 130, 136, 144, 148, 150, 156, 160, 168,
    174, 178, 184, 190, 196, 198, 204, 210, 214, 216, 220, 226, 228,
    234, 238, 240, 244, 246][i.val]'(i.isLt)

private theorem admissible_offset : IsAdmissible offset := by
  constructor
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  · intro p hp hsur
    by_cases hsmall : p ≤ 50
    · have missing : ∀ t : Fin 51, t.val.Prime →
          ∃ r : Fin t.val, ∀ i : Fin 50, offset i % t.val ≠ r.val := by decide +kernel
      obtain ⟨r,hr⟩ := missing ⟨p, by omega⟩ hp
      obtain ⟨i,hi⟩ := hsur (r.val : ZMod p)
      have he := congrArg ZMod.val hi
      exact hr i (by simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] using he)
    · let _ : NeZero p := ⟨hp.ne_zero⟩
      have hc := Fintype.card_le_of_surjective _ hsur
      simp only [ZMod.card, Fintype.card_fin] at hc
      omega

private theorem offset_le (i : Fin 50) : offset i ≤ 246 := by
  exact (by decide +kernel : ∀ j : Fin 50, offset j ≤ 246) i

private theorem gap_of_dhl (hDHL : DHL 50 2) :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 246}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n,hn,hBn⟩ := Set.infinite_iff_exists_gt.mp (hDHL offset admissible_offset) B
  change 2 ≤ (Finset.univ.filter (fun i : Fin 50 => (n + offset i).Prime)).card at hn
  obtain ⟨i,j,hi,hj,hne⟩ := Finset.one_lt_card_iff.mp hn
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hdiff := admissible_offset.1.injective.ne hne
  rcases lt_or_gt_of_ne hdiff with hij | hji
  · have := offset_le j
    exact ⟨n + offset i, ⟨hi', n + offset j, hj', by omega, by omega⟩,
      by omega⟩
  · have := offset_le i
    exact ⟨n + offset j, ⟨hj', n + offset i, hi', by omega, by omega⟩,
      by omega⟩

theorem solution :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 246}.Infinite :=
  gap_of_dhl dhl_50_2_v2

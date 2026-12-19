-- Prove2me | solution 1 for AutobidInapprox.pacing_dominated_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:46:04.885929+00:00
-- url     : https://prove2.me/submissions/f65178af-7276-4028-8084-c2a65a79f23a

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (i : N) (mi : ℝ)
    (hmi : 1 ≤ mi) (hv : ∀ i j, 0 ≤ I.val i j) :
    I.PacingDominated i mi ↔ ∃ m', mi < m' ∧ m' ≤ I.M ∧
      ∀ j, (∀ i', i' ≠ i → I.val i' j ≤ m' * I.val i j) →
        ∀ i', i' ≠ i → I.M * I.val i' j < I.val i j := by
  unfold Instance.PacingDominated
  constructor
  · rintro ⟨m', hlt, hle, hdom⟩
    have hm'1 : 1 ≤ m' := by linarith
    refine ⟨m', hlt, hle, fun j hj i'' hi'' => ?_⟩
    have hM1 : 1 ≤ I.M := hm'1.trans hle
    -- all others at 1
    have h1 := hdom (fun _ => 1) (fun _ _ => ⟨le_refl _, hM1⟩) j
      (fun i' hi' => by simpa using hj i' hi') i'' hi''
    simp only [one_mul] at h1
    rcases (hv i'' j).lt_or_eq with hpos | hzero
    · by_cases hc : I.M * I.val i'' j ≤ m' * I.val i j
      · have h2 := hdom (fun k => if k = i'' then I.M else 1)
          (fun k _ => by split_ifs <;> constructor <;> linarith) j
          (fun i' hi' => by
            split_ifs with h
            · subst h; exact hc
            · simpa using hj i' hi') i'' hi''
        simpa using h2
      · push_neg at hc
        set c := m' * I.val i j / I.val i'' j with hcdef
        have hcv : c * I.val i'' j = m' * I.val i j := by
          rw [hcdef]; field_simp
        have hc1 : 1 ≤ c := by
          rw [hcdef, le_div_iff₀ hpos]; simpa using hj i'' hi''
        have hcM : c ≤ I.M := by
          rw [hcdef, div_le_iff₀ hpos]; linarith
        have h2 := hdom (fun k => if k = i'' then c else 1)
          (fun k _ => by split_ifs <;> constructor <;> linarith) j
          (fun i' hi' => by
            split_ifs with h
            · subst h; exact hcv.le
            · simpa using hj i' hi') i'' hi''
        have h3 : c * I.val i'' j < I.val i j := by simpa using h2
        rw [hcv] at h3
        nlinarith [hv i j]
    · have h0 : I.val i'' j = 0 := hzero.symm
      rw [h0, mul_zero]; rw [h0] at h1; exact h1
  · rintro ⟨m', hlt, hle, hchk⟩
    refine ⟨m', hlt, hle, fun mo hmo j hj i' hi' => ?_⟩
    have hc := hchk j (fun k hk => by
      have := hj k hk
      nlinarith [(hmo k hk).1, hv k j]) i' hi'
    nlinarith [(hmo i' hi').2, hv i' j]

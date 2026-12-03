-- Prove2me | solution 1 for CompOT.Duality.proposition_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:20.788439+00:00
-- url     : https://prove2.me/submissions/f0f6cc5d-9ece-46cb-af2c-6db552516c5b

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_bb.hex_11.Thm_CompOT_Duality_proposition_2_4

open CompOT.Assignment CompOT.Duality

private theorem transport_slack_sum {n m : ℕ}
    {a f : Fin n → ℝ} {b g : Fin m → ℝ}
    {C P : Matrix (Fin n) (Fin m) ℝ}
    (hP : P ∈ couplings a b) :
    (∑ i, ∑ j, P i j * (C i j - f i - g j)) =
      frob C P - dualObj a b f g := by
  calc
    (∑ i, ∑ j, P i j * (C i j - f i - g j)) =
        ∑ i, ∑ j, (C i j * P i j - f i * P i j - g j * P i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ i, ∑ j, C i j * P i j) -
          (∑ i, f i * a i) - ∑ j, g j * b j := by
      simp only [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j => g j * P i j)]
      simp only [← Finset.mul_sum, hP.2.1, hP.2.2]
    _ = frob C P - dualObj a b f g := by
      unfold frob dualObj
      ring

theorem solution {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ)
    (ha : a ∈ stdSimplex ℝ (Fin n)) (hb : b ∈ stdSimplex ℝ (Fin m))
    (C P : Matrix (Fin n) (Fin m) ℝ) (hP : CompOT.Assignment.IsOptimalCoupling C a b P)
    (f : Fin n → ℝ) (g : Fin m → ℝ) (hfg : IsDualOptimal C a b f g) :
    ∀ i j, P i j * (C i j - f i - g j) = 0 ∧
      (0 < P i j → f i + g j = C i j) ∧ (f i + g j < C i j → P i j = 0) := by
  obtain ⟨Q, F, G, hQ, hFG, hduality⟩ :=
    CompOT.Duality.proposition_2_4 a b ha hb C
  have hgap_le : frob C P ≤ dualObj a b f g := by
    calc
      frob C P ≤ frob C Q := hP.2 Q hQ.1
      _ = dualObj a b F G := hduality
      _ ≤ dualObj a b f g := hfg.2 F G hFG.1
  have htotal : (∑ i, ∑ j, P i j * (C i j - f i - g j)) ≤ 0 := by
    rw [transport_slack_sum hP.1]
    linarith
  have hnonneg (i : Fin n) (j : Fin m) : 0 ≤ P i j * (C i j - f i - g j) :=
    mul_nonneg (hP.1.1 i j) (by linarith [hfg.1 i j])
  intro i j
  have hentry :
      P i j * (C i j - f i - g j) ≤ ∑ i, ∑ j, P i j * (C i j - f i - g j) :=
    (Finset.single_le_sum (fun j _ => hnonneg i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg (fun j _ => hnonneg i j)) (Finset.mem_univ i))
  have hzero : P i j * (C i j - f i - g j) = 0 :=
    le_antisymm (hentry.trans htotal) (hnonneg i j)
  refine ⟨hzero, ?_, ?_⟩
  · intro hpos
    have hslack := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos)
    linarith
  · intro hstrict
    exact (mul_eq_zero.mp hzero).resolve_right (by linarith)

#print axioms solution

-- Prove2me | solution 1 for DecrNearAddAPSP.W2.lemma_5_3
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:10:38.029538+00:00
-- url     : https://prove2.me/submissions/bae44c4b-e1c9-43ad-8436-d07082f12624

import Mathlib
import Definitions.hex_55.hex_5b.Def_DecrNearAddAPSP_W2_Graphs
import Definitions.hex_25.hex_fc.Def_DecrNearAddAPSP_W2_Dynamic
import Definitions.hex_44.hex_e5.Def_DecrNearAddAPSP_W2_Sampling

open DecrNearAddAPSP.W2

namespace CE53

/-- The complete graph on `Fin n` with unit weights. -/
def Kn (n : ℕ) : WGraph (Fin n) := ⟨⊤, fun _ => 1⟩

lemma pos (n : ℕ) : (Kn n).PosWeights := fun _ _ => le_refl _

lemma distUpd_nil (n : ℕ) (S : Finset (Fin n)) (u : Fin n) :
    distUpdates (Kn n) [] S u ≤ 0 := by
  simp [distUpdates]

lemma ever_empty (n : ℕ) (u : Fin n) :
    everInHier (Kn n) [] ∅ u = n - 1 := by
  classical
  unfold everInHier
  have : (Finset.univ.filter fun v : Fin n =>
      ∃ t ≤ ([] : List (Upd n)).length, s(u, v) ∈ (graphAt (Kn n) [] t).hierEdgesAt ∅ u)
      = Finset.univ.filter (fun v => v ≠ u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_nil,
      nonpos_iff_eq_zero, exists_eq_left]
    simp only [graphAt, List.take_nil, List.foldl_nil, WGraph.hierEdgesAt, WGraph.distTo,
      Finset.notMem_empty, iInf_false, iInf_top, Set.mem_setOf_eq, Kn]
    constructor
    · rintro ⟨w, hw, hadj, -⟩
      rcases Sym2.eq_iff.mp hw with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => hadj.ne h.symm
      · exact fun h => hadj.ne h.symm
    · intro h
      exact ⟨v, rfl, by simpa using (Ne.symm h), by simp⟩
  rw [this, Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

lemma main_bound (n : ℕ) (hn : 2 ≤ n) (u : Fin n) :
    ((n : ℝ) - 1) / 2 ≤
      sampleExp (1 / (n : ℝ) ^ 2) (fun S => (everInHier (Kn n) [] S u : ℝ)) := by
  classical
  set q : ℝ := 1 / (n : ℝ) ^ 2 with hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by positivity)]; nlinarith
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
      0 ≤ sampleProb q S * (everInHier (Kn n) [] S u : ℝ) := by
    intro S _
    apply mul_nonneg _ (Nat.cast_nonneg _)
    unfold sampleProb
    exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  have h1 := Finset.single_le_sum hterm (Finset.mem_univ (∅ : Finset (Fin n)))
  unfold sampleExp
  refine le_trans ?_ h1
  rw [ever_empty]
  simp only [sampleProb, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero]
  have hb : 1 + (n : ℝ) * (-q) ≤ (1 + -q) ^ n := one_add_mul_le_pow (by linarith) n
  have hnq : (n : ℝ) * q = 1 / n := by
    rw [hq]; field_simp
  have h1n : 1 / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hcast]
  have hp : (1 : ℝ) / 2 ≤ (1 - q) ^ n := by
    have : (1 + -q) = 1 - q := by ring
    rw [this] at hb; nlinarith
  have : 0 ≤ (n : ℝ) - 1 := by linarith
  nlinarith

end CE53

open CE53 in
theorem solution : ¬ (∃ C : ℝ, ∀ (n : ℕ) (G₀ : WGraph (Fin n)) (σ : List (Upd n)) (q : ℝ)
    (u : Fin n) (α : ℕ), G₀.PosWeights → IsDelSeq G₀ σ → 0 < q → q < 1 →
    (∀ S : Finset (Fin n), distUpdates G₀ σ S u ≤ α) →
    sampleExp q (fun S => (everInHier G₀ σ S u : ℝ)) ≤ C * α / q + C) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * |C| + 3)
  set n := m + 2 with hn
  have hn' : ((n : ℕ) : ℝ) = (m : ℝ) + 2 := by simp [hn]
  have hnpos : (0 : ℝ) < (n : ℝ) := by rw [hn']; positivity
  have hq0 : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
  have hq1 : 1 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; rw [hn']; nlinarith
  have h := hC n (Kn n) [] (1 / (n : ℝ) ^ 2) ⟨0, by omega⟩ 0 (pos n) trivial hq0 hq1
    (fun S => distUpd_nil n S _)
  have hb := main_bound n (by omega) ⟨0, by omega⟩
  simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at h
  have : ((n : ℝ) - 1) / 2 ≤ C := le_trans hb h
  rw [hn'] at this
  have := le_abs_self C
  linarith

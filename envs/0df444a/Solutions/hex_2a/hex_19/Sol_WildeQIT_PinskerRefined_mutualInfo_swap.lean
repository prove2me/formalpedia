-- Prove2me | solution 1 for WildeQIT.PinskerRefined.mutualInfo_swap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:52.775866+00:00
-- url     : https://prove2.me/submissions/0823d5a2-5ef9-40c2-aac0-83a70e97d675

import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo
import Definitions.hex_25.hex_87.Def_WildeQIT_condMutualInfo
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_7c.hex_ad.Def_WildeQIT_classicalTraceDist
import Definitions.hex_4c.hex_8c.Def_WildeQIT_relEntropy
import Definitions.hex_69.hex_1d.Def_WildeQIT_PinskerRefined_markovLaw
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

open WildeQIT Finset

namespace WildeQIT.PRAux

lemma mul_logb_div' (a b : ℝ) (hb : b ≠ 0) :
    a * Real.logb 2 (a / b) = a * Real.logb 2 a - a * Real.logb 2 b := by
  rcases eq_or_ne a 0 with h | h
  · subst h; simp
  · rw [Real.logb_div h hb]; ring

lemma mul_logb_div (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.logb 2 (a / b) = a * Real.logb 2 a - a * Real.logb 2 b := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · exact mul_logb_div' a b (h.trans_le hab).ne'

lemma mul_logb_div_mul (a b c : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (hc : a ≤ c) :
    a * Real.logb 2 (a / (b * c)) =
      a * Real.logb 2 a - a * Real.logb 2 b - a * Real.logb 2 c := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · have hb' : b ≠ 0 := (h.trans_le hb).ne'
    have hc' : c ≠ 0 := (h.trans_le hc).ne'
    rw [Real.logb_div h.ne' (mul_ne_zero hb' hc'), Real.logb_mul hb' hc']; ring

lemma binaryEntropy_eq (t : ℝ) : binaryEntropy t = (Real.log 2)⁻¹ • Real.binEntropy t := by
  unfold binaryEntropy Real.binEntropy
  simp only [Real.logb, Real.log_inv, smul_eq_mul]
  ring

lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have h := Real.strictConcave_binEntropy.concaveOn
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : binaryEntropy = fun t => (Real.log 2)⁻¹ • Real.binEntropy t := by
    funext t; exact binaryEntropy_eq t
  rw [this]
  exact h.smul (inv_nonneg.2 h2.le)

lemma binaryEntropy_jensen {ι : Type} (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (ht : ∀ i ∈ s, t i ∈ Set.Icc (0:ℝ) 1) :
    ∑ i ∈ s, w i * binaryEntropy (t i) ≤ binaryEntropy (∑ i ∈ s, w i * t i) := by
  simpa [smul_eq_mul] using concaveOn_binaryEntropy.le_map_sum hw hw1 ht

lemma half_traceDist_mem {α : Type} [Fintype α] (p q : FinDist α) :
    1 / 2 * classicalTraceDist p.prob q.prob ∈ Set.Icc (0:ℝ) 1 := by
  unfold classicalTraceDist
  have h0 : 0 ≤ ∑ x, |p.prob x - q.prob x| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∑ x, |p.prob x - q.prob x| ≤ ∑ x, (p.prob x + q.prob x) :=
    sum_le_sum fun x _ => by
      rw [abs_le]; constructor <;> linarith [p.nonneg x, q.nonneg x]
  rw [sum_add_distrib, p.sum_eq_one, q.sum_eq_one] at h1
  constructor <;> linarith

lemma condEntropy_eq {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    condEntropy p = -∑ x, ∑ y, p.prob (x, y) * Real.logb 2 (p.prob (x, y)) +
      ∑ y, p.snd.prob y * Real.logb 2 (p.snd.prob y) := by
  unfold condEntropy
  have hle : ∀ x y, p.prob (x, y) ≤ p.snd.prob y := fun x y => by
    simp only [FinDist.snd_prob]
    exact single_le_sum (f := fun x => p.prob (x, y)) (fun i _ => p.nonneg _) (mem_univ x)
  simp_rw [mul_logb_div _ _ (p.nonneg _) (hle _ _), sum_sub_distrib]
  rw [sum_comm (f := fun x y => p.prob (x, y) * Real.logb 2 (p.snd.prob y))]
  simp_rw [← sum_mul]
  simp only [FinDist.snd_prob]
  ring

lemma entropy_pair {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    entropy p = -∑ x, ∑ y, p.prob (x, y) * Real.logb 2 (p.prob (x, y)) := by
  unfold entropy; rw [Fintype.sum_prod_type]

lemma mutualInfo_eq {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    mutualInfo p = entropy p.fst + entropy p.snd - entropy p := by
  unfold mutualInfo
  rw [condEntropy_eq, entropy_pair]
  unfold entropy
  ring

end WildeQIT.PRAux


open WildeQIT Finset WildeQIT.PRAux

theorem solution {α β : Type} [Fintype α] [Fintype β] (p : FinDist (α × β)) :
    mutualInfo p.swap = mutualInfo p := by
  rw [mutualInfo_eq, mutualInfo_eq, entropy_pair, entropy_pair]
  have h1 : p.swap.fst = p.snd := rfl
  have h2 : p.swap.snd = p.fst := rfl
  rw [h1, h2]
  simp only [FinDist.swap_prob]
  rw [sum_comm (f := fun x y => p.prob (x, y) * Real.logb 2 (p.prob (x, y)))]
  ring

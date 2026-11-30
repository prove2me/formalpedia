-- Prove2me | solution 1 for TriFreeEst247.Aux.removal_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:15:31.146181+00:00
-- url     : https://prove2.me/submissions/c5bf278b-1ffd-4b0f-9b6a-816af867892b

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel

open scoped ENNReal symmDiff

namespace TriFreeEst247.FHRL
open TriFreeEst247.Main

def triG (n : ℕ) : Graph n := SimpleGraph.fromRel (fun x y : Fin n => x.val < 3 ∧ y.val < 3)

lemma triG_not_tf (n : ℕ) (hn : 3 ≤ n) : ¬ triangleFree (triG n) := by
  classical
  intro h
  apply h {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  rw [SimpleGraph.is3Clique_triple_iff]
  simp [triG, SimpleGraph.fromRel_adj, Fin.ext_iff]

lemma triG_dist (n : ℕ) (hn : 3 ≤ n) : 1 / (n : ℝ) ^ 2 ≤ distance (triG n) := by
  classical
  unfold distance
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  apply le_csInf
  · refine ⟨_, ⊥, ?_, rfl⟩
    exact SimpleGraph.cliqueFree_bot (by norm_num)
  · rintro r ⟨H, hH, rfl⟩
    apply div_le_div_of_nonneg_right _ hn0.le
    have : (edges (triG n) ∆ edges H).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at he
      have : triG n = H := by
        unfold edges at he
        exact SimpleGraph.edgeFinset_inj.mp he
      exact triG_not_tf n hn (this ▸ hH)
    exact_mod_cast this.card_pos

lemma triG_tri (n : ℕ) (hn : 3 ≤ n) : triangles (triG n) ≤ 1 := by
  classical
  unfold triangles
  rw [Finset.card_le_one]
  have key : ∀ s ∈ (triG n).cliqueFinset 3,
      s = (Finset.univ : Finset (Fin n)).filter (fun v => v.val < 3) := by
    intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h3 := hs.2

      obtain ⟨w, hw, hvw⟩ : ∃ w ∈ s, w ≠ v := by
        by_contra hcon
        push Not at hcon
        have : s ⊆ {v} := fun x hx => by simp [hcon x hx]
        have := Finset.card_le_card this
        simp at this; omega
      have hadj := hs.1 hv hw (Ne.symm hvw)
      simp only [triG, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h | h
      · exact h.1
      · exact h.2
    · rw [hs.2, Fin.card_filter_val_lt]; omega
  intro a ha b hb
  rw [key a ha, key b hb]

lemma bound_of_removal (ε R : ℝ) (hε : 0 < ε) (hR : isRemovalBound ε R) : 1 / ε ≤ 9 * R := by
  obtain ⟨hR1, hR2⟩ := hR
  by_cases hbig : 1 / 9 < ε
  · have : 1 / ε < 9 := by
      rw [div_lt_iff₀ hε]; linarith
    linarith
  push Not at hbig
  set n := Nat.sqrt ⌊1 / ε⌋₊ with hn
  have hinv : (9 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hfl : 9 ≤ ⌊1 / ε⌋₊ := Nat.le_floor (by exact_mod_cast hinv)
  have hn3 : 3 ≤ n := by
    rw [hn, Nat.le_sqrt]; omega
  have hsq : n * n ≤ ⌊1 / ε⌋₊ := by rw [hn]; exact Nat.sqrt_le _
  have hlt : ⌊1 / ε⌋₊ < (n + 1) * (n + 1) := by rw [hn]; exact Nat.lt_succ_sqrt _
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdist : ε ≤ distance (triG n) := by
    refine le_trans ?_ (triG_dist n hn3)
    have h1 : ((n * n : ℕ) : ℝ) ≤ 1 / ε := le_trans (by exact_mod_cast hsq) (Nat.floor_le (by positivity))
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hε] at h1
    nlinarith
  have htri := hR2 n (by omega) (triG n) hdist
  have ht1 : (triangles (triG n) : ℝ) ≤ 1 := by exact_mod_cast triG_tri n hn3
  have hRpos : 0 < R := by linarith
  have hn3R : (n : ℝ) ^ 3 ≤ R := by
    have := le_trans htri ht1
    rwa [div_le_iff₀ hRpos, one_mul] at this
  have h2 : 1 / ε < ((n + 1) * (n + 1) : ℕ) := by
    have := Nat.lt_floor_add_one (1 / ε)
    have h' : ((⌊1 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ ((n + 1) * (n + 1) : ℕ) := by exact_mod_cast hlt
    linarith
  push_cast at h2
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  nlinarith

end TriFreeEst247.FHRL

open TriFreeEst247.Main in
theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (1 / ε) ≤ 64 * removalParameter ε := by
  unfold removalParameter
  have h : ENNReal.ofReal (1 / ε / 64) ≤ sInf (ENNReal.ofReal '' {R : ℝ | isRemovalBound ε R}) := by
    apply le_sInf
    rintro _ ⟨R, hR, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    have := TriFreeEst247.FHRL.bound_of_removal ε R hε hR
    have : 1 ≤ R := hR.1
    linarith
  calc ENNReal.ofReal (1 / ε) = ENNReal.ofReal (64 * (1 / ε / 64)) := by ring_nf
    _ = 64 * ENNReal.ofReal (1 / ε / 64) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
    _ ≤ 64 * sInf (ENNReal.ofReal '' {R : ℝ | isRemovalBound ε R}) := by gcongr

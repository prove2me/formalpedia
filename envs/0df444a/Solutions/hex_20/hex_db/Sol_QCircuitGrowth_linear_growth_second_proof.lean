-- Prove2me | solution 1 for QCircuitGrowth.linear_growth_second_proof
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:59:20.325485+00:00
-- url     : https://prove2.me/submissions/18db086f-67ea-4045-a439-1cd8b1b4dc99

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Theorems.hex_9a.hex_ef.Thm_QCircuitGrowth_eq_10
import Theorems.hex_fc.hex_2c.Thm_QCircuitGrowth_eq_11

open MeasureTheory

open QCircuitGrowth
namespace P2M_LG

lemma enc_inj {a b c d : Fin 2} (h : enc a b = enc c d) : a = c ∧ b = d := by
  revert a b c d
  decide

lemma embed_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    embed i j (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext x y
  simp only [embed, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨hi, hj⟩ := enc_inj h2
      apply hxy
      funext l
      by_cases hli : l = i
      · rw [hli]; exact hi
      · by_cases hlj : l = j
        · rw [hlj]; exact hj
        · exact h1 l hli hlj
    · rfl
    · rfl

lemma U_mono {n : ℕ} (hn : 2 ≤ n) {s s' : ℕ} (hle : s' ≤ s) {g : MatN n} (hg : g ∈ U n s') :
    g ∈ U n s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨p, u, hp, rfl⟩ := hg
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h
  refine ⟨Fin.append p (fun _ => (⟨0, by omega⟩, ⟨1, by omega⟩)), Fin.append u (fun _ => 1), ?_, ?_⟩
  · intro t
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · rw [Fin.append_left]; exact hp t
    · rw [Fin.append_right]; exact h01
  · have e : (List.ofFn fun t : Fin (s' + d) =>
        embed (Fin.append p (fun _ => ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))) t).1
          (Fin.append p (fun _ => ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))) t).2
          ((Fin.append u (fun _ => (1 : SU4)) t : SU4) : Matrix (Fin 4) (Fin 4) ℂ)) =
        List.ofFn (Fin.append
          (fun t : Fin s' => embed (p t).1 (p t).2 (u t : Matrix (Fin 4) (Fin 4) ℂ))
          (fun _ : Fin d => (1 : MatN n))) := by
      congr 1
      funext t
      refine Fin.addCases (fun t => ?_) (fun t => ?_) t
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
        rw [show ((1 : SU4) : Matrix (Fin 4) (Fin 4) ℂ) = 1 from rfl]
        exact embed_one _ _ h01
    rw [e, List.ofFn_fin_append, List.prod_append]
    have h1 : (List.ofFn fun _ : Fin d => (1 : MatN n)).prod = 1 := by
      apply List.prod_eq_one
      intro x hx
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx
      rfl
    rw [h1, mul_one]

lemma mem_U_of_complexity_le {n : ℕ} (hn : 2 ≤ n) {g : MatN n} {s : ℕ}
    (h : complexity g ≤ (s : ℕ∞)) : g ∈ U n s := by
  have hlt : complexity g < ((s + 1 : ℕ) : ℕ∞) := by
    calc complexity g ≤ (s : ℕ∞) := h
      _ < ((s + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self s
  unfold complexity at hlt
  obtain ⟨s', hs'⟩ := iInf_lt_iff.mp hlt
  by_cases hg : g ∈ U n s'
  · rw [iInf_pos hg] at hs'
    have : s' ≤ s := by
      have := (Nat.cast_lt (α := ℕ∞)).mp hs'
      omega
    exact U_mono hn this hg
  · rw [iInf_neg hg] at hs'
    exact absurd hs' (not_lt.mpr le_top)

end P2M_LG

open P2M_LG

/-- Section III, second proof (arXiv:2205.05668v1, p. 2): linear growth of exact circuit complexity.
There is a constant `c > 0` such that for every `n ≥ 2`, every architecture `B` whose one-block set
`U^B(1)` contains all two-qubit gates, and every `1 ≤ k ≤ 2^{2n}`, almost every
`x ∈ SU(4)^{k|B|}` (Haar measure) gives a gate `F_k(x)` of exact complexity greater than `⌊c k⌋`. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ B : Architecture n, TwoQubitGates n ⊆ UB B 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (2 * n) →
        haarProd (k * B.size) {x | complexity (F B k x) ≤ (⌊c * k⌋₊ : ℕ∞)} = 0 := by
  obtain ⟨-, c, hc, hdim⟩ := eq_10
  refine ⟨c, hc, fun n hn B hB k hk1 hk2 => ?_⟩
  have hnull := (eq_11 B k).2.2 ⌊c * k⌋₊ (hdim n hn B hB k hk1 hk2)
  apply measure_mono_null _ hnull
  intro x hx
  exact mem_U_of_complexity_le hn hx

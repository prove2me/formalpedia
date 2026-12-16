-- Prove2me | solution 1 for Prove2MeBabaiPathSpectrum.spectrum_eq_interval
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T19:13:04.26517+00:00
-- url     : https://prove2.me/submissions/911f5370-b12e-4e64-b068-d083c22d62bb

import Definitions.hex_c8.hex_50.Def_Prove2MeBabaiPathSpectrum
import Mathlib

namespace BabaiSol

open Finset Prove2MeBabaiPathSpectrum

/-- Greedy colouring with `k+1` colours: each vertex has at most `k` earlier neighbours. -/
lemma greedy (D : Finset ℕ) (k : ℕ) (hD : D.card ≤ k) :
    ∀ m : ℕ, ∃ f : ℕ → Fin (k + 1), ∀ i j, i < m → j < m → i ≠ j →
      Nat.dist i j ∈ D → f i ≠ f j := by
  intro m
  induction m with
  | zero => exact ⟨fun _ => 0, fun i j hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨f, hf⟩ := ih
    set S : Finset (Fin (k + 1)) := (D.filter (· ≤ m)).image (fun d => f (m - d)) with hSdef
    have hS : S.card < (univ : Finset (Fin (k + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      calc S.card ≤ (D.filter (· ≤ m)).card := card_image_le
        _ ≤ D.card := card_filter_le _ _
        _ < k + 1 := by omega
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card hS
    refine ⟨fun i => if i = m then c else f i, ?_⟩
    have key : ∀ j, j < m → Nat.dist m j ∈ D → c ≠ f j := by
      intro j hj hd h
      apply hc
      rw [hSdef, mem_image]
      have hdist : Nat.dist m j = m - j := by unfold Nat.dist; omega
      refine ⟨m - j, mem_filter.2 ⟨hdist ▸ hd, by omega⟩, ?_⟩
      have : m - (m - j) = j := by omega
      rw [this, h]
    intro i j hi hj hij hd
    by_cases him : i = m <;> by_cases hjm : j = m
    · exact absurd (him.trans hjm.symm) hij
    · simp only [him, hjm, if_true, if_false]
      subst him
      exact key j (by omega) hd
    · simp only [him, hjm, if_true, if_false]
      subst hjm
      exact (key i (by omega) (by rw [Nat.dist_comm]; exact hd)).symm
    · simp only [him, hjm, if_false]
      exact hf i j (by omega) (by omega) hij hd

lemma colorable_le (n : ℕ) (D : Finset ℕ) (k : ℕ) (hD : D.card ≤ k) :
    (distanceGraph n D).Colorable (k + 1) := by
  obtain ⟨f, hf⟩ := greedy D k hD n
  exact ⟨SimpleGraph.Coloring.mk (fun i => f i.val)
    (fun {i j} hadj => hf i j i.2 j.2 (fun h => hadj.1 (Fin.ext h)) hadj.2)⟩

/-- An independent set has at most `n - |D|` elements. -/
lemma indep_card (n : ℕ) (D : Finset ℕ) (hD : D ⊆ Ico 1 n) (S : Finset (Fin n))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (distanceGraph n D).Adj a b) :
    S.card + D.card ≤ n := by
  have hDc := card_le_card hD
  rw [Nat.card_Ico] at hDc
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, zero_add]
    omega
  set a := S.min' hne with ha_def
  have ha : a ∈ S := min'_mem S hne
  have hsub : (S.erase a).image (fun x : Fin n => x.val - a.val) ⊆ Ico 1 n \ D := by
    intro d hd
    rw [mem_image] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    rw [mem_erase] at hx
    have hax : a ≤ x := min'_le S x hx.2
    have hax' : a.val < x.val := by
      rcases lt_or_eq_of_le hax with h | h
      · exact h
      · exact absurd h.symm hx.1
    rw [mem_sdiff, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hdD
    apply hS a ha x hx.2 (fun h => hx.1 h.symm)
    refine ⟨fun h => hx.1 h.symm, ?_⟩
    have : Nat.dist a.val x.val = x.val - a.val := by unfold Nat.dist; omega
    rw [this]
    exact hdD
  have hinj : Set.InjOn (fun x : Fin n => x.val - a.val) (S.erase a) := by
    intro x hx y hy hxy
    simp only at hxy
    have h1 : a ≤ x := min'_le S x (mem_of_mem_erase hx)
    have h2 : a ≤ y := min'_le S y (mem_of_mem_erase hy)
    have h1' : a.val ≤ x.val := h1
    have h2' : a.val ≤ y.val := h2
    apply Fin.ext
    omega
  have h1 := card_le_card hsub
  rw [card_image_of_injOn hinj, card_erase_of_mem ha, card_sdiff_of_subset hD, Nat.card_Ico] at h1
  have hpos : 0 < S.card := card_pos.mpr hne
  omega

/-- A colouring with `c` colours forces `n ≤ c (n - k)`. -/
lemma lower (n k : ℕ) (D : Finset ℕ) (hD : D ⊆ Ico 1 n) (hk : D.card = k) (c : ℕ)
    (C : (distanceGraph n D).Coloring (Fin c)) : n ≤ c * (n - k) := by
  have hcard : ∀ i : Fin c, (univ.filter (fun v => C v = i)).card + k ≤ n := by
    intro i
    rw [← hk]
    apply indep_card n D hD
    intro a ha b hb _ hadj
    rw [mem_filter] at ha hb
    exact C.valid hadj (ha.2.trans hb.2.symm)
  have hsum : (univ : Finset (Fin n)).card =
      ∑ i : Fin c, (univ.filter (fun v => C v = i)).card :=
    card_eq_sum_card_fiberwise (fun v _ => mem_univ _)
  rw [card_univ, Fintype.card_fin] at hsum
  calc n = ∑ i : Fin c, (univ.filter (fun v => C v = i)).card := hsum
    _ ≤ ∑ _i : Fin c, (n - k) := sum_le_sum (fun i _ => by have := hcard i; omega)
    _ = c * (n - k) := by simp

/-- Every value `s` with `2 ≤ s ≤ k+1` and `n ≤ s (n-k)` is attained. -/
lemma construct (n k s : ℕ) (hkn : k < n) (hs2 : 2 ≤ s) (hsk : s ≤ k + 1)
    (hns : n ≤ s * (n - k)) :
    ∃ D : Finset ℕ, D ⊆ Ico 1 n ∧ D.card = k ∧
      (distanceGraph n D).chromaticNumber = (s : ℕ∞) := by
  set N := (Ico 1 n).filter (fun d => ¬ s ∣ d) with hN
  have hsub : Ico 1 s ⊆ N := by
    intro d hd
    rw [mem_Ico] at hd
    rw [hN, mem_filter, mem_Ico]
    refine ⟨⟨hd.1, by omega⟩, fun h => ?_⟩
    have := Nat.le_of_dvd (by omega) h
    omega
  have hNcard : k ≤ N.card := by
    have h1 := card_filter_add_card_filter_not (s := Ico 1 n) (p := fun d => s ∣ d)
    have h2 : ((Ico 1 n).filter (fun d => s ∣ d)).card = (n - 1) / s := by
      have : Ico 1 n = Ioc 0 (n - 1) := by
        ext x
        simp only [mem_Ico, mem_Ioc]
        omega
      rw [this, Nat.Ioc_filter_dvd_card_eq_div]
    have h3 : (n - 1) / s < n - k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : s * (n - k) = (n - k) * s := Nat.mul_comm _ _
      omega
    rw [Nat.card_Ico] at h1
    rw [hN]
    omega
  obtain ⟨D, hD1, hD2, hDc⟩ := exists_subsuperset_card_eq hsub (by rw [Nat.card_Ico]; omega) hNcard
  refine ⟨D, hD2.trans (filter_subset _ _), hDc, ?_⟩
  apply le_antisymm
  · apply SimpleGraph.Colorable.chromaticNumber_le
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % s, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro v w hadj heq
    have hdN := hD2 hadj.2
    rw [hN, mem_filter] at hdN
    apply hdN.2
    have hm : v.val % s = w.val % s := by
      have := congrArg Fin.val heq
      simpa using this
    unfold Nat.dist
    rcases le_total v.val w.val with h | h
    · have e : v.val - w.val = 0 := by omega
      rw [e, zero_add]
      exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm.symm)
    · have e : w.val - v.val = 0 := by omega
      rw [e, add_zero]
      exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)
  · have hsn : s ≤ n := by omega
    set T : Finset (Fin n) := (univ : Finset (Fin s)).map (Fin.castLEEmb hsn) with hT
    have hTc : T.card = s := by rw [hT, card_map, card_univ, Fintype.card_fin]
    have hcl : (distanceGraph n D).IsClique (T : Set (Fin n)) := by
      intro x hx y hy hxy
      rw [hT, coe_map, Set.mem_image] at hx hy
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨j, -, rfl⟩ := hy
      refine ⟨hxy, hD1 ?_⟩
      rw [mem_Ico]
      have hij : i.val ≠ j.val := fun h => hxy (congrArg _ (Fin.ext h))
      have hi := i.2
      have hj := j.2
      simp only [Fin.castLEEmb_apply, Fin.val_castLE]
      unfold Nat.dist
      omega
    have := hcl.card_le_chromaticNumber
    rw [hTc] at this
    exact this

theorem main (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    Prove2MeBabaiPathSpectrum.spectrum n k = Set.Icc ⌈(n : ℚ) / (n - k : ℕ)⌉₊ (k + 1) := by
  have hnk : 0 < n - k := by omega
  have hceil : ∀ c : ℕ, ⌈(n : ℚ) / ((n - k : ℕ) : ℚ)⌉₊ ≤ c ↔ n ≤ c * (n - k) := by
    intro c
    rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hnk)]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  ext r
  simp only [Prove2MeBabaiPathSpectrum.spectrum, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨D, hD, hDc, hχ⟩
    have hcol := colorable_le n D k hDc.le
    have hle : (r : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := hχ ▸ hcol.chromaticNumber_le
    refine ⟨?_, by exact_mod_cast hle⟩
    rw [hceil]
    have : (distanceGraph n D).Colorable r := by
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hχ]
    obtain ⟨C⟩ := this
    exact lower n k D hD hDc r C
  · rintro ⟨h1, h2⟩
    rw [hceil] at h1
    have hs2 : 2 ≤ r := by
      by_contra h
      push Not at h
      interval_cases r <;> simp at h1 <;> omega
    exact construct n k r hkn hs2 h2 h1

end BabaiSol

theorem solution (n k : ℕ) (_hn : 2 ≤ n) (_hk : 1 ≤ k) (_hkn : k < n) :
    Prove2MeBabaiPathSpectrum.spectrum n k = Set.Icc ⌈(n : ℚ) / (n-k : ℕ)⌉₊ (k+1) :=
  BabaiSol.main n k _hn _hk _hkn

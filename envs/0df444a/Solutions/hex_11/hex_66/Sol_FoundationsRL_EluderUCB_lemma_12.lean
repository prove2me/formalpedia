-- Prove2me | solution 1 for FoundationsRL.EluderUCB.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:17:11.767829+00:00
-- url     : https://prove2.me/submissions/79e8a1f5-a065-43b2-97a7-2ecde0885271

import Mathlib
import Definitions.hex_d4.hex_cb.Def_FoundationsRL_EluderUCB_edimRaw
import Definitions.hex_29.hex_dd.Def_FoundationsRL_EluderUCB_width

open scoped ENNReal Classical

namespace L12aux
open FoundationsRL.EluderUCB

def IsChain {Act : Type*} (F : Set (Act → ℝ)) (fstar : Act → ℝ) (α : ℝ) (π : ℕ → Act)
    (B : Finset ℕ) : Prop :=
  ∀ j ∈ B, ∃ f ∈ F, α < |f (π j) - fstar (π j)| ∧
    ∑ i ∈ B.filter (· < j), (f (π i) - fstar (π i)) ^ 2 ≤ α ^ 2

lemma chain_card_le {Act : Type*} (F : Set (Act → ℝ)) (fstar : Act → ℝ) (α : ℝ) (π : ℕ → Act)
    (B : Finset ℕ) (h : IsChain F fstar α π B) :
    (B.card : ℕ∞) ≤ edimRaw F fstar α := by
  set e := B.orderEmbOfFin rfl with he
  have hel : IsElusiveSeq F fstar α (fun k : Fin B.card => π (e k)) := by
    intro t
    obtain ⟨f, hf, h1, h2⟩ := h (e t) (B.orderEmbOfFin_mem rfl t)
    refine ⟨f, hf, h1, ?_⟩
    calc ∑ i ∈ Finset.Iio t, (f (π (e i)) - fstar (π (e i))) ^ 2
        = ∑ i ∈ B.filter (· < e t), (f (π i) - fstar (π i)) ^ 2 := by
          apply Finset.sum_nbij (fun i => e i)
          · intro i hi
            simp only [Finset.mem_Iio] at hi
            simp only [Finset.mem_filter]
            exact ⟨B.orderEmbOfFin_mem rfl i, e.strictMono hi⟩
          · intro a _ b _ hab; exact e.injective hab
          · intro j hj
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
            have hr : j ∈ Set.range e := by
              rw [he, Finset.range_orderEmbOfFin]; exact hj.1
            obtain ⟨k, hk⟩ := hr
            refine ⟨k, ?_, hk⟩
            simp only [Finset.coe_Iio, Set.mem_Iio]
            rw [← hk] at hj; exact e.lt_iff_lt.mp hj.2
          · intro i _; rfl
      _ ≤ α ^ 2 := h2
  unfold edimRaw
  exact le_iSup_of_le B.card (le_iSup_of_le _ (le_iSup_of_le hel le_rfl))

/-- key step: a "good" index is independent of some fiber. -/
lemma key_step {Act : Type*} (F : Set (Act → ℝ)) (fstar : Act → ℝ) (α β : ℝ) (hα : 0 < α)
    (π : ℕ → Act) (N : ℕ) (hN : β / α ^ 2 < N) (j : ℕ)
    (hj : ∃ f ∈ F, ∑ i ∈ Finset.Ico 1 j, (f (π i) - fstar (π i)) ^ 2 ≤ β ∧
      α < f (π j) - fstar (π j))
    (S : Finset ℕ) (hS : ∀ i ∈ S, 1 ≤ i ∧ i < j) (c : ℕ → Fin N) :
    ∃ k : Fin N, ∃ f ∈ F, α < |f (π j) - fstar (π j)| ∧
      ∑ i ∈ S.filter (fun i => c i = k), (f (π i) - fstar (π i)) ^ 2 ≤ α ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hsum, hgt⟩ := hj
  have habs : α < |f (π j) - fstar (π j)| := lt_of_lt_of_le hgt (le_abs_self _)
  have hNpos : 0 < N := by
    have : (0 : ℝ) ≤ β / α ^ 2 := by
      by_contra hneg
      push Not at hneg
      -- β < 0 impossible: sum of squares ≤ β
      have h0 : 0 ≤ ∑ i ∈ Finset.Ico 1 j, (f (π i) - fstar (π i)) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have : β < 0 := by
        rcases lt_or_ge β 0 with h | h
        · exact h
        · exact absurd (div_nonneg h (sq_nonneg α)) (not_le.mpr hneg)
      linarith
    exact_mod_cast lt_of_le_of_lt this hN
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
  have hlt : ∑ _k : Fin N, α ^ 2 <
      ∑ k : Fin N, ∑ i ∈ S.filter (fun i => c i = k), (f (π i) - fstar (π i)) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne (fun k _ => hcon k f hf habs)
  rw [Finset.sum_fiberwise S c (fun i => (f (π i) - fstar (π i)) ^ 2)] at hlt
  have hsub : ∑ i ∈ S, (f (π i) - fstar (π i)) ^ 2 ≤
      ∑ i ∈ Finset.Ico 1 j, (f (π i) - fstar (π i)) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi; have := hS i hi; simp only [Finset.mem_Ico]; omega
    · intro i _ _; exact sq_nonneg _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hα2 : 0 < α ^ 2 := by positivity
  have : β < N * α ^ 2 := by rwa [div_lt_iff₀ hα2] at hN
  linarith

lemma partition {Act : Type*} (F : Set (Act → ℝ)) (fstar : Act → ℝ) (α β : ℝ) (hα : 0 < α)
    (π : ℕ → Act) (N : ℕ) (hN0 : 0 < N) (hN : β / α ^ 2 < N) :
    ∀ S : Finset ℕ, (∀ j ∈ S, 1 ≤ j ∧ ∃ f ∈ F,
        ∑ i ∈ Finset.Ico 1 j, (f (π i) - fstar (π i)) ^ 2 ≤ β ∧ α < f (π j) - fstar (π j)) →
      ∃ c : ℕ → Fin N, ∀ k : Fin N, IsChain F fstar α π (S.filter (fun i => c i = k)) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro _
    refine ⟨fun _ => ⟨0, hN0⟩, fun k j hj => ?_⟩
    simp at hj
  | insert m S' hlt ih =>
    intro hS
    obtain ⟨c', hc'⟩ := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
    obtain ⟨hm1, hmgood⟩ := hS m (Finset.mem_insert_self _ _)
    obtain ⟨k, f, hf, hfa, hfs⟩ := key_step F fstar α β hα π N hN m hmgood S'
      (fun i hi => ⟨(hS i (Finset.mem_insert_of_mem hi)).1, hlt i hi⟩) c'
    refine ⟨Function.update c' m k, fun k' j hj => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_insert] at hj
    obtain ⟨hjm | hjS, hjk⟩ := hj
    · subst hjm
      refine ⟨f, hf, hfa, le_of_eq_of_le ?_ hfs⟩
      simp only [Function.update_self] at hjk
      subst hjk
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hi | hi, hc⟩, hlt'⟩
        · omega
        · refine ⟨hi, ?_⟩
          rwa [Function.update_of_ne (by have := hlt i hi; omega)] at hc
      · rintro ⟨hi, hc⟩
        have := hlt i hi
        refine ⟨⟨Or.inr hi, ?_⟩, this⟩
        rwa [Function.update_of_ne (by omega)]
    · have hjm : j < m := hlt j hjS
      rw [Function.update_of_ne (by omega)] at hjk
      obtain ⟨g, hg, hga, hgs⟩ := hc' k' j (Finset.mem_filter.mpr ⟨hjS, hjk⟩)
      refine ⟨g, hg, hga, le_of_eq_of_le ?_ hgs⟩
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hi | hi, hc⟩, hlt'⟩
        · omega
        · refine ⟨⟨hi, ?_⟩, hlt'⟩
          rwa [Function.update_of_ne (by have := hlt i hi; omega)] at hc
      · rintro ⟨⟨hi, hc⟩, hlt'⟩
        refine ⟨⟨Or.inr hi, ?_⟩, hlt'⟩
        rwa [Function.update_of_ne (by have := hlt i hi; omega)]

end L12aux

open FoundationsRL.EluderUCB L12aux in
theorem solution {Act : Type*} (F : Set (Act → ℝ)) (fstar : Act → ℝ) (hfstar : fstar ∈ F)
    (β : ℝ) (hβ : 0 < β) (T : ℕ) (π : ℕ → Act) (α : ℝ) (hα : 0 < α) :
    ∑ t ∈ Finset.Icc 1 T, (if (α : EReal) < width F fstar β π t (π t) then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (β / α ^ 2 + 1) * (edimRaw F fstar α : ℝ≥0∞) := by
  set S := (Finset.Icc 1 T).filter (fun t => (α : EReal) < width F fstar β π t (π t)) with hSdef
  have hcount : ∑ t ∈ Finset.Icc 1 T,
      (if (α : EReal) < width F fstar β π t (π t) then (1 : ℝ≥0∞) else 0) = (S.card : ℝ≥0∞) := by
    rw [Finset.sum_boole]
  rw [hcount]
  set N := ⌊β / α ^ 2⌋₊ + 1 with hNdef
  have hN : β / α ^ 2 < N := by
    rw [hNdef]; push_cast; exact Nat.lt_floor_add_one _
  have hgood : ∀ j ∈ S, 1 ≤ j ∧ ∃ f ∈ F,
      ∑ i ∈ Finset.Ico 1 j, (f (π i) - fstar (π i)) ^ 2 ≤ β ∧ α < f (π j) - fstar (π j) := by
    intro j hj
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at hj
    refine ⟨hj.1.1, ?_⟩
    have h := hj.2
    unfold width at h
    rw [lt_iSup_iff] at h
    obtain ⟨f, hf⟩ := h
    rw [lt_iSup_iff] at hf
    obtain ⟨⟨hfF, hfs⟩, hfv⟩ := hf
    exact ⟨f, hfF, hfs, EReal.coe_lt_coe_iff.mp hfv⟩
  obtain ⟨c, hc⟩ := partition F fstar α β hα π N (by omega) hN S hgood
  have hcard : S.card = ∑ k : Fin N, (S.filter (fun i => c i = k)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ k : Fin N, ((S.filter (fun i => c i = k)).card : ℕ∞) ≤ edimRaw F fstar α :=
    fun k => chain_card_le F fstar α π _ (hc k)
  have hpos : ENNReal.ofReal (β / α ^ 2 + 1) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  rcases eq_or_ne (edimRaw F fstar α) ⊤ with htop | hlt
  · rw [htop]; simp [ENNReal.mul_top hpos]
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt
    rw [← hd] at hfib ⊢
    have hfib' : ∀ k : Fin N, (S.filter (fun i => c i = k)).card ≤ d := fun k => by
      have := hfib k; exact_mod_cast this
    have hSle : S.card ≤ N * d := by
      rw [hcard]
      calc ∑ k : Fin N, (S.filter (fun i => c i = k)).card ≤ ∑ _k : Fin N, d :=
            Finset.sum_le_sum (fun k _ => hfib' k)
        _ = N * d := by simp
    have hNle : (N : ℝ) ≤ β / α ^ 2 + 1 := by
      rw [hNdef]; push_cast
      have := Nat.floor_le (div_nonneg hβ.le (sq_nonneg α)); linarith
    calc (S.card : ℝ≥0∞) ≤ ((N * d : ℕ) : ℝ≥0∞) := by exact_mod_cast hSle
      _ = (N : ℝ≥0∞) * (d : ℝ≥0∞) := by push_cast; rfl
      _ ≤ ENNReal.ofReal (β / α ^ 2 + 1) * (d : ℝ≥0∞) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hNle
      _ = ENNReal.ofReal (β / α ^ 2 + 1) * (((d : ℕ∞) : ℝ≥0∞)) := by rfl

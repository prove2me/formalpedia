-- Prove2me | solution 1 for KeySchedules.Iterative.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:42:38.141187+00:00
-- url     : https://prove2.me/submissions/5fe317e3-e674-4f2d-b994-71ccb9b117f0

import Mathlib
import Definitions.hex_00.hex_bc.Def_KeySchedules_Iterative_Schedule

open KeySchedules.Iterative

lemma ks10_ncard_eq {S : Type} [Fintype S] {r : ℕ} (p : (Fin r → S) → Prop) [DecidablePred p] :
    {U : Fin r → S | p U}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]; simp

lemma ks10_card_graph {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} (i : Fin r)
    (g : ({k : Fin r // k ≠ i} → S) → S) :
    (Finset.univ.filter (fun U : Fin r → S => U i = g (fun k => U k.1))).card
      = Fintype.card S ^ (r - 1) := by
  rw [← Fintype.card_subtype]
  have e : {U : Fin r → S // U i = g (fun k => U k.1)} ≃ ({k : Fin r // k ≠ i} → S) :=
    { toFun := fun U k => U.1 k.1
      invFun := fun V => ⟨fun k => if h : k = i then g V else V ⟨k, h⟩, by
        beta_reduce; rw [dif_pos rfl]; congr 1; funext k; rw [dif_neg k.2]⟩
      left_inv := by
        rintro ⟨U, hU⟩
        ext k
        by_cases h : k = i
        · subst h; simp [hU]
        · simp [h]
      right_inv := by
        intro V
        ext ⟨k, hk⟩
        simp [hk] }
  rw [Fintype.card_congr e, Fintype.card_fun]
  congr 1
  simp [Fintype.card_subtype_compl]

lemma ks10_card_pair {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} (i j : Fin r) (hij : i ≠ j) :
    (Finset.univ.filter (fun U : Fin r → S => U i = U j)).card = Fintype.card S ^ (r - 1) :=
  ks10_card_graph i (fun V => V ⟨j, hij.symm⟩)

lemma ks10_card_const {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} (i : Fin r) (s : S) :
    (Finset.univ.filter (fun U : Fin r → S => U i = s)).card = Fintype.card S ^ (r - 1) :=
  ks10_card_graph i (fun _ => s)

lemma ks10_div {S : Type} [Fintype S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r) :
    ((Fintype.card S ^ (r - 1) : ℕ) : ℝ) / (Fintype.card S : ℝ) ^ r = 1 / (Fintype.card S : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  simp [pow_succ]

theorem solution {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (r : ℕ) (hr : 1 ≤ r)
    (s : S) :
    (∀ i j : Fin r, i ≠ j →
      ({U : Fin r → S | U i = U j}.ncard : ℝ) / (Fintype.card S : ℝ) ^ r
        = 1 / (Fintype.card S : ℝ)) ∧
    (∀ i : Fin r,
      ({U : Fin r → S | U i = s}.ncard : ℝ) / (Fintype.card S : ℝ) ^ r
        = 1 / (Fintype.card S : ℝ)) ∧
    ({U : Fin r → S | ¬ KeySchedules.Iterative.IsGood s U}.ncard : ℝ) / (Fintype.card S : ℝ) ^ r
      ≤ 2 * (r.choose 2 : ℝ) / (Fintype.card S : ℝ) ∧
    2 * (r.choose 2 : ℝ) / (Fintype.card S : ℝ)
      = (r : ℝ) * ((r : ℝ) - 1) / (Fintype.card S : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hch : 2 * (r.choose 2 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    rw [Nat.cast_choose_two]; ring
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_, by rw [hch]⟩
  · rw [ks10_ncard_eq, ks10_card_pair i j hij, ks10_div r hr]
  · rw [ks10_ncard_eq, ks10_card_const i s, ks10_div r hr]
  · rw [hch]
    classical
    let E : Fin r × Fin r → Finset (Fin r → S) := fun p =>
      if p.1 < p.2 then Finset.univ.filter (fun U => U p.1 = U p.2)
      else Finset.univ.filter (fun U => U p.2 = s)
    have hE : ∀ p ∈ (Finset.univ : Finset (Fin r)).offDiag, (E p).card = Fintype.card S ^ (r - 1) := by
      rintro ⟨a, b⟩ hp
      simp only [Finset.mem_offDiag] at hp
      simp only [E]
      split_ifs with h
      · exact ks10_card_pair a b hp.2.2
      · exact ks10_card_const b s
    have hsub : Finset.univ.filter (fun U : Fin r → S => ¬ IsGood s U)
        ⊆ (Finset.univ : Finset (Fin r)).offDiag.biUnion E := by
      intro U hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsGood, not_and_or,
        Function.Injective] at hU
      simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and, E]
      push Not at hU
      rcases hU with ⟨x, y, hxy, hne⟩ | ⟨x, y, hxy, hne⟩
      · wlog h : x < y generalizing x y
        · exact this y x hxy.symm hne.symm (lt_of_le_of_ne (not_lt.mp h) hne.symm)
        have hy0 : y.val ≠ 0 := by have := Fin.lt_def.mp h; omega
        unfold pathInputs at hxy
        rw [dif_neg hy0] at hxy
        by_cases hx0 : x.val = 0
        · rw [dif_pos hx0] at hxy
          refine ⟨(⟨r - 1, by omega⟩, ⟨y.val - 1, by omega⟩), ?_, ?_⟩
          · intro heq; simp only [Fin.mk.injEq] at heq; omega
          · have : ¬ (⟨r - 1, by omega⟩ : Fin r) < ⟨y.val - 1, by omega⟩ := by
              rw [Fin.lt_def]; simp only; omega
            simp only [this, if_false, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hxy.symm
        · rw [dif_neg hx0] at hxy
          have hlt : (⟨x.val - 1, by omega⟩ : Fin r) < ⟨y.val - 1, by omega⟩ := by
            rw [Fin.lt_def]; have := Fin.lt_def.mp h; simp only; omega
          refine ⟨(⟨x.val - 1, by omega⟩, ⟨y.val - 1, by omega⟩), hlt.ne, ?_⟩
          simp only [hlt, if_true, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hxy
      · rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨(x, y), hne, by simp [h, hxy]⟩
        · exact ⟨(y, x), hne.symm, by simp [h, hxy]⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    rw [Finset.sum_congr rfl hE, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hcard
    rw [ks10_ncard_eq, div_le_div_iff₀ (by positivity) hpos]
    have h2 : ((r * r - r : ℕ) : ℝ) = r * (r - 1) := by
      rw [Nat.cast_sub (Nat.le_mul_self r)]; push_cast; ring
    have hc : ((Finset.univ.filter (fun U : Fin r → S => ¬ IsGood s U)).card : ℝ)
        ≤ (r * (r - 1)) * (Fintype.card S : ℝ) ^ (r - 1) := by
      rw [← h2]; exact_mod_cast hcard
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hc
    calc _ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) - 1) * (Fintype.card S : ℝ) ^ m
          * (Fintype.card S : ℝ) := by gcongr
      _ = _ := by rw [pow_succ]; ring

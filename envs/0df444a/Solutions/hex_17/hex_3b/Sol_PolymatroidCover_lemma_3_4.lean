-- Prove2me | solution 1 for PolymatroidCover.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:28:36.890051+00:00
-- url     : https://prove2.me/submissions/ca893c08-9c55-4503-af73-671611b9200a

import Mathlib
import Definitions.hex_14.hex_43.Def_PolymatroidCover_IsDPolymatroid
import Definitions.hex_3b.hex_22.Def_PolymatroidCover_chiCirc
import Definitions.hex_31.hex_71.Def_PolymatroidCover_IsValidColoring
import Definitions.hex_8d.hex_34.Def_PolymatroidCover_IsValidSeq

open PolymatroidCover

theorem pc34_mem_foldr {n : ℕ} (l : List (Finset (Fin n))) (a : Fin n) :
    a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, a ∈ s := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

theorem pc34_addSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    addSet (L ++ [x]) j = if x.color = j then insert x.add (addSet L j) else addSet L j := by
  unfold addSet
  by_cases hc : x.color = j
  · ext y; simp [List.filter_append, hc]
  · simp [List.filter_append, hc]

theorem pc34_blockSet_snoc {n k : ℕ} (L : List (Layer n k)) (x : Layer n k) (j : Fin k) :
    blockSet (L ++ [x]) j = if x.color = j then blockSet L j ∪ x.block else blockSet L j := by
  unfold blockSet
  by_cases hc : x.color = j
  · ext y
    simp only [hc, if_true, Finset.mem_union, pc34_mem_foldr]
    simp [List.filter_append, hc, or_comm]
  · simp [List.filter_append, hc]

theorem pc34_step {n k : ℕ} (f : Finset (Fin n) → ℕ) (hloop : ∀ e : Fin n, 0 < f {e})
    (col : Fin k → Finset (Fin n)) (h : Fin n) (L : List (Layer n k)) (x : Layer n k)
    (hadd : IsAddingPair f h L x.add x.color)
    (hblk : IsBlockingSet f col L x.add x.color x.block) (hne : x.block.Nonempty)
    (ih : defic f (addSet L x.color ∪ blockSet L x.color) ≤ -((addSet L x.color).card : ℤ)) :
    defic f (addSet (L ++ [x]) x.color ∪ blockSet (L ++ [x]) x.color) ≤
      -((addSet (L ++ [x]) x.color).card : ℤ) := by
  rw [pc34_addSet_snoc, pc34_blockSet_snoc, if_pos rfl, if_pos rfl]
  set A := addSet L x.color
  set U := A ∪ blockSet L x.color with hU
  have hpa := hadd.2
  unfold marg at hpa
  rw [← hU] at hpa
  have hl := hloop x.add
  have haU : x.add ∉ U := by
    intro ha
    rw [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)] at hpa
    omega
  have haA : x.add ∉ A := fun ha => haU (Finset.mem_union_left _ ha)
  rw [← Finset.insert_eq] at hpa
  have hdi : defic f (insert x.add U) = defic f U := by
    unfold defic
    rw [Finset.sum_insert haU]
    linarith
  -- the minimizer value is ≤ value at ∅ = 0, and ≠ 0 by minimality
  have h0 : deficCond f x.block (insert x.add U) ≤ deficCond f ∅ (insert x.add U) :=
    hblk.2.1 ∅ (Finset.empty_subset _)
  have hz : deficCond f ∅ (insert x.add U) = 0 := by simp [deficCond]
  have hneq : deficCond f x.block (insert x.add U) ≠ 0 := by
    intro heq
    have := hblk.2.2 ∅ (Finset.empty_subset _) (by
      show deficCond f ∅ (insert x.add U) = deficCond f x.block (insert x.add U)
      rw [hz, heq])
    exact hne.ne_empty this.symm
  have hlt : deficCond f x.block (insert x.add U) ≤ -1 := by
    rw [hz] at h0; omega
  unfold deficCond at hlt
  have hset : insert x.add A ∪ (blockSet L x.color ∪ x.block) = x.block ∪ insert x.add U := by
    ext y; simp [hU]; tauto
  rw [hset, Finset.card_insert_of_notMem haA]
  push_cast
  linarith

theorem pc34_prefix {n k : ℕ} (f : Finset (Fin n) → ℕ) (hf0 : f ∅ = 0) (hloop : ∀ e : Fin n, 0 < f {e})
    (col : Fin k → Finset (Fin n)) (h : Fin n)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T) (j : Fin k) :
    ∀ t ≤ T.length, defic f (addSet (T.take t) j ∪ blockSet (T.take t) j) ≤
      -((addSet (T.take t) j).card : ℤ) := by
  intro t
  induction t with
  | zero => intro _; simp [addSet, blockSet, defic, hf0]
  | succ t ih =>
    intro ht
    have ht' : t < T.length := ht
    have ih := ih ht'.le
    rw [List.take_succ_eq_append_getElem ht']
    obtain ⟨hadd, hblk, hne⟩ := hT t ht'
    by_cases hc : (T[t]'ht').color = j
    · subst hc
      exact pc34_step f hloop col h _ _ hadd hblk hne ih
    · rw [pc34_addSet_snoc, pc34_blockSet_snoc, if_neg hc, if_neg hc]
      exact ih


theorem pc34_marg_le {n : ℕ} (f : Finset (Fin n) → ℕ) (hf : IsPolymatroid f)
    (a : Fin n) (Y : Finset (Fin n)) : marg f {a} Y ≤ f {a} := by
  unfold marg
  have := hf.2.2 Y {a}
  rw [Finset.union_comm] at this
  have h0 : f (Y ∩ {a}) ≥ 0 := Nat.zero_le _
  omega

theorem pc34_card_prefix {n k : ℕ} (f : Finset (Fin n) → ℕ)
    (col : Fin k → Finset (Fin n)) (h : Fin n)
    (T : List (Layer n k)) (hT : IsValidSeq f h col T) (j : Fin k) :
    ∀ t ≤ T.length, (addSet (T.take t) j).card ≤ (blockSet (T.take t) j).card ∧
      blockSet (T.take t) j ⊆ col j := by
  intro t
  induction t with
  | zero => intro _; simp [addSet, blockSet]
  | succ t ih =>
    intro ht
    have ht' : t < T.length := ht
    obtain ⟨ih1, ih2⟩ := ih ht'.le
    rw [List.take_succ_eq_append_getElem ht', pc34_addSet_snoc, pc34_blockSet_snoc]
    obtain ⟨_, hblk, hne⟩ := hT t ht'
    by_cases hc : (T[t]'ht').color = j
    · rw [if_pos hc, if_pos hc]
      have hsub := hblk.1
      rw [hc] at hsub
      have hdis : Disjoint (blockSet (T.take t) j) (T[t]'ht').block := by
        rw [Finset.disjoint_right]
        intro y hy
        exact (Finset.mem_sdiff.1 (hsub hy)).2
      refine ⟨?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdis]
        have := Finset.card_insert_le (T[t]'ht').add (addSet (T.take t) j)
        have := hne.card_pos
        omega
      · intro y hy
        rcases Finset.mem_union.1 hy with hy | hy
        · exact ih2 hy
        · exact (Finset.mem_sdiff.1 (hsub hy)).1
    · rw [if_neg hc, if_neg hc]
      exact ⟨ih1, ih2⟩

theorem pc34_blockSet_sub {n k : ℕ} (T : List (Layer n k)) (j : Fin k) :
    blockSet T j ⊆ blockUnion T := by
  intro y hy
  unfold blockSet at hy
  unfold blockUnion
  rw [pc34_mem_foldr] at hy ⊢
  obtain ⟨s, hs, hys⟩ := hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  exact ⟨x.block, List.mem_map.2 ⟨x, (List.mem_filter.1 hx).1, rfl⟩, hys⟩

theorem pc34_chi {n : ℕ} (f : Finset (Fin n) → ℕ) (U : Finset (Fin n)) (hU : 0 < f U) :
    (∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U)) ≤ (chiCirc f : ℤ) * (f U : ℤ) := by
  have h1 : ⌈(((∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U) : ℤ) : ℚ) / (f U : ℚ))⌉₊ ≤ chiCirc f :=
    Finset.le_sup (f := fun T => ⌈(((∑ e : Fin n, ((f {e} : ℤ) - marg f {e} T) : ℤ) : ℚ) /
      (f T : ℚ))⌉₊) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩)
  have h2 := Nat.le_ceil ((((∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U) : ℤ) : ℚ) / (f U : ℚ)))
  have h3 : (((∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U) : ℤ) : ℚ) / (f U : ℚ)) ≤
      (chiCirc f : ℚ) := le_trans h2 (by exact_mod_cast h1)
  have hpos : (0 : ℚ) < (f U : ℚ) := by exact_mod_cast hU
  rw [div_le_iff₀ hpos] at h3
  exact_mod_cast h3

theorem solution {n : ℕ} (d k : ℕ) (f : Finset (Fin n) → ℕ) (hf : IsDPolymatroid d f)
    (hloop : ∀ e : Fin n, 0 < f {e})
    (hk : (k : ℤ) = (2 * (d : ℤ) - 1) * (chiCirc f : ℤ) - (2 * (d : ℤ) - 2))
    (S : Finset (Fin n)) (col : Fin k → Finset (Fin n)) (hcol : IsValidColoring f S col)
    (h : Fin n) (hh : h ∉ S) (T : List (Layer n k)) (hT : IsValidSeq f h col T) :
    ∃ (a : Fin n) (j : Fin k), PolymatroidCover.IsAddingPair f h T a j := by
  obtain ⟨hp, hd⟩ := hf
  by_contra hno
  push Not at hno
  have hd1 : (1 : ℤ) ≤ d := by have := hd h; have := hloop h; omega
  -- χ° ≥ 1 from T = univ
  have hfu : 0 < f Finset.univ := lt_of_lt_of_le (hloop h) (hp.2.1 _ _ (Finset.subset_univ _))
  have hc1 : (1 : ℤ) ≤ chiCirc f := by
    have := pc34_chi f Finset.univ hfu
    have hz : ∀ e : Fin n, marg f {e} Finset.univ = 0 := by
      intro e; simp [marg, Finset.union_eq_right.2 (Finset.subset_univ ({e} : Finset (Fin n)))]
    simp only [hz, sub_zero] at this
    have hs : (f {h} : ℤ) ≤ ∑ e : Fin n, (f {e} : ℤ) :=
      Finset.single_le_sum (f := fun e => (f {e} : ℤ)) (fun e _ => by positivity)
        (Finset.mem_univ h)
    have hl : (0 : ℤ) < f {h} := by exact_mod_cast hloop h
    by_contra hlt
    push Not at hlt
    have h0 : (chiCirc f : ℤ) = 0 := by omega
    rw [h0, zero_mul] at this
    linarith
  set c : ℤ := (chiCirc f : ℤ) with hc
  have hk1 : (1 : ℤ) ≤ k := by rw [hk]; nlinarith
  set Z : Finset (Fin n) := insert h (Finset.univ.biUnion (fun j => blockSet T j)) with hZ
  have hBcol : ∀ j, blockSet T j ⊆ col j := by
    intro j
    have := (pc34_card_prefix f col h T hT j T.length le_rfl).2
    rwa [List.take_length] at this
  have hZcard : (Z.card : ℤ) = (∑ j : Fin k, ((blockSet T j).card : ℤ)) + 1 := by
    have hhn : h ∉ Finset.univ.biUnion (fun j => blockSet T j) := by
      intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hm
      apply hh
      rw [← hcol.2.1]
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hBcol j hj⟩
    rw [hZ, Finset.card_insert_of_notMem hhn, Finset.card_biUnion]
    · push_cast; ring
    · intro i _ j _ hij
      exact Disjoint.mono (hBcol i) (hBcol j) (hcol.1 i j hij)
  have hper : ∀ j : Fin k, (Z.card : ℤ) ≤ (k : ℤ) * ((blockSet T j).card : ℤ) := by
    intro j
    set A := addSet T j
    set B := blockSet T j
    set U := A ∪ B with hUdef
    have hU : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hU0
      apply hno h j ⟨Or.inr rfl, ?_⟩
      rw [← hUdef, hU0]
      simp [marg, hp.1]
    obtain ⟨u0, hu0⟩ := hU
    have hFpos : 0 < f U :=
      lt_of_lt_of_le (hloop u0) (hp.2.1 _ _ (Finset.singleton_subset_iff.2 hu0))
    have hchi := pc34_chi f U hFpos
    have hg0 : ∀ e, (0 : ℤ) ≤ (f {e} : ℤ) - marg f {e} U := fun e => by
      have := pc34_marg_le f hp e U; linarith
    have h1 : ∑ e ∈ U ∪ Z, ((f {e} : ℤ) - marg f {e} U) ≤
        ∑ e : Fin n, ((f {e} : ℤ) - marg f {e} U) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hg0 e)
    have h2 : ∑ e ∈ U ∪ Z, ((f {e} : ℤ) - marg f {e} U) =
        ∑ e ∈ U, ((f {e} : ℤ) - marg f {e} U) + ∑ e ∈ Z \ U, ((f {e} : ℤ) - marg f {e} U) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    have h3 : ∑ e ∈ U, ((f {e} : ℤ) - marg f {e} U) = ∑ e ∈ U, (f {e} : ℤ) := by
      apply Finset.sum_congr rfl
      intro e he
      have : ({e} : Finset (Fin n)) ∪ U = U := Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 he)
      simp [marg, this]
    have h4 : ((Z \ U).card : ℤ) ≤ ∑ e ∈ Z \ U, ((f {e} : ℤ) - marg f {e} U) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro e he
      have heZ := (Finset.mem_sdiff.1 he).1
      have hor : e ∈ blockUnion T ∨ e = h := by
        rcases Finset.mem_insert.1 heZ with rfl | hm
        · exact Or.inr rfl
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hm
          exact Or.inl (pc34_blockSet_sub T i hi)
      have hne : marg f {e} U ≠ (f {e} : ℤ) := fun heq => hno e j ⟨hor, heq⟩
      have := pc34_marg_le f hp e U
      push_cast
      omega
    have h5 : (Z.card : ℤ) ≤ ((Z \ U).card : ℤ) + (U.card : ℤ) := by
      have := Finset.card_le_card_sdiff_add_card (s := Z) (t := U)
      exact_mod_cast this
    have h33 : (f U : ℤ) ≤ (∑ e ∈ U, (f {e} : ℤ)) - (A.card : ℤ) := by
      have := pc34_prefix f hp.1 hloop col h T hT j T.length le_rfl
      rw [List.take_length] at this
      unfold defic at this
      linarith
    have hsd : (∑ e ∈ U, (f {e} : ℤ)) ≤ (d : ℤ) * (U.card : ℤ) := by
      have := Finset.sum_le_card_nsmul U (fun e => (f {e} : ℤ)) (d : ℤ)
        (fun e _ => by exact_mod_cast hd e)
      simpa [nsmul_eq_mul, mul_comm] using this
    have hUc : (U.card : ℤ) ≤ (A.card : ℤ) + (B.card : ℤ) := by
      exact_mod_cast Finset.card_union_le A B
    have hAB : (A.card : ℤ) ≤ (B.card : ℤ) := by
      have := (pc34_card_prefix f col h T hT j T.length le_rfl).1
      rw [List.take_length] at this
      exact_mod_cast this
    have hc0 : (0 : ℤ) ≤ c - 1 := by linarith
    have hd0 : (0 : ℤ) ≤ (d : ℤ) - 1 := by linarith
    have m1 := mul_le_mul_of_nonneg_left h33 hc0
    have m2 := mul_le_mul_of_nonneg_left hsd hc0
    have m3 := mul_le_mul_of_nonneg_left hUc (mul_nonneg hc0 (by linarith : (0 : ℤ) ≤ d))
    have m4 := mul_le_mul_of_nonneg_left hAB (mul_nonneg hc0 hd0)
    rw [hk]
    nlinarith
  have hsum : ∑ _j : Fin k, (Z.card : ℤ) ≤ ∑ j : Fin k, (k : ℤ) * ((blockSet T j).card : ℤ) :=
    Finset.sum_le_sum (fun j _ => hper j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul] at hsum
  nlinarith

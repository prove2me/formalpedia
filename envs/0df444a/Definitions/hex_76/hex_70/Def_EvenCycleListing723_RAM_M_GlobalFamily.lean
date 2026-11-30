-- Prove2me | Definitions.hex_76.hex_70.Def_EvenCycleListing723_RAM_M_GlobalFamily
-- name    : EvenCycleListing723_RAM_M_GlobalFamily
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:53:00.738034+00:00
-- url     : https://prove2.me/theorems/76701125-d03d-4e1a-a7d8-b180f9cac8a9
-- title:
--   The bit-position coloring family is perfect
-- statement:
--   Every sequence of $s=2k-1$ distinct vertices is colored $0,1,\dots,s-1$ by some row: choose at most $s-1$ separating bit positions and an arbitrary map from the resulting keys to colors.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_6d.hex_a4.Def_EvenCycleListing723_RAM_MathSpec

set_option autoImplicit false

/-!
# The coloring family: `T_family`
-/

namespace ECL
open EvenCycleListing723.Main M

/-! ## Mixed radix -/

theorem glb_radix (b d : ℕ → ℕ) (N : ℕ) (hd : ∀ j < N, d j < b j) :
    (∑ j ∈ Finset.range N, d j * ∏ i ∈ Finset.Ico (j + 1) N, b i) < ∏ i ∈ Finset.Ico 0 N, b i ∧
    ∀ j < N, ((∑ j ∈ Finset.range N, d j * ∏ i ∈ Finset.Ico (j + 1) N, b i) /
      ∏ i ∈ Finset.Ico (j + 1) N, b i) % b j = d j := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hd j (by omega))
    set c := ∑ j ∈ Finset.range N, d j * ∏ i ∈ Finset.Ico (j + 1) N, b i with hc
    have hbN : d N < b N := hd N (by omega)
    have hbpos : 0 < b N := by omega
    have hP : ∀ j ≤ N, ∏ i ∈ Finset.Ico j (N + 1), b i = (∏ i ∈ Finset.Ico j N, b i) * b N :=
      fun j hj => Finset.prod_Ico_succ_top hj b
    have hP1 : ∏ i ∈ Finset.Ico (N + 1) (N + 1), b i = 1 := by simp
    have hc' : ∑ j ∈ Finset.range (N + 1), d j * ∏ i ∈ Finset.Ico (j + 1) (N + 1), b i =
        d N + c * b N := by
      rw [Finset.sum_range_succ, hP1, mul_one, hc, Finset.sum_mul, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hP (j + 1) (by omega), mul_assoc]
    rw [hc']
    refine ⟨?_, ?_⟩
    · rw [hP 0 (by omega)]
      have : c + 1 ≤ ∏ i ∈ Finset.Ico 0 N, b i := ih1
      nlinarith
    · intro j hj
      rcases Nat.lt_or_ge j N with hjN | hjN
      · rw [hP (j + 1) (by omega), show (∏ i ∈ Finset.Ico (j + 1) N, b i) * b N =
          b N * ∏ i ∈ Finset.Ico (j + 1) N, b i from mul_comm _ _, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hbN, zero_add]
        exact ih2 j hjN
      · have hjN' : j = N := by omega
        subst hjN'
        rw [hP1, Nat.div_one, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbN]

/-! ## Binary keys -/

theorem glb_bits_lt (b : ℕ → Bool) (m : ℕ) :
    (∑ i ∈ Finset.range m, if b i then 2 ^ i else 0) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

theorem glb_bits_inj (b c : ℕ → Bool) (m : ℕ)
    (h : (∑ i ∈ Finset.range m, if b i then 2 ^ i else 0) =
      ∑ i ∈ Finset.range m, if c i then 2 ^ i else 0) : ∀ i < m, b i = c i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have h1 := glb_bits_lt b m
    have h2 := glb_bits_lt c m
    have hm : b m = c m := by
      cases hb : b m <;> cases hc : c m <;>
        simp only [hb, hc, Bool.false_eq_true, ↓reduceIte, add_zero] at h <;>
        first | rfl | omega
    have h' : (∑ i ∈ Finset.range m, if b i then 2 ^ i else 0) =
        ∑ i ∈ Finset.range m, if c i then 2 ^ i else 0 := by
      rw [hm] at h; omega
    intro i hi
    rcases Nat.lt_or_ge i m with him | him
    · exact ih h' i him
    · have : i = m := by omega
      subst this; exact hm

/-! ## Separating bit positions -/

theorem glb_sep (L : ℕ) : ∀ (S : Finset ℕ), (∀ x ∈ S, x < 2 ^ L) → S.Nonempty →
    ∃ P : Finset ℕ, P.card + 1 ≤ S.card ∧ (∀ p ∈ P, p < L) ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ p ∈ P, x.testBit p = y.testBit p) → x = y := by
  intro S
  induction hm : S.card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    intro hS hne
    by_cases hall : ∀ x ∈ S, ∀ y ∈ S, x = y
    · refine ⟨∅, ?_, by simp, fun x hx y hy _ => hall x hx y hy⟩
      have := hne.card_pos
      simp; omega
    · push Not at hall
      obtain ⟨x, hx, y, hy, hxy⟩ := hall
      have hex : ∃ p, x.testBit p ≠ y.testBit p := by
        by_contra hcon
        push Not at hcon
        exact hxy (Nat.eq_of_testBit_eq hcon)
      obtain ⟨p, hp⟩ := hex
      have hpL : p < L := by
        have key : ∀ z ∈ S, z.testBit p = true → p < L := by
          intro z hz ht
          have h1 := Nat.ge_two_pow_of_testBit ht
          have h2 := hS z hz
          have : 2 ^ p < 2 ^ L := by omega
          exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
        cases hxb : x.testBit p
        · have : y.testBit p = true := by rw [hxb] at hp; simpa using hp.symm
          exact key y hy this
        · exact key x hx hxb
      classical
      set S1 := S.filter fun z => z.testBit p = true with hS1
      set S2 := S.filter fun z => ¬ z.testBit p = true with hS2
      have hsum : S1.card + S2.card = m := by
        rw [← hm]; exact Finset.card_filter_add_card_filter_not _
      have hne12 : S1.Nonempty ∧ S2.Nonempty := by
        cases hxb : x.testBit p
        · have hyb : y.testBit p = true := by rw [hxb] at hp; simpa using hp.symm
          exact ⟨⟨y, Finset.mem_filter.2 ⟨hy, hyb⟩⟩, ⟨x, Finset.mem_filter.2 ⟨hx, by simp [hxb]⟩⟩⟩
        · have hyb : y.testBit p = false := by rw [hxb] at hp; simpa using hp.symm
          exact ⟨⟨x, Finset.mem_filter.2 ⟨hx, hxb⟩⟩, ⟨y, Finset.mem_filter.2 ⟨hy, by simp [hyb]⟩⟩⟩
      have hc1 := hne12.1.card_pos
      have hc2 := hne12.2.card_pos
      obtain ⟨P1, hP1c, hP1L, hP1s⟩ := ih S1.card (by omega) S1 rfl
        (fun z hz => hS z (Finset.mem_filter.1 hz).1) hne12.1
      obtain ⟨P2, hP2c, hP2L, hP2s⟩ := ih S2.card (by omega) S2 rfl
        (fun z hz => hS z (Finset.mem_filter.1 hz).1) hne12.2
      refine ⟨insert p (P1 ∪ P2), ?_, ?_, ?_⟩
      · have e1 := Finset.card_insert_le p (P1 ∪ P2)
        have e2 := Finset.card_union_le P1 P2
        omega
      · intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hpL
        · rcases Finset.mem_union.1 hq with hq | hq
          · exact hP1L q hq
          · exact hP2L q hq
      · intro a ha c hc hac
        have hpa : a.testBit p = c.testBit p := hac p (Finset.mem_insert_self _ _)
        by_cases hap : a.testBit p = true
        · have hcp : c.testBit p = true := by rw [← hpa]; exact hap
          exact hP1s a (Finset.mem_filter.2 ⟨ha, hap⟩) c (Finset.mem_filter.2 ⟨hc, hcp⟩)
            (fun q hq => hac q (Finset.mem_insert_of_mem (Finset.mem_union_left _ hq)))
        · have hcp : ¬ c.testBit p = true := by rw [← hpa]; exact hap
          exact hP2s a (Finset.mem_filter.2 ⟨ha, hap⟩) c (Finset.mem_filter.2 ⟨hc, hcp⟩)
            (fun q hq => hac q (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)))

/-! ## The family -/

theorem glb_blk_zero (kk L : ℕ) : blk kk L 0 = L ^ (sC kk - 1) * sC kk ^ (2 ^ (sC kk - 1)) := by
  unfold blk
  rw [← Finset.range_eq_Ico, nDig, Finset.prod_range_add]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => L), Finset.prod_const, Finset.card_range]
    intro i hi
    rw [Finset.mem_range] at hi
    unfold base; rw [if_pos hi]
  · rw [Finset.prod_congr rfl (g := fun _ => sC kk), Finset.prod_const, Finset.card_range]
    intro i _
    unfold base; rw [if_neg (by omega)]

theorem glb_famF_lt (kk L : ℕ) (hk : 2 ≤ kk) (ci v : ℕ) : famF kk L ci v < sC kk := by
  unfold famF colorOf extend
  rw [if_neg (by omega)]
  have hs : 0 < sC kk := by unfold sC; omega
  unfold base
  rw [if_neg (by omega)]
  exact Nat.mod_lt _ hs

theorem glb_perfect (n kk : ℕ) (hk : 2 ≤ kk) :
    Perfect kk (NFof kk n) (famF kk (Lof n)) (n := n) := by
  classical
  intro xs hlen hnd
  set s := sC kk with hs_def
  set L := Lof n with hL_def
  have hs3 : 3 ≤ s := by rw [hs_def]; unfold sC; omega
  have hns : s ≤ n := by
    have := hnd.length_le_card
    rw [Fintype.card_fin] at this; omega
  have hn2 : n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) n
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0] at hn2; simp at hn2; omega
    · exact h0
  -- the vertex values
  set S : Finset ℕ := (xs.map Fin.val).toFinset with hS_def
  have hSnd : (xs.map Fin.val).Nodup := hnd.map Fin.val_injective
  have hScard : S.card = s := by
    rw [hS_def, List.toFinset_card_of_nodup hSnd, List.length_map, hlen]
  have hSlt : ∀ x ∈ S, x < 2 ^ L := by
    intro x hx
    rw [hS_def, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact lt_of_lt_of_le v.isLt hn2
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos, hScard]; omega
  obtain ⟨P, hPc, hPL, hPs⟩ := glb_sep L S hSlt hSne
  -- positions
  set pos : ℕ → ℕ := fun i => P.toList.getD i 0 with hpos_def
  have hpos_lt : ∀ i, pos i < L := by
    intro i
    rw [hpos_def]
    simp only
    rcases Nat.lt_or_ge i P.toList.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact hPL _ (Finset.mem_toList.1 (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ hi]; omega
  have hpos_cover : ∀ p ∈ P, ∃ i < s - 1, pos i = p := by
    intro p hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hp)
    refine ⟨i, ?_, ?_⟩
    · rw [Finset.length_toList] at hi; omega
    · rw [hpos_def]; simp only; rw [List.getD_eq_getElem _ _ hi, hip]
  -- keys
  set key : ℕ → ℕ := fun v =>
    ∑ i ∈ Finset.range (s - 1), if Nat.testBit v (pos i) then 2 ^ i else 0 with hkey_def
  have hkey_lt : ∀ v, key v < 2 ^ (s - 1) := fun v => glb_bits_lt _ _
  have hkey_inj : ∀ x ∈ S, ∀ y ∈ S, key x = key y → x = y := by
    intro x hx y hy hxy
    have hb := glb_bits_inj (fun i => Nat.testBit x (pos i)) (fun i => Nat.testBit y (pos i))
      (s - 1) hxy
    apply hPs x hx y hy
    intro p hp
    obtain ⟨i, hi, rfl⟩ := hpos_cover p hp
    exact hb i hi
  have hmemS : ∀ v ∈ xs, v.val ∈ S := by
    intro v hv
    rw [hS_def, List.mem_toFinset]
    exact List.mem_map_of_mem hv
  set ks : List ℕ := xs.map fun v => key v.val with hks_def
  have hks_nd : ks.Nodup := by
    apply hnd.map_on
    intro a ha b hb hab
    exact Fin.ext (hkey_inj _ (hmemS a ha) _ (hmemS b hb) hab)
  set g : ℕ → ℕ := fun k => (ks.idxOf k) % s with hg_def
  have hg : ∀ i (h : i < xs.length), g (key (xs[i]).val) = i := by
    intro i h
    have hi' : i < ks.length := by rw [hks_def, List.length_map]; exact h
    have hidx : ks.idxOf (key (xs[i]).val) = i := by
      have h1 := hks_nd.idxOf_getElem i hi'
      have e : ks[i] = key (xs[i]).val := by simp [hks_def]
      rw [e] at h1; exact h1
    rw [hg_def]
    simp only
    rw [hidx]
    exact Nat.mod_eq_of_lt (by omega)
  -- the digit vector
  set d : ℕ → ℕ := fun j => if j < s - 1 then pos j else g (j - (s - 1)) with hd_def
  have hd_lt : ∀ j < nDig kk, d j < base kk L j := by
    intro j _
    rw [hd_def]; unfold base
    simp only
    split_ifs with h
    · exact hpos_lt j
    · rw [hg_def]; exact Nat.mod_lt _ (by omega)
  obtain ⟨hci_lt, hci_dig⟩ := glb_radix (base kk L) d (nDig kk) hd_lt
  set ci := ∑ j ∈ Finset.range (nDig kk), d j * ∏ i ∈ Finset.Ico (j + 1) (nDig kk), base kk L i
    with hci_def
  have hext : ∀ j < nDig kk, extend kk L (fun _ => 0) 0 ci j = d j := by
    intro j hj
    unfold extend
    rw [if_neg (by omega)]
    exact hci_dig j hj
  have hNF : NFof kk n = ∏ i ∈ Finset.Ico 0 (nDig kk), base kk L i := by
    rw [show (∏ i ∈ Finset.Ico 0 (nDig kk), base kk L i) = blk kk L 0 from rfl, glb_blk_zero]
    rfl
  have hnDig : nDig kk = (sC kk - 1) + 2 ^ (sC kk - 1) := rfl
  have hss : s = sC kk := hs_def
  refine ⟨ci, by rw [hNF]; exact hci_lt, ?_⟩
  intro i hi
  unfold famF colorOf
  have hsum : (∑ l ∈ Finset.range (sC kk - 1),
      if Nat.testBit (xs[i]).val (extend kk L (fun _ => 0) 0 ci l) then 2 ^ l else 0) =
      key (xs[i]).val := by
    rw [hkey_def]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mem_range] at hl
    have hl' : l < nDig kk := by rw [hnDig]; exact Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _)
    have e : extend kk L (fun _ => 0) 0 ci l = pos l := by
      rw [hext l hl', hd_def]; simp only
      rw [if_pos (by rw [hss]; omega)]
    simp only [e]
  rw [hsum]
  have hk1 : key (xs[i]).val < 2 ^ (sC kk - 1) := by rw [← hss]; exact hkey_lt (xs[i]).val
  have hidx : sC kk - 1 + key (xs[i]).val < nDig kk := by
    rw [hnDig]; exact Nat.add_lt_add_left hk1 _
  rw [hext _ hidx, hd_def]
  simp only
  rw [if_neg (by rw [hss]; omega), show sC kk - 1 + key (xs[i]).val - (s - 1) = key (xs[i]).val by
    rw [hss]; omega]
  exact hg i hi

theorem T_family_ok (n kk : ℕ) : T_family (n := n) kk := by
  intro hk
  refine ⟨glb_perfect n kk hk, fun ci v => glb_famF_lt kk (Lof n) hk ci v, ?_⟩
  rw [glb_blk_zero]
  rfl

end ECL



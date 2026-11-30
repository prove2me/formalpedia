-- Prove2me | Definitions.hex_73.hex_c3.Def_KCF_TBX_1
-- name    : KCF_TBX_1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:44:32.682957+00:00
-- url     : https://prove2.me/theorems/73c319fb-4fad-52ca-b526-1c9258ee82c4
-- title:
--   Two-block coloring I: decoding and inclusion–exclusion tables
-- statement:
--   Decoding of the two-block instance encoding (vertex count, adjacency bits, and for every color its flag and domain), the local re-indexing $\mathrm{pos}_S(v)=|\{u\in S: u<v\}|$ of a vertex set $S$, the side vertex sets $D_Q=\bigcup_{c\in Q}V_c$ and $D_R=\bigcup_{c\in R}V_c$, and the reduction of the two-block question to bit masks: $G$ has a valid coloring iff there is $x<2^{|D_Q|}$ such that every vertex outside $D_R$ lies in the set $X$ encoded by $x$, $G[X]$ is $Q$-colorable and $G[D_R\setminus X]$ is $R$-colorable. Also the first RAM routines of the inclusion–exclusion counter: bit operations, the independent-set table $\mathrm{ind}(Y)$ and the product table $\prod_j \mathrm{ind}(Y\cap D_j)$ over all masks $Y$.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2 that implements the algorithm of Theorem 3.7; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.3, Theorem 3.7 (Two-block restricted coloring), p. 11

import Mathlib
import Definitions.hex_58.hex_f6.Def_KCF_RAM_Lib
import Definitions.hex_62.hex_4f.Def_KColoringFaster_ListBootstrap_TwoBlock
import Definitions.hex_6b.hex_32.Def_KCF_Enc

section
open Classical Finset

namespace KColoringFaster.IE

def bits (Y : ℕ) : Finset ℕ := (range Y).filter fun i => Y.testBit i

theorem mem_bits {Y i : ℕ} : i ∈ bits Y ↔ Y.testBit i = true := by
  unfold bits; simp only [mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

theorem bits_subset_range {Y d : ℕ} (h : Y < 2 ^ d) : bits Y ⊆ range d := by
  intro i hi
  rw [mem_bits] at hi
  rw [mem_range]
  by_contra hc
  have := Nat.ge_two_pow_of_testBit hi
  have : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem testBit_add_two_pow (a i j : ℕ) (h : a.testBit i = false) :
    (a + 2 ^ i).testBit j = (a.testBit j || decide (i = j)) := by
  obtain ⟨q, r, hr, ha⟩ : ∃ q r, r < 2 ^ (i + 1) ∧ a = 2 ^ (i + 1) * q + r :=
    ⟨a / 2 ^ (i + 1), a % 2 ^ (i + 1), Nat.mod_lt _ (by positivity), (Nat.div_add_mod _ _).symm⟩
  have hri : r.testBit i = false := by
    have e := Nat.testBit_mul_two_pow_add_eq (2 * q) r i
    rw [show 2 ^ i * (2 * q) = 2 ^ (i + 1) * q by ring, ← ha, h] at e
    simpa using e.symm
  have hr' : r < 2 ^ i := by
    by_contra hc
    have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) hr
    rw [hri] at this; exact absurd this (by simp)
  have e1 : a = 2 ^ (i + 1) * q ||| r := by rw [ha]; exact Nat.two_pow_add_eq_or_of_lt hr q
  have e2 : a + 2 ^ i = 2 ^ (i + 1) * q ||| (2 ^ i ||| r) := by
    have h3 : r + 2 ^ i < 2 ^ (i + 1) := by rw [pow_succ]; omega
    have h4 : 2 ^ i ||| r = r + 2 ^ i := by
      rw [show 2 ^ i = 2 ^ i * 1 by ring, ← Nat.two_pow_add_eq_or_of_lt hr' 1]; ring
    rw [h4, ha, Nat.add_assoc, Nat.two_pow_add_eq_or_of_lt h3 q]
  rw [e2, e1]
  simp only [Nat.testBit_or, Nat.testBit_two_pow]
  cases r.testBit j <;> cases decide (i = j) <;> simp

theorem bits_add_two_pow {a i : ℕ} (h : a.testBit i = false) : bits (a + 2 ^ i) = insert i (bits a) := by
  ext j
  rw [mem_insert, mem_bits, mem_bits, testBit_add_two_pow a i j h, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> intro h1 <;> rcases h1 with h1 | h1 <;>
    first | exact Or.inl h1 | exact Or.inr h1 | exact Or.inl h1.symm | exact Or.inr h1.symm

theorem testBit_sub_two_pow {Y i : ℕ} (h : Y.testBit i = true) : (Y - 2 ^ i).testBit i = false := by
  have hle := Nat.ge_two_pow_of_testBit h
  have e : Y = 2 ^ i + (Y - 2 ^ i) := by omega
  have := Nat.testBit_two_pow_add_eq (Y - 2 ^ i) i
  rw [← e, h] at this
  cases hh : (Y - 2 ^ i).testBit i
  · rfl
  · rw [hh] at this; exact absurd this (by decide)

theorem bits_sub_two_pow {Y i : ℕ} (h : Y.testBit i = true) : bits (Y - 2 ^ i) = (bits Y).erase i := by
  have hle := Nat.ge_two_pow_of_testBit h
  have e := bits_add_two_pow (testBit_sub_two_pow h)
  rw [Nat.sub_add_cancel hle] at e
  rw [e, erase_insert]
  rw [mem_bits, testBit_sub_two_pow h]; simp

def mkb (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mkb b k + if b k then 2 ^ k else 0

theorem mkb_lt (b : ℕ → Bool) : ∀ k, mkb b k < 2 ^ k
  | 0 => by simp [mkb]
  | k + 1 => by
    have := mkb_lt b k
    simp only [mkb, pow_succ]; split_ifs <;> omega

theorem bits_mkb (b : ℕ → Bool) : ∀ k, bits (mkb b k) = (range k).filter fun i => b i
  | 0 => by simp [mkb, bits]
  | k + 1 => by
    simp only [mkb]
    split_ifs with hb
    · rw [bits_add_two_pow (Nat.testBit_lt_two_pow (mkb_lt b k)), bits_mkb b k, range_add_one,
        filter_insert, if_pos hb]
    · rw [Nat.add_zero, bits_mkb b k, range_add_one, filter_insert, if_neg hb]

variable (A : ℕ → ℕ → Prop)

def Indep (S : Finset ℕ) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ A u v

noncomputable def indC (S : Finset ℕ) : ℕ := (S.powerset.filter (Indep A)).card

theorem indC_insert (hsym : ∀ u v, A u v → A v u) (hirr : ∀ v, ¬ A v v) (S : Finset ℕ) (v : ℕ)
    (hv : v ∉ S) : indC A (insert v S) = indC A S + indC A (S.filter fun u => ¬ A v u) := by
  unfold indC
  rw [powerset_insert, filter_union, card_union_of_disjoint]
  · congr 1
    rw [filter_image]
    rw [card_image_of_injOn]
    · congr 1
      ext T
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hT, hI⟩
        refine ⟨fun u hu => ?_, fun a ha b hb => hI a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)⟩
        refine mem_filter.mpr ⟨hT hu, fun hA => hI v (mem_insert_self _ _) u (mem_insert_of_mem hu) hA⟩
      · rintro ⟨hT, hI⟩
        refine ⟨fun u hu => (mem_filter.mp (hT hu)).1, ?_⟩
        intro a ha b hb
        rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
        · rw [ha', hb']; exact hirr _
        · rw [ha']; exact (mem_filter.mp (hT hb')).2
        · rw [hb']; exact fun h => (mem_filter.mp (hT ha')).2 (hsym _ _ h)
        · exact hI a ha' b hb'
    · intro T hT T' hT' e
      have hT1 := (mem_filter.mp (mem_coe.mp hT)).1
      have hT1' := (mem_filter.mp (mem_coe.mp hT')).1
      rw [mem_powerset] at hT1 hT1'
      have h1 : v ∉ T := fun h => hv (hT1 h)
      have h2 : v ∉ T' := fun h => hv (hT1' h)
      try simp only at e
      rw [← erase_insert h1, e, erase_insert h2]
  · rw [disjoint_left]
    intro T h1 h2
    simp only [mem_filter, mem_powerset, mem_image] at h1 h2
    obtain ⟨⟨T', -, rfl⟩, -⟩ := h2
    exact hv (h1.1 (mem_insert_self _ _))

theorem indC_empty : indC A ∅ = 1 := by
  unfold indC
  rw [powerset_empty, filter_singleton, if_pos (by simp [Indep])]; rfl

variable (D : ℕ → Finset ℕ) (m : ℕ)

def Colorable (Y : Finset ℕ) : Prop :=
  ∃ col : ℕ → ℕ, (∀ v ∈ Y, col v < m ∧ v ∈ D (col v)) ∧ ∀ u ∈ Y, ∀ v ∈ Y, A u v → col u ≠ col v

noncomputable def tup (Y : Finset ℕ) : Finset (Fin m → Finset ℕ) :=
  Fintype.piFinset fun j : Fin m => (Y ∩ D j).powerset.filter (Indep A)

noncomputable def cnt (i : ℕ) (Y : Finset ℕ) : ℕ :=
  ((tup A D m Y).filter fun F => ∀ u ∈ Y, u < i → ∃ j, u ∈ F j).card

theorem cnt_zero (Y : Finset ℕ) : cnt A D m 0 Y = ∏ j ∈ range m, indC A (Y ∩ D j) := by
  unfold cnt tup
  rw [filter_true_of_mem (fun F _ u _ hu => absurd hu (Nat.not_lt_zero _)), Fintype.card_piFinset]
  rw [prod_range (fun j => indC A (Y ∩ D j))]
  rfl

theorem cnt_succ_of_not_mem (i : ℕ) (Y : Finset ℕ) (hi : i ∉ Y) :
    cnt A D m (i + 1) Y = cnt A D m i Y := by
  unfold cnt
  congr 1
  apply filter_congr
  intro F _
  constructor
  · exact fun h u hu hui => h u hu (by omega)
  · intro h u hu hui
    rcases Nat.lt_succ_iff_lt_or_eq.mp hui with h' | h'
    · exact h u hu h'
    · exact absurd (h' ▸ hu) hi

theorem tup_mono {Y Y' : Finset ℕ} (h : Y ⊆ Y') : tup A D m Y ⊆ tup A D m Y' := by
  intro F hF
  simp only [tup, Fintype.mem_piFinset, mem_filter, mem_powerset] at hF ⊢
  exact fun j => ⟨(hF j).1.trans (inter_subset_inter_right h), (hF j).2⟩

theorem cnt_succ_of_mem (i : ℕ) (Y : Finset ℕ) (hi : i ∈ Y) :
    cnt A D m (i + 1) Y + cnt A D m i (Y.erase i) = cnt A D m i Y := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext F
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hF, hc⟩ | ⟨hF, hc⟩)
      · exact ⟨hF, fun u hu hui => hc u hu (by omega)⟩
      · refine ⟨tup_mono A D m (erase_subset _ _) hF, fun u hu hui => hc u ?_ hui⟩
        exact mem_erase.mpr ⟨by omega, hu⟩
    · rintro ⟨hF, hc⟩
      by_cases hiF : ∃ j, i ∈ F j
      · left
        refine ⟨hF, fun u hu hui => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hui with h' | h'
        · exact hc u hu h'
        · exact h' ▸ hiF
      · right
        refine ⟨?_, fun u hu hui => hc u (mem_of_mem_erase hu) hui⟩
        simp only [tup, Fintype.mem_piFinset, mem_filter, mem_powerset] at hF ⊢
        intro j
        refine ⟨fun x hx => ?_, (hF j).2⟩
        have hx' := (hF j).1 hx
        refine mem_inter.mpr ⟨mem_erase.mpr ⟨?_, (mem_inter.mp hx').1⟩, (mem_inter.mp hx').2⟩
        rintro rfl; exact hiF ⟨j, hx⟩
  · rw [disjoint_left]
    intro F h1 h2
    simp only [mem_filter] at h1 h2
    obtain ⟨j, hj⟩ := h1.2 i hi (by omega)
    simp only [tup, Fintype.mem_piFinset, mem_filter, mem_powerset] at h2
    have := (h2.1 j).1 hj
    simp at this

theorem colorable_iff_cnt (i : ℕ) (Y : Finset ℕ) (hY : ∀ u ∈ Y, u < i) :
    Colorable A D m Y ↔ 0 < cnt A D m i Y := by
  unfold cnt
  rw [card_pos]
  constructor
  · rintro ⟨col, h1, h2⟩
    refine ⟨fun j : Fin m => Y.filter fun v => col v = (j : ℕ) ∧ v ∈ D j, ?_⟩
    rw [mem_filter]
    refine ⟨?_, fun u hu _ => ⟨⟨col u, (h1 u hu).1⟩, mem_filter.mpr ⟨hu, rfl, (h1 u hu).2⟩⟩⟩
    simp only [tup, Fintype.mem_piFinset, mem_filter, mem_powerset]
    refine fun j => ⟨fun v hv => ?_, ?_⟩
    · rw [mem_filter] at hv; exact mem_inter.mpr ⟨hv.1, hv.2.2⟩
    · intro a ha b hb hab
      rw [mem_filter] at ha hb
      exact h2 a ha.1 b hb.1 hab (ha.2.1.trans hb.2.1.symm)
  · rintro ⟨F, hF⟩
    simp only [mem_filter, tup, Fintype.mem_piFinset, mem_powerset] at hF
    obtain ⟨hF, hc⟩ := hF
    have hex : ∀ u ∈ Y, ∃ j : Fin m, u ∈ F j := fun u hu => hc u hu (hY u hu)
    refine ⟨fun u => if h : u ∈ Y then ((Classical.choose (hex u h) : Fin m) : ℕ) else 0, ?_, ?_⟩
    · intro v hv
      dsimp only
      rw [dif_pos hv]
      have hs := Classical.choose_spec (hex v hv)
      exact ⟨(Classical.choose (hex v hv)).2, (mem_inter.mp ((hF _).1 hs)).2⟩
    · intro u hu v hv hA he
      dsimp only at he
      rw [dif_pos hu, dif_pos hv] at he
      have e := Fin.ext he
      have hsu := Classical.choose_spec (hex u hu)
      have hsv := Classical.choose_spec (hex v hv)
      rw [e] at hsu
      exact (hF _).2 u hsu v hsv hA

end KColoringFaster.IE
end

section
open Classical

namespace KColoringFaster.IE
open CongruencyTU KColoringFaster.RAM

theorem bit_eval (a i : ℕ) :
    (a : ℤ) / ((2 ^ i : ℕ) : ℤ) % 2 = ((if a.testBit i then 1 else 0 : ℕ) : ℤ) := by
  have h : a / 2 ^ i % 2 = (if a.testBit i then 1 else 0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_lt (a / 2 ^ i) (show 0 < 2 by norm_num)
    by_cases h : a / 2 ^ i % 2 = 1
    · simp [h]
    · simp [h]; omega
  rw [← h]; norm_cast

def BITB (op : Ex) : St :=
  .seq (.asg 55 (.mod (.div (.v 50) (.v 54)) (.c 2)))
    (.seq (.asg 56 (.mod (.div (.v 51) (.v 54)) (.c 2)))
      (.seq (.asg 52 (.add (.v 52) (.mul (.v 54) op))) (.asg 54 (.mul (.c 2) (.v 54)))))

def BITOP (op : Ex) : St :=
  .seq (.asg 52 (.c 0)) (.seq (.asg 54 (.c 1)) (St.forL 53 (.v 40) (BITB op)))

def ANDE : Ex := .mul (.v 55) (.v 56)
def ANDNE : Ex := .mul (.v 55) (.sub (.c 1) (.v 56))

def BX (r : ℕ) : Prop := 52 ≤ r ∧ r ≤ 56

def OpOK (W : ℕ) (op : Ex) (f : Bool → Bool → Bool) : Prop :=
  op.depth ≤ 14 ∧ ∀ σ : ℕ → ℤ, ∀ x y : Bool, σ 55 = ((if x then 1 else 0 : ℕ) : ℤ) →
    σ 56 = ((if y then 1 else 0 : ℕ) : ℤ) → op.ok W σ ∧ op.eval σ = ((if f x y then 1 else 0 : ℕ) : ℤ)

theorem andE_ok (W : ℕ) (hW : 2 ≤ W) : OpOK W ANDE (fun x y => x && y) := by
  refine ⟨by simp [ANDE, Ex.depth], fun σ x y hx hy => ?_⟩
  have h4 : (4 : ℕ) ≤ 2 ^ W := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  simp only [ANDE, Ex.ok, Ex.eval, hx, hy]
  cases x <;> cases y <;> simp <;> omega

theorem andnE_ok (W : ℕ) (hW : 2 ≤ W) : OpOK W ANDNE (fun x y => x && !y) := by
  refine ⟨by simp [ANDNE, Ex.depth], fun σ x y hx hy => ?_⟩
  have h4 : (4 : ℕ) ≤ 2 ^ W := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  simp only [ANDNE, Ex.ok, Ex.eval, hx, hy]
  cases x <;> cases y <;> simp <;> omega

theorem bitop_ht (W : ℕ) (op : Ex) (f : Bool → Bool → Bool) (hop : OpOK W op f) (σ0 : ℕ → ℤ)
    (a b d : ℕ) (h40 : σ0 40 = d) (h50 : σ0 50 = a) (h51 : σ0 51 = b)
    (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hd : 4 * 2 ^ d ≤ 2 ^ W) :
    SHT W (BITOP op) (· = σ0)
      (fun σ => (∀ r, ¬ BX r → σ r = σ0 r) ∧
        σ 52 = ((mkb (fun i => f (a.testBit i) (b.testBit i)) d : ℕ) : ℤ))
      (2 + (2 + forCost d 1 (BITB op).cost)) := by
  obtain ⟨hopd, hop⟩ := hop
  have hW2 : 4 ≤ 2 ^ W := by have := Nat.one_le_two_pow (n := d); omega
  set g : ℕ → Bool := fun i => f (a.testBit i) (b.testBit i) with hg
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun k σ => (∀ r, ¬ BX r → σ r = σ0 r) ∧
    σ 52 = ((mkb g k : ℕ) : ℤ) ∧ σ 54 = ((2 ^ k : ℕ) : ℤ)
  have hloop : SHT W (St.forL 53 (.v 40) (BITB op)) (Inv 0) (fun σ => Inv d σ ∧ σ 53 = d)
      (forCost d 1 (BITB op).cost) := by
    have hd' : d + 2 < 2 ^ W := by have := Nat.lt_two_pow_self (n := d); omega
    apply SHT.forL d Inv (by norm_num) (by simp [Ex.depth]) hd'
      (fun σ hσ => ⟨fun r hr => by rw [Function.update_of_ne (by simp only [BX] at hr; omega)]; exact hσ.1 r hr,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hσ.1 40 (by simp [BX])]; exact h40⟩)
      (fun j σ z hσ => ⟨fun r hr => by rw [Function.update_of_ne (by simp only [BX] at hr; omega)]; exact hσ.1 r hr,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2⟩)
    intro k hk
    apply SHT.seq (R := fun σ => (Inv k σ ∧ σ 53 = k) ∧ σ 55 = ((if a.testBit k then 1 else 0 : ℕ) : ℤ))
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨hfr, h52, h54⟩, h53⟩
      have e : Ex.eval σ (.mod (.div (.v 50) (.v 54)) (.c 2)) = ((if a.testBit k then 1 else 0 : ℕ) : ℤ) := by
        simp only [Ex.eval]; rw [hfr 50 (by simp [BX]), h50, h54]; exact bit_eval a k
      refine ⟨by norm_num, ?_, ?_⟩
      · simp only [Ex.ok]
        refine ⟨⟨by norm_num, by norm_num, ?_⟩, by simp; omega, ?_⟩
        · simp only [Ex.eval]; rw [hfr 50 (by simp [BX]), h50, h54, ← Int.natCast_div, Int.natAbs_natCast]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) ha
        · show (Ex.eval σ (.mod (.div (.v 50) (.v 54)) (.c 2))).natAbs < _
          rw [e, Int.natAbs_natCast]; split_ifs <;> omega
      · rw [e]
        refine ⟨⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩, Function.update_self ..⟩
        · rw [Function.update_of_ne (by simp only [BX] at hr; omega)]; exact hfr r hr
        · rw [Function.update_of_ne (by norm_num)]; exact h52
        · rw [Function.update_of_ne (by norm_num)]; exact h54
        · rw [Function.update_of_ne (by norm_num)]; exact h53
    apply SHT.seq (R := fun σ => ((Inv k σ ∧ σ 53 = k) ∧ σ 55 = ((if a.testBit k then 1 else 0 : ℕ) : ℤ)) ∧
      σ 56 = ((if b.testBit k then 1 else 0 : ℕ) : ℤ))
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨hfr, h52, h54⟩, h53⟩, h55⟩
      have e : Ex.eval σ (.mod (.div (.v 51) (.v 54)) (.c 2)) = ((if b.testBit k then 1 else 0 : ℕ) : ℤ) := by
        simp only [Ex.eval]; rw [hfr 51 (by simp [BX]), h51, h54]; exact bit_eval b k
      refine ⟨by norm_num, ?_, ?_⟩
      · simp only [Ex.ok]
        refine ⟨⟨by norm_num, by norm_num, ?_⟩, by simp; omega, ?_⟩
        · simp only [Ex.eval]; rw [hfr 51 (by simp [BX]), h51, h54, ← Int.natCast_div, Int.natAbs_natCast]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) hb
        · show (Ex.eval σ (.mod (.div (.v 51) (.v 54)) (.c 2))).natAbs < _
          rw [e, Int.natAbs_natCast]; split_ifs <;> omega
      · rw [e]
        refine ⟨⟨⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩, ?_⟩, Function.update_self ..⟩
        · rw [Function.update_of_ne (by simp only [BX] at hr; omega)]; exact hfr r hr
        · rw [Function.update_of_ne (by norm_num)]; exact h52
        · rw [Function.update_of_ne (by norm_num)]; exact h54
        · rw [Function.update_of_ne (by norm_num)]; exact h53
        · rw [Function.update_of_ne (by norm_num)]; exact h55
    have hk1 : 2 ^ (k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hmk := mkb_lt g (k + 1)
    apply SHT.seq (R := fun σ => (∀ r, ¬ BX r → σ r = σ0 r) ∧ σ 52 = ((mkb g (k + 1) : ℕ) : ℤ) ∧
      σ 53 = k ∧ σ 54 = ((2 ^ k : ℕ) : ℤ))
    · apply SHT.asg (by simp [Ex.depth]; omega)
      rintro σ ⟨⟨⟨⟨hfr, h52, h54⟩, h53⟩, h55⟩, h56⟩
      obtain ⟨hok, hev⟩ := hop σ _ _ h55 h56
      have e : Ex.eval σ (.add (.v 52) (.mul (.v 54) op)) = ((mkb g (k + 1) : ℕ) : ℤ) := by
        simp only [Ex.eval, h52, h54, hev, mkb]
        push_cast
        simp only [hg]
        split_ifs <;> push_cast <;> ring
      refine ⟨by norm_num, ?_, ?_⟩
      · simp only [Ex.ok]
        refine ⟨by norm_num, ⟨by norm_num, hok, ?_⟩, ?_⟩
        · simp only [Ex.eval, h54, hev]; rw [← Nat.cast_mul, Int.natAbs_natCast]
          have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          split_ifs <;> simp <;> omega
        · show (Ex.eval σ (.add (.v 52) (.mul (.v 54) op))).natAbs < _
          rw [e, Int.natAbs_natCast]; omega
      · rw [e]
        refine ⟨fun r hr => ?_, Function.update_self .., ?_, ?_⟩
        · rw [Function.update_of_ne (by simp only [BX] at hr; omega)]; exact hfr r hr
        · rw [Function.update_of_ne (by norm_num)]; exact h53
        · rw [Function.update_of_ne (by norm_num)]; exact h54
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨hfr, h52, h53, h54⟩
      refine ⟨by norm_num, ?_, ?_⟩
      · simp only [Ex.ok, Ex.eval, h54]
        refine ⟨by simp; omega, by norm_num, ?_⟩
        rw [show (2 : ℤ) * ((2 ^ k : ℕ) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        omega
      · refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
        · rw [Function.update_of_ne (by simp only [BX] at hr; omega)]; exact hfr r hr
        · rw [Function.update_of_ne (by norm_num)]; exact h52
        · simp only [Function.update_self, Ex.eval, h54]; push_cast; ring
        · rw [Function.update_of_ne (by norm_num)]; exact h53
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW2
  have h1 : SHT W (.asg 52 (.c 0)) (· = σ0) (fun σ => (∀ r, ¬ BX r → σ r = σ0 r) ∧ σ 52 = 0) (1 + 1) := by
    apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst hσ
    refine ⟨by norm_num, by simp [Ex.ok], fun r hr => ?_, by simp [Ex.eval]⟩
    rw [Function.update_of_ne (by simp only [BX] at hr; omega)]
  have h2 : SHT W (.asg 54 (.c 1)) (fun σ => (∀ r, ¬ BX r → σ r = σ0 r) ∧ σ 52 = 0) (Inv 0) (1 + 1) := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hfr, h52⟩
    refine ⟨by norm_num, by simp [Ex.ok, hW0], fun r hr => ?_, ?_, by simp [Ex.eval]⟩
    · rw [Function.update_of_ne (by simp only [BX] at hr; omega)]; exact hfr r hr
    · rw [Function.update_of_ne (by norm_num), h52]; simp [mkb]
  have := SHT.seq h1 (SHT.seq h2 hloop)
  exact (this.mono (fun _ h => h) (fun σ h => ⟨h.1.1, h.1.2.1⟩) le_rfl).cost_le (by simp [Ex.size])

end KColoringFaster.IE
end

section
open Classical

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

variable (I : TwoBlockInstance)

def Pl : List ℕ := I.P.sort (· ≤ ·)
def np : ℕ := I.P.card
def colK (k : ℕ) : ℕ := (Pl I).getD k 0
def flK (k : ℕ) : ℕ := if colK I k ∈ I.Q then 1 else 0

def VC (c : ℕ) : Finset ℕ := (I.V c).map Fin.valEmbedding
def VK (k : ℕ) : Finset ℕ := VC I (colK I k)
def szK (k : ℕ) : ℕ := (VK I k).card
def elK (k t : ℕ) : ℕ := ((VK I k).sort (· ≤ ·)).getD t 0
def offK (k : ℕ) : ℕ := 2 + I.n * I.n + ∑ k' ∈ Finset.range k, (3 + szK I k')
def adjT (i j : ℕ) : Prop := ∃ (hi : i < I.n) (hj : j < I.n), I.G.Adj ⟨i, hi⟩ ⟨j, hj⟩

theorem length_Pl : (Pl I).length = np I := by simp [Pl, np]

theorem list_eq_map_range {β : Type*} (l : List β) (d : β) :
    l = (List.range l.length).map (fun k => l.getD k d) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

def blk (c : ℕ) : List ℤ :=
  [(c : ℤ), if c ∈ I.Q then 1 else 0, ((VC I c).card : ℤ)] ++ ((VC I c).sort (· ≤ ·)).map (fun v : ℕ => (v : ℤ))

theorem length_blk (c : ℕ) : (blk I c).length = 3 + (VC I c).card := by
  simp [blk]; ring

theorem encTwoBlock_eq : encTwoBlock I = ((I.n : ℤ) :: adjBits I.G) ++
    (((np I : ℕ) : ℤ) :: (List.range (np I)).flatMap fun k => blk I (colK I k)) := by
  unfold encTwoBlock
  congr 2
  rw [show (List.range (np I)).flatMap (fun k => blk I (colK I k)) =
      ((List.range (Pl I).length).map (fun k => (Pl I).getD k 0)).flatMap (blk I) by
    rw [List.flatMap_map, length_Pl]; rfl, ← list_eq_map_range]
  unfold Pl
  congr 1; funext c
  simp only [blk, encVertexSet, VC, Finset.card_map]
  have hs : List.map (fun v : Fin I.n => (v : ℕ)) ((I.V c).sort (· ≤ ·)) = ((I.V c).map Fin.valEmbedding).sort (· ≤ ·) :=
    Finset.map_sort Fin.valEmbedding (I.V c) (· ≤ ·) (· ≤ ·) (fun a _ b _ => Fin.le_iff_val_le_val)
  rw [← hs, List.map_map]
  simp
  induction ((I.V c).sort (· ≤ ·)) <;> simp_all

theorem sum_blk (k : ℕ) : ∑ k' ∈ Finset.range k, (blk I (colK I k')).length = ∑ k' ∈ Finset.range k, (3 + szK I k') := by
  simp [length_blk, szK, VK]

theorem encTwoBlock_length : (encTwoBlock I).length = offK I (np I) := by
  rw [encTwoBlock_eq, List.length_append, List.length_cons, List.length_cons, length_adjBits,
    length_flatMap_range, sum_blk, offK]; ring

theorem tb_n : (encTwoBlock I).getD 0 0 = I.n := by rw [encTwoBlock_eq]; simp

theorem tb_adj (i j : ℕ) (hi : i < I.n) (hj : j < I.n) :
    (encTwoBlock I).getD (1 + i * I.n + j) 0 = if I.G.Adj ⟨i, hi⟩ ⟨j, hj⟩ then 1 else 0 := by
  rw [encTwoBlock_eq, List.getD_append _ _ _ _ (by
    simp only [List.length_cons, length_adjBits]; nlinarith)]
  rw [show 1 + i * I.n + j = (i * I.n + j) + 1 by ring, List.getD_cons_succ, adjBits_getD I.G i j hi hj]

theorem tb_np : (encTwoBlock I).getD (1 + I.n * I.n) 0 = np I := by
  rw [encTwoBlock_eq, List.getD_append_right _ _ _ _ (by simp [length_adjBits])]
  simp only [List.length_cons, length_adjBits]
  rw [show 1 + I.n * I.n - (I.n * I.n + 1) = 0 by omega]; simp

theorem tb_blk (k t : ℕ) (hk : k < np I) (ht : t < 3 + szK I k) :
    (encTwoBlock I).getD (offK I k + t) 0 = (blk I (colK I k)).getD t 0 := by
  rw [encTwoBlock_eq, List.getD_append_right _ _ _ _ (by
    simp only [List.length_cons, length_adjBits, offK]; omega)]
  simp only [List.length_cons, length_adjBits]
  rw [show offK I k + t - (I.n * I.n + 1) = (∑ k' ∈ Finset.range k, (blk I (colK I k')).length) + t + 1 by
    rw [sum_blk, offK]; omega, List.getD_cons_succ]
  exact getD_flatMap_range _ _ (np I) k t hk (by rw [length_blk]; simpa [szK, VK] using ht)

theorem tb_fl (k : ℕ) (hk : k < np I) : (encTwoBlock I).getD (offK I k + 1) 0 = flK I k := by
  rw [tb_blk I k 1 hk (by omega)]; simp [blk, flK]

theorem tb_sz (k : ℕ) (hk : k < np I) : (encTwoBlock I).getD (offK I k + 2) 0 = szK I k := by
  rw [tb_blk I k 2 hk (by omega)]; simp [blk, szK, VK]

theorem tb_el (k t : ℕ) (hk : k < np I) (ht : t < szK I k) :
    (encTwoBlock I).getD (offK I k + 3 + t) 0 = elK I k t := by
  rw [Nat.add_assoc, tb_blk I k (3 + t) hk (by omega)]
  simp only [blk, List.cons_append, List.nil_append, show 3 + t = t + 1 + 1 + 1 by omega, List.getD_cons_succ]
  rw [show (0:ℤ) = ((0:ℕ):ℤ) by rfl, List.getD_map]; rfl

theorem offK_succ (k : ℕ) : offK I (k + 1) = offK I k + 3 + szK I k := by
  simp [offK, Finset.sum_range_succ]; ring

end KColoringFaster.TB
end

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE

def posIn (S : Finset ℕ) (v : ℕ) : ℕ := (S.filter (· < v)).card

theorem posIn_lt {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) : posIn S v < S.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := mem_filter.mp (h hv); omega

theorem posIn_strict {S : Finset ℕ} {u v : ℕ} (hu : u ∈ S) (h : u < v) : posIn S u < posIn S v := by
  apply card_lt_card
  refine ⟨fun x hx => ?_, fun hs => ?_⟩
  · rw [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
  · have := mem_filter.mp (hs (mem_filter.mpr ⟨hu, h⟩)); omega

theorem posIn_inj {S : Finset ℕ} {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (h : posIn S u = posIn S v) : u = v := by
  rcases lt_trichotomy u v with h' | h' | h'
  · have := posIn_strict hu h'; omega
  · exact h'
  · have := posIn_strict hv h'; omega

theorem posIn_surj {S : Finset ℕ} {i : ℕ} (hi : i < S.card) : ∃ v ∈ S, posIn S v = i := by
  have := surj_on_of_inj_on_of_card_le (s := S) (t := range S.card) (fun v hv => posIn S v)
    (fun v hv => mem_range.mpr (posIn_lt hv)) (fun a b ha hb h => posIn_inj ha hb h) (by simp)
  obtain ⟨v, hv, e⟩ := this i (mem_range.mpr hi)
  exact ⟨v, hv, e.symm⟩

noncomputable def atIn (S : Finset ℕ) (i : ℕ) : ℕ := if h : ∃ v ∈ S, posIn S v = i then h.choose else 0

theorem atIn_spec {S : Finset ℕ} {i : ℕ} (hi : i < S.card) : atIn S i ∈ S ∧ posIn S (atIn S i) = i := by
  have h := posIn_surj hi
  unfold atIn; rw [dif_pos h]; exact h.choose_spec

theorem atIn_posIn {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) : atIn S (posIn S v) = v := by
  have := atIn_spec (posIn_lt hv)
  exact posIn_inj this.1 hv this.2

theorem posIn_succ (S : Finset ℕ) (v : ℕ) : posIn S (v + 1) = posIn S v + if v ∈ S then 1 else 0 := by
  unfold posIn
  have : S.filter (· < v + 1) = S.filter (· < v) ∪ S.filter (· = v) := by
    ext x; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  rw [this, card_union_of_disjoint (by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega)]
  congr 1
  split_ifs with h
  · rw [card_eq_one]; refine ⟨v, ?_⟩
    ext x; simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h' => h'.2
    · rintro rfl; exact ⟨h, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]; rintro x hx rfl; exact h hx

theorem posIn_of_subset {S : Finset ℕ} {n : ℕ} (h : S ⊆ range n) : posIn S n = S.card := by
  unfold posIn; congr 1
  rw [filter_true_of_mem]; intro x hx; exact mem_range.mp (h hx)

variable (I : TwoBlockInstance)

def SD (fl : ℕ) : Finset ℕ := ((range (np I)).filter fun k => flK I k = fl).biUnion (VK I)

theorem VK_sub (k : ℕ) : VK I k ⊆ range I.n := by
  intro v hv; simp only [VK, VC, mem_map, Fin.valEmbedding_apply] at hv
  obtain ⟨w, _, rfl⟩ := hv; exact mem_range.mpr w.isLt

theorem SD_sub (fl : ℕ) : SD I fl ⊆ range I.n := by
  intro v hv; simp only [SD, mem_biUnion] at hv; obtain ⟨k, _, hk⟩ := hv; exact VK_sub I k hk

def SideCol (fl : ℕ) (X : Finset ℕ) : Prop :=
  ∃ ψ : ℕ → ℕ, (∀ v ∈ X, ψ v < np I ∧ flK I (ψ v) = fl ∧ v ∈ VK I (ψ v)) ∧
    ∀ u ∈ X, ∀ v ∈ X, adjT I u v → ψ u ≠ ψ v

noncomputable def locA (fl : ℕ) (i j : ℕ) : Prop := adjT I (atIn (SD I fl) i) (atIn (SD I fl) j)
noncomputable def locD (fl : ℕ) (k : ℕ) : Finset ℕ :=
  (range (SD I fl).card).filter fun i => flK I k = fl ∧ atIn (SD I fl) i ∈ VK I k

theorem locA_symm (fl : ℕ) (i j : ℕ) (h : locA I fl i j) : locA I fl j i := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h2, h1, h3.symm⟩

theorem locA_irrefl (fl : ℕ) (i : ℕ) : ¬ locA I fl i i := by
  rintro ⟨h1, h2, h3⟩; exact h3.ne rfl

theorem side_col (fl : ℕ) (Y : Finset ℕ) (hY : Y ⊆ range (SD I fl).card) :
    Colorable (locA I fl) (locD I fl) (np I) Y ↔ SideCol I fl (Y.image (atIn (SD I fl))) := by
  constructor
  · rintro ⟨col, h1, h2⟩
    refine ⟨fun v => col (posIn (SD I fl) v), fun v hv => ?_, fun u hu v hv hA => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      have hs := atIn_spec (mem_range.mp (hY hi))
      show col _ < _ ∧ flK I (col _) = fl ∧ _ ∈ VK I (col _)
      rw [hs.2]
      obtain ⟨hc, hd⟩ := h1 i hi
      exact ⟨hc, (mem_filter.mp hd).2.1, (mem_filter.mp hd).2.2⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      show col _ ≠ col _
      rw [(atIn_spec (mem_range.mp (hY hi))).2, (atIn_spec (mem_range.mp (hY hj))).2]
      exact h2 i hi j hj hA
  · rintro ⟨ψ, h1, h2⟩
    refine ⟨fun i => ψ (atIn (SD I fl) i), fun v hv => ?_, fun u hu v hv hA => ?_⟩
    · obtain ⟨hc, hf, hd⟩ := h1 _ (mem_image_of_mem _ hv)
      exact ⟨hc, mem_filter.mpr ⟨hY hv, hf, hd⟩⟩
    · exact h2 _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv) hA

theorem colK_mem {k : ℕ} (hk : k < np I) : colK I k ∈ I.P := by
  have hk' : k < (Pl I).length := by rw [length_Pl]; exact hk
  unfold colK; rw [List.getD_eq_getElem _ _ hk']
  have := List.getElem_mem hk'
  unfold Pl at this; exact (Finset.mem_sort _).mp this

theorem colK_inj {k k' : ℕ} (hk : k < np I) (hk' : k' < np I) (h : colK I k = colK I k') : k = k' := by
  have h1 : k < (Pl I).length := by rw [length_Pl]; exact hk
  have h2 : k' < (Pl I).length := by rw [length_Pl]; exact hk'
  unfold colK at h; rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h

theorem colK_surj {c : ℕ} (hc : c ∈ I.P) : ∃ k < np I, colK I k = c := by
  have : c ∈ Pl I := by unfold Pl; exact (Finset.mem_sort _).mpr hc
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp this
  refine ⟨k, by rw [← length_Pl]; exact hk, ?_⟩
  unfold colK; rw [List.getD_eq_getElem _ _ hk, e]

theorem mem_VK {k v : ℕ} : v ∈ VK I k ↔ ∃ h : v < I.n, (⟨v, h⟩ : Fin I.n) ∈ I.V (colK I k) := by
  simp only [VK, VC, mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w.isLt, hw⟩
  · rintro ⟨h, hw⟩; exact ⟨_, hw, rfl⟩

theorem flK_one {k : ℕ} : flK I k = 1 ↔ colK I k ∈ I.Q := by
  unfold flK; split_ifs with h <;> simp [h]

theorem flK_zero {k : ℕ} : flK I k = 0 ↔ colK I k ∉ I.Q := by
  unfold flK; split_ifs with h <;> simp [h]

theorem mem_SD {fl v : ℕ} : v ∈ SD I fl ↔ ∃ k < np I, flK I k = fl ∧ v ∈ VK I k := by
  simp only [SD, mem_biUnion, mem_filter, mem_range]
  constructor
  · rintro ⟨k, ⟨hk, hf⟩, hv⟩; exact ⟨k, hk, hf, hv⟩
  · rintro ⟨k, hk, hf, hv⟩; exact ⟨k, ⟨hk, hf⟩, hv⟩

theorem yes_iff : I.Yes ↔ ∃ X ⊆ SD I 1, (∀ v < I.n, v ∉ SD I 0 → v ∈ X) ∧ SideCol I 1 X ∧
    SideCol I 0 (range I.n \ X) := by
  constructor
  · rintro ⟨φ, hφ, hpr⟩
    let idx : ℕ → ℕ := fun c => if h : ∃ k < np I, colK I k = c then h.choose else 0
    have hidx : ∀ c ∈ I.P, idx c < np I ∧ colK I (idx c) = c := by
      intro c hc
      have h := colK_surj I hc
      simp only [idx, dif_pos h]; exact h.choose_spec
    let φN : ℕ → ℕ := fun v => if h : v < I.n then φ ⟨v, h⟩ else 0
    have hφN : ∀ (v : ℕ) (h : v < I.n), φN v = φ ⟨v, h⟩ := fun v h => by simp [φN, h]
    let X : Finset ℕ := (range I.n).filter fun v => φN v ∈ I.Q
    let ψ : ℕ → ℕ := fun v => idx (φN v)
    have hψ : ∀ v (h : v < I.n), ψ v < np I ∧ colK I (ψ v) = φ ⟨v, h⟩ := fun v h => by
      have := hidx _ (hφ ⟨v, h⟩).1; simp only [ψ, hφN v h]; exact this
    have hvk : ∀ v (h : v < I.n), v ∈ VK I (ψ v) := fun v h => by
      rw [mem_VK]; exact ⟨h, by rw [(hψ v h).2]; exact (hφ ⟨v, h⟩).2⟩
    have hprop : ∀ u v, adjT I u v → ψ u ≠ ψ v := by
      rintro u v ⟨hu, hv, hA⟩ e
      have := hpr _ _ hA
      rw [← (hψ u hu).2, ← (hψ v hv).2, e] at this
      exact this rfl
    refine ⟨X, fun v hv => ?_, fun v hv hn => ?_, ⟨ψ, fun v hv => ?_, fun u _ v _ h => hprop u v h⟩,
      ⟨ψ, fun v hv => ?_, fun u _ v _ h => hprop u v h⟩⟩
    · obtain ⟨hvn, hq⟩ := mem_filter.mp hv
      have hvn' := mem_range.mp hvn
      rw [mem_SD]
      refine ⟨ψ v, (hψ v hvn').1, (flK_one I).mpr ?_, hvk v hvn'⟩
      rw [(hψ v hvn').2, ← hφN v hvn']; exact hq
    · by_contra hX
      apply hn
      rw [mem_SD]
      refine ⟨ψ v, (hψ v hv).1, (flK_zero I).mpr ?_, hvk v hv⟩
      rw [(hψ v hv).2, ← hφN v hv]
      exact fun hq => hX (mem_filter.mpr ⟨mem_range.mpr hv, hq⟩)
    · obtain ⟨hvn, hq⟩ := mem_filter.mp hv
      have hvn' := mem_range.mp hvn
      refine ⟨(hψ v hvn').1, (flK_one I).mpr ?_, hvk v hvn'⟩
      rw [(hψ v hvn').2, ← hφN v hvn']; exact hq
    · obtain ⟨hvn, hX⟩ := mem_sdiff.mp hv
      have hvn' := mem_range.mp hvn
      refine ⟨(hψ v hvn').1, (flK_zero I).mpr ?_, hvk v hvn'⟩
      rw [(hψ v hvn').2, ← hφN v hvn']
      exact fun hq => hX (mem_filter.mpr ⟨hvn, hq⟩)
  · rintro ⟨X, -, -, ⟨ψ1, h1, p1⟩, ⟨ψ0, h0, p0⟩⟩
    refine ⟨fun v => if (v : ℕ) ∈ X then colK I (ψ1 v) else colK I (ψ0 v), fun v => ?_, fun u v hA => ?_⟩
    · by_cases hv : (v : ℕ) ∈ X
      · dsimp only; rw [if_pos hv]
        obtain ⟨a, -, c⟩ := h1 v hv
        obtain ⟨_, hw⟩ := (mem_VK I).mp c
        exact ⟨colK_mem I a, by simpa using hw⟩
      · dsimp only; rw [if_neg hv]
        obtain ⟨a, -, c⟩ := h0 v (mem_sdiff.mpr ⟨mem_range.mpr v.isLt, hv⟩)
        obtain ⟨_, hw⟩ := (mem_VK I).mp c
        exact ⟨colK_mem I a, by simpa using hw⟩
    · have hadj : adjT I u v := ⟨u.isLt, v.isLt, hA⟩
      have mu : (u : ℕ) ∈ range I.n := mem_range.mpr u.isLt
      have mv : (v : ℕ) ∈ range I.n := mem_range.mpr v.isLt
      by_cases hu : (u : ℕ) ∈ X <;> by_cases hv : (v : ℕ) ∈ X <;> simp only [hu, hv, if_true, if_false]
      · intro e; exact p1 u hu v hv hadj (colK_inj I (h1 u hu).1 (h1 v hv).1 e)
      · intro e
        have a := (flK_one I).mp (h1 u hu).2.1
        have b := (flK_zero I).mp (h0 v (mem_sdiff.mpr ⟨mv, hv⟩)).2.1
        rw [e] at a; exact b a
      · intro e
        have a := (flK_one I).mp (h1 v hv).2.1
        have b := (flK_zero I).mp (h0 u (mem_sdiff.mpr ⟨mu, hu⟩)).2.1
        rw [← e] at a; exact b a
      · intro e
        exact p0 u (mem_sdiff.mpr ⟨mu, hu⟩) v (mem_sdiff.mpr ⟨mv, hv⟩) hadj
          (colK_inj I (h0 u (mem_sdiff.mpr ⟨mu, hu⟩)).1 (h0 v (mem_sdiff.mpr ⟨mv, hv⟩)).1 e)

theorem testBit_mkb (b : ℕ → Bool) (d i : ℕ) : (mkb b d).testBit i = (decide (i < d) && b i) := by
  have := congrArg (fun T => i ∈ T) (bits_mkb b d)
  simp only [mem_bits, mem_filter, mem_range, eq_iff_iff] at this
  cases h : (mkb b d).testBit i <;> cases h2 : b i <;> simp_all

theorem mkb_congr (b b' : ℕ → Bool) (d : ℕ) (h : ∀ i < d, b i = b' i) : mkb b d = mkb b' d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [mkb]; rw [ih (fun i hi => h i (by omega)), h d (by omega)]

theorem image_bits (S : Finset ℕ) (Y : ℕ) (hY : Y < 2 ^ S.card) :
    (bits Y).image (atIn S) = S.filter fun v => Y.testBit (posIn S v) := by
  ext v
  simp only [mem_image, mem_filter, mem_bits]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hil : i < S.card := mem_range.mp (bits_subset_range hY (mem_bits.mpr hi))
    have hs := atIn_spec hil
    exact ⟨hs.1, by rw [hs.2]; exact hi⟩
  · rintro ⟨hv, hb⟩
    exact ⟨posIn S v, hb, atIn_posIn hv⟩

def bX (x v : ℕ) : Bool := decide (v ∈ SD I 1) && x.testBit (posIn (SD I 1) v)

def Xof (x : ℕ) : Finset ℕ := (range I.n).filter fun v => bX I x v

noncomputable def yOf (x : ℕ) : ℕ := mkb (fun i => !bX I x (atIn (SD I 0) i)) (SD I 0).card

theorem Xof_eq (x : ℕ) (hx : x < 2 ^ (SD I 1).card) : (bits x).image (atIn (SD I 1)) = Xof I x := by
  rw [image_bits _ _ hx]
  ext v
  simp only [mem_filter, Xof, bX, mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨mem_range.mp (SD_sub I 1 h1), h1, h2⟩
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩

theorem yOf_lt (x : ℕ) : yOf I x < 2 ^ (SD I 0).card := mkb_lt _ _

theorem yOf_img (x : ℕ) : (bits (yOf I x)).image (atIn (SD I 0)) = SD I 0 \ Xof I x := by
  rw [image_bits _ _ (yOf_lt I x)]
  ext v
  simp only [mem_filter, mem_sdiff, yOf, testBit_mkb, Bool.and_eq_true, decide_eq_true_eq, Xof,
    mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨hv, -, hb⟩
    rw [atIn_posIn hv] at hb
    exact ⟨hv, fun h => by rw [h.2] at hb; exact absurd hb (by simp)⟩
  · rintro ⟨hv, hn⟩
    refine ⟨hv, posIn_lt hv, ?_⟩
    rw [atIn_posIn hv]
    cases h : bX I x v
    · rfl
    · exact absurd ⟨mem_range.mp (SD_sub I 0 hv), h⟩ hn

theorem yes_iff_mask : I.Yes ↔ ∃ x < 2 ^ (SD I 1).card, (∀ v < I.n, v ∉ SD I 0 → bX I x v = true) ∧
    Colorable (locA I 1) (locD I 1) (np I) (bits x) ∧
    Colorable (locA I 0) (locD I 0) (np I) (bits (yOf I x)) := by
  have hR : ∀ x, Colorable (locA I 0) (locD I 0) (np I) (bits (yOf I x)) ↔ SideCol I 0 (SD I 0 \ Xof I x) := by
    intro x
    rw [side_col I 0 _ (bits_subset_range (yOf_lt I x)), yOf_img]
  have hQ : ∀ x < 2 ^ (SD I 1).card, Colorable (locA I 1) (locD I 1) (np I) (bits x) ↔ SideCol I 1 (Xof I x) := by
    intro x hx
    rw [side_col I 1 _ (bits_subset_range hx), Xof_eq I x hx]
  have hcomp : ∀ x, (∀ v < I.n, v ∉ SD I 0 → bX I x v = true) → range I.n \ Xof I x = SD I 0 \ Xof I x := by
    intro x hv
    ext u
    simp only [mem_sdiff, mem_range, Xof, mem_filter, not_and]
    constructor
    · rintro ⟨hu, hn⟩
      refine ⟨?_, fun _ => hn hu⟩
      by_contra hc; exact hn hu (hv u hu hc)
    · rintro ⟨hu, hn⟩; exact ⟨mem_range.mp (SD_sub I 0 hu), hn⟩
  rw [yes_iff]
  constructor
  · rintro ⟨X, hXS, hval, hcQ, hcR⟩
    let x := mkb (fun i => decide (atIn (SD I 1) i ∈ X)) (SD I 1).card
    have hx : x < 2 ^ (SD I 1).card := mkb_lt _ _
    have hXx : Xof I x = X := by
      ext v
      simp only [Xof, mem_filter, mem_range, bX, x, testBit_mkb, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hv, _, hm⟩; rw [atIn_posIn hv] at hm; exact hm
      · intro hv
        have hs := hXS hv
        exact ⟨mem_range.mp (SD_sub I 1 hs), hs, posIn_lt hs, by rw [atIn_posIn hs]; exact hv⟩
    have hval' : ∀ v < I.n, v ∉ SD I 0 → bX I x v = true := by
      intro v hv hn
      have := hval v hv hn
      rw [← hXx] at this
      exact (mem_filter.mp this).2
    refine ⟨x, hx, hval', (hQ x hx).mpr (by rw [hXx]; exact hcQ), (hR x).mpr ?_⟩
    rw [← hcomp x hval', hXx]; exact hcR
  · rintro ⟨x, hx, hval, hcQ, hcR⟩
    refine ⟨Xof I x, fun v hv => ?_, fun v hv hn => mem_filter.mpr ⟨mem_range.mpr hv, hval v hv hn⟩,
      (hQ x hx).mp hcQ, by rw [hcomp x hval]; exact (hR x).mp hcR⟩
    simp only [Xof, mem_filter, bX, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2.1

end KColoringFaster.TB
end

section
open Classical Finset

namespace KColoringFaster.IE
open CongruencyTU KColoringFaster.RAM

structure IED where
  d : ℕ
  m : ℕ
  A : ℕ → ℕ → Prop
  D : ℕ → Finset ℕ
  NB : ℕ
  DM : ℕ
  IT : ℕ
  GT : ℕ
  TOP : ℕ

noncomputable def IED.nbM (e : IED) (u : ℕ) : ℕ := mkb (fun v => decide (e.A u v)) e.d
noncomputable def IED.dmM (e : IED) (j : ℕ) : ℕ := mkb (fun v => decide (v ∈ e.D j)) e.d

structure IEOk (W : ℕ) (e : IED) : Prop where
  hsym : ∀ u v, e.A u v → e.A v u
  hirr : ∀ v, ¬ e.A v v
  hD : ∀ j, e.D j ⊆ range e.d
  h1 : 200 ≤ e.NB
  h2 : e.NB + e.d ≤ e.DM
  h3 : e.DM + e.m ≤ e.IT
  h4 : e.IT + 2 ^ e.d ≤ e.GT
  h5 : e.GT + 2 ^ e.d ≤ e.TOP
  hW : 4 * (e.TOP + (2 ^ e.d) ^ (e.m + 1)) ≤ 2 ^ W

structure IEM (e : IED) (σ : ℕ → ℤ) : Prop where
  r40 : σ 40 = e.d
  r41 : σ 41 = e.NB
  r42 : σ 42 = e.m
  r43 : σ 43 = e.DM
  r44 : σ 44 = e.IT
  r45 : σ 45 = e.GT
  hnb : ∀ u < e.d, σ (e.NB + u) = e.nbM u
  hdm : ∀ j < e.m, σ (e.DM + j) = e.dmM j

theorem IEM.transfer {W : ℕ} {e : IED} {σ σ' : ℕ → ℤ} (h : IEM e σ)
    (hf : ∀ a, (40 ≤ a ∧ a ≤ 45) ∨ (e.NB ≤ a ∧ a < e.IT) → σ' a = σ a) (hok : IEOk W e) : IEM e σ' := by
  have := hok.h2; have := hok.h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun j hj => ?_⟩
  · rw [hf 40 (by omega)]; exact h.r40
  · rw [hf 41 (by omega)]; exact h.r41
  · rw [hf 42 (by omega)]; exact h.r42
  · rw [hf 43 (by omega)]; exact h.r43
  · rw [hf 44 (by omega)]; exact h.r44
  · rw [hf 45 (by omega)]; exact h.r45
  · rw [hf _ (by omega)]; exact h.hnb u hu
  · rw [hf _ (by omega)]; exact h.hdm j hj

theorem lt_two_pow_of_bits {Y v : ℕ} (h : bits Y ⊆ range v) : Y < 2 ^ v := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra hc
  have : i ∈ bits Y := mem_bits.mpr (by simpa using hc)
  have := mem_range.mp (h this)
  omega

theorem mkb_le_two_pow (b : ℕ → Bool) (k : ℕ) : mkb b k < 2 ^ k := mkb_lt b k

theorem ind_step {W : ℕ} (e : IED) (hok : IEOk W e) (v x : ℕ) (hv : v < e.d) (hx : x < 2 ^ v) :
    indC e.A (bits (2 ^ v + x)) =
      indC e.A (bits x) + indC e.A (bits (mkb (fun i => x.testBit i && !(e.nbM v).testBit i) e.d)) ∧
    mkb (fun i => x.testBit i && !(e.nbM v).testBit i) e.d < 2 ^ v := by
  have hxv : x.testBit v = false := Nat.testBit_lt_two_pow hx
  have hbx : bits x ⊆ range v := fun i hi => by
    rw [mem_bits] at hi; rw [mem_range]
    by_contra hc
    have := Nat.ge_two_pow_of_testBit hi
    have : 2 ^ v ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hvx : v ∉ bits x := fun h => by have := mem_range.mp (hbx h); omega
  have e1 : bits (mkb (fun i => x.testBit i && !(e.nbM v).testBit i) e.d) =
      (bits x).filter fun u => ¬ e.A v u := by
    rw [bits_mkb]
    ext i
    simp only [mem_filter, mem_range, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, mem_bits]
    constructor
    · rintro ⟨hi, h1, h2⟩
      refine ⟨h1, fun hA => ?_⟩
      have : i ∈ bits (e.nbM v) := by
        unfold IED.nbM; rw [bits_mkb]; simp [hi, hA]
      rw [mem_bits] at this; rw [this] at h2; exact absurd h2 (by simp)
    · rintro ⟨h1, h2⟩
      have hi : i < v := mem_range.mp (hbx (mem_bits.mpr h1))
      refine ⟨by omega, h1, ?_⟩
      cases h3 : (e.nbM v).testBit i
      · rfl
      · have : i ∈ bits (e.nbM v) := mem_bits.mpr h3
        unfold IED.nbM at this; rw [bits_mkb] at this; simp at this
        exact absurd this.2 h2
  refine ⟨?_, ?_⟩
  · rw [add_comm, bits_add_two_pow hxv, indC_insert e.A hok.hsym hok.hirr _ _ hvx, e1]
  · apply lt_two_pow_of_bits
    rw [e1]; exact (filter_subset _ _).trans hbx

theorem SHT_of_forall {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) Q T) : SHT W s P Q T :=
  fun σ hσ => h σ hσ σ rfl

def INDB1 : St := .seq (.asg 50 (.v 62)) (.asg 51 (.rd (.add (.v 41) (.v 60))))
def INDB2 : St := .wr (.add (.add (.v 44) (.v 61)) (.v 62))
  (.add (.rd (.add (.v 44) (.v 62))) (.rd (.add (.v 44) (.v 52))))
def INDB : St := .seq INDB1 (.seq (BITOP ANDNE) INDB2)
def INDO : St := .seq (St.forL 62 (.v 61) INDB) (.asg 61 (.mul (.c 2) (.v 61)))
def INDP : St := .seq (.wr (.v 44) (.c 1)) (.seq (.asg 61 (.c 1)) (St.forL 60 (.v 40) INDO))

def IX (e : IED) (a : ℕ) : Prop := (50 ≤ a ∧ a ≤ 62) ∨ (e.IT ≤ a ∧ a < e.IT + 2 ^ e.d)

theorem forCost_monoN {N N' S T : ℕ} (h : N ≤ N') : forCost N S T ≤ forCost N' S T := by
  unfold forCost; have := Nat.mul_le_mul_right (T + 4 + (1 + (S + 2)) + 2) h; omega

theorem indC_le (A : ℕ → ℕ → Prop) (S : Finset ℕ) (d : ℕ) (h : S ⊆ range d) : indC A S ≤ 2 ^ d := by
  unfold indC
  calc (S.powerset.filter (Indep A)).card ≤ S.powerset.card := card_filter_le _ _
    _ = 2 ^ S.card := card_powerset S
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by simpa using card_le_card h)

noncomputable def INDBc (d : ℕ) : ℕ := INDB1.cost + ((2 + (2 + forCost d 1 (BITB ANDNE).cost)) + INDB2.cost)

set_option maxHeartbeats 1000000 in
theorem indb_ht {W : ℕ} (e : IED) (hok : IEOk W e) (σ0 : ℕ → ℤ) (hM : IEM e σ0) (v x : ℕ)
    (hv : v < e.d) (hx : x < 2 ^ v) :
    SHT W INDB
      (fun σ => ((∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧ σ 61 = ((2 ^ v : ℕ) : ℤ) ∧
        ∀ X < 2 ^ v + x, σ (e.IT + X) = indC e.A (bits X)) ∧ σ 62 = x)
      (fun σ => ((∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧ σ 61 = ((2 ^ v : ℕ) : ℤ) ∧
        ∀ X < 2 ^ v + (x + 1), σ (e.IT + X) = indC e.A (bits X)) ∧ σ 62 = x)
      (INDBc e.d) := by
  have h1 := hok.h1; have h2 := hok.h2; have h3 := hok.h3; have h4 := hok.h4; have h5 := hok.h5
  have hW := hok.hW
  have hdW : 2 ^ e.d ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.le_self_pow (by omega) _
  have hv1 : 2 ^ (v + 1) ≤ 2 ^ e.d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hv2 : 2 ^ v + x < 2 ^ (v + 1) := by rw [pow_succ]; omega
  obtain ⟨hst, hlt⟩ := ind_step e hok v x hv hx
  set y := mkb (fun i => x.testBit i && !(e.nbM v).testBit i) e.d with hy
  have hnbv : e.nbM v < 2 ^ e.d := mkb_lt _ _

  have s1 : SHT W INDB1
      (fun σ => ((∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧ σ 61 = ((2 ^ v : ℕ) : ℤ) ∧
        ∀ X < 2 ^ v + x, σ (e.IT + X) = indC e.A (bits X)) ∧ σ 62 = x)
      (fun σ => ((∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧ σ 61 = ((2 ^ v : ℕ) : ℤ) ∧
        ∀ X < 2 ^ v + x, σ (e.IT + X) = indC e.A (bits X)) ∧ σ 62 = x ∧ σ 50 = x ∧
        σ 51 = e.nbM v) INDB1.cost := by
    apply SHT.of_wp (by simp [INDB1, St.dok, Ex.depth]) _ le_rfl
    rintro σ ⟨⟨hfr, h60, h61, htab⟩, h62⟩
    have hM' := hM.transfer (fun a ha => hfr a (by unfold IX; omega)) hok
    have hnb := hM'.hnb v hv
    have e1 : ((e.NB : ℤ) + (v : ℤ)).toNat = e.NB + v := by omega
    have hu : Function.update σ 50 (σ 62) (e.NB + v) = σ (e.NB + v) := Function.update_of_ne (by omega) _ _
    simp only [INDB1, wp, Ex.ok, Ex.eval, Function.update_self,
      Function.update_of_ne (show (62 : ℕ) ≠ 50 by norm_num), Function.update_of_ne (show (41 : ℕ) ≠ 50 by norm_num),
      Function.update_of_ne (show (60 : ℕ) ≠ 50 by norm_num), h60, hM'.r41, e1, hu, hnb, h62]
    refine ⟨by norm_num, by norm_num, by norm_num, ⟨⟨by norm_num, by norm_num, ?_⟩, by omega⟩,
      ⟨fun a ha => ?_, ?_, ?_, fun X hX => ?_⟩, ?_, ?_, ?_⟩
    · rw [← Nat.cast_add, Int.natAbs_natCast]; omega
    · unfold IX at ha
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hfr a (by unfold IX; omega)
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h60
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h61
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact htab X hX
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h62
    · rw [Function.update_of_ne (by norm_num), Function.update_self]
    · first | rw [Function.update_self] | (rw [Function.update_of_ne (by omega)]; exact hnb)

  have s2 : SHT W (BITOP ANDNE)
      (fun σ => ((∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧ σ 61 = ((2 ^ v : ℕ) : ℤ) ∧
        ∀ X < 2 ^ v + x, σ (e.IT + X) = indC e.A (bits X)) ∧ σ 62 = x ∧ σ 50 = x ∧
        σ 51 = e.nbM v)
      (fun σ => ((∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧ σ 61 = ((2 ^ v : ℕ) : ℤ) ∧
        ∀ X < 2 ^ v + x, σ (e.IT + X) = indC e.A (bits X)) ∧ σ 62 = x ∧ σ 52 = y)
      (2 + (2 + forCost e.d 1 (BITB ANDNE).cost)) := by
    apply SHT_of_forall
    rintro σ1 ⟨⟨hfr, h60, h61, htab⟩, h62, h50, h51⟩
    have hM' := hM.transfer (fun a ha => hfr a (by unfold IX; omega)) hok
    have hb := bitop_ht W ANDNE _ (andnE_ok W (by
        have : 4 ≤ 2 ^ W := by have := Nat.one_le_two_pow (n := e.d); omega
        by_contra hc; push_neg at hc; interval_cases W <;> simp at this)) σ1 x (e.nbM v) e.d hM'.r40 h50 h51
      (by omega) (by omega) (by omega)
    refine hb.mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hfr2, h52⟩
    refine ⟨⟨fun a ha => ?_, ?_, ?_, fun X hX => ?_⟩, ?_, h52⟩
    · rw [hfr2 a (by unfold BX; unfold IX at ha; omega)]; exact hfr a ha
    · rw [hfr2 60 (by unfold BX; omega)]; exact h60
    · rw [hfr2 61 (by unfold BX; omega)]; exact h61
    · rw [hfr2 _ (by unfold BX; omega)]; exact htab X hX
    · rw [hfr2 62 (by unfold BX; omega)]; exact h62

  have s3 : SHT W INDB2
      (fun σ => ((∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧ σ 61 = ((2 ^ v : ℕ) : ℤ) ∧
        ∀ X < 2 ^ v + x, σ (e.IT + X) = indC e.A (bits X)) ∧ σ 62 = x ∧ σ 52 = y)
      (fun σ => ((∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧ σ 61 = ((2 ^ v : ℕ) : ℤ) ∧
        ∀ X < 2 ^ v + (x + 1), σ (e.IT + X) = indC e.A (bits X)) ∧ σ 62 = x) INDB2.cost := by
    apply SHT.of_wp (by simp [INDB2, St.dok, Ex.depth]) _ le_rfl
    rintro σ ⟨⟨hfr, h60, h61, htab⟩, h62, h52⟩
    have hM' := hM.transfer (fun a ha => hfr a (by unfold IX; omega)) hok
    have ha1 : ((e.IT : ℤ) + (x : ℤ)).toNat = e.IT + x := by omega
    have ha2 : ((e.IT : ℤ) + (y : ℤ)).toNat = e.IT + y := by omega
    have ha3 : ((e.IT : ℤ) + ((2 ^ v : ℕ) : ℤ) + (x : ℤ)).toNat = e.IT + (2 ^ v + x) := by omega
    have t1 := htab x (by omega)
    have t2 := htab y (by omega)
    have hb1 := indC_le e.A (bits x) e.d (bits_subset_range (by omega))
    have hb2 := indC_le e.A (bits y) e.d (bits_subset_range (by omega))
    have hb3 := indC_le e.A (bits (2 ^ v + x)) e.d (bits_subset_range (by omega))
    simp only [INDB2, wp, Ex.ok, Ex.eval, hM'.r44, h61, h62, h52, ha1, ha2, ha3, t1, t2]
    refine ⟨⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num, ?_⟩,
      ⟨⟨⟨by norm_num, by norm_num, ?_⟩, by omega⟩, ⟨⟨by norm_num, by norm_num, ?_⟩, by omega⟩, ?_⟩, by omega, ?_⟩
    · rw [← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [← Nat.cast_add, ← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [← Nat.cast_add, Int.natAbs_natCast, ← hst]; omega
    · rw [← Nat.cast_add, ← hst]
      refine ⟨⟨fun a ha => ?_, ?_, ?_, fun X hX => ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by unfold IX at ha; omega)]; exact hfr a ha
      · rw [Function.update_of_ne (by omega)]; exact h60
      · rw [Function.update_of_ne (by omega)]; exact h61
      · by_cases hXe : X = 2 ^ v + x
        · subst hXe; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact htab X (by omega)
      · rw [Function.update_of_ne (by omega)]; exact h62
  exact SHT.seq s1 (SHT.seq s2 s3)

noncomputable def INDc (d : ℕ) : ℕ :=
  3 + (2 + forCost d 1 (forCost (2 ^ d) 1 (INDBc d) + 4))

set_option maxHeartbeats 1000000 in

theorem ind_ht {W : ℕ} (e : IED) (hok : IEOk W e) (σ0 : ℕ → ℤ) (hM : IEM e σ0) :
    SHT W INDP (· = σ0)
      (fun σ => (∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 61 = ((2 ^ e.d : ℕ) : ℤ) ∧
        ∀ X < 2 ^ e.d, σ (e.IT + X) = indC e.A (bits X))
      (INDc e.d) := by
  have h1 := hok.h1; have h2 := hok.h2; have h3 := hok.h3; have h4 := hok.h4; have h5 := hok.h5
  have hW := hok.hW
  have hdW : 2 ^ e.d ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.le_self_pow (by omega) _
  have hd1 := Nat.one_le_two_pow (n := e.d)
  have hdlt := Nat.lt_two_pow_self (n := e.d)
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW; omega
  let InvO : ℕ → (ℕ → ℤ) → Prop := fun v σ => (∀ a, ¬ IX e a → σ a = σ0 a) ∧
    σ 61 = ((2 ^ v : ℕ) : ℤ) ∧ ∀ X < 2 ^ v, σ (e.IT + X) = indC e.A (bits X)
  have hloop : SHT W (St.forL 60 (.v 40) INDO) (InvO 0) (fun σ => InvO e.d σ ∧ σ 60 = e.d)
      (forCost e.d 1 (forCost (2 ^ e.d) 1 (INDBc e.d) + 4)) := by
    apply SHT.forL e.d InvO (by norm_num) (by simp [Ex.depth]) (by omega)
      (fun σ hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold IX at ha; omega)]; exact hσ.1 a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        fun X hX => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2 X hX⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hσ.1 40 (by unfold IX; omega)]; exact hM.r40⟩)
      (fun j σ z hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold IX at ha; omega)]; exact hσ.1 a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        fun X hX => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2 X hX⟩)
    intro v hv
    have hv1 : 2 ^ (v + 1) ≤ 2 ^ e.d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hv0 : 2 ^ v < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    let InvI : ℕ → (ℕ → ℤ) → Prop := fun x σ => (∀ a, ¬ IX e a → σ a = σ0 a) ∧ σ 60 = v ∧
      σ 61 = ((2 ^ v : ℕ) : ℤ) ∧ ∀ X < 2 ^ v + x, σ (e.IT + X) = indC e.A (bits X)
    have hin : SHT W (St.forL 62 (.v 61) INDB) (fun σ => InvO v σ ∧ σ 60 = v)
        (fun σ => InvI (2 ^ v) σ ∧ σ 62 = 2 ^ v) (forCost (2 ^ v) 1 (INDBc e.d)) := by
      apply SHT.forL (2 ^ v) InvI (by norm_num) (by simp [Ex.depth]) (by omega)
        (fun σ hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold IX at ha; omega)]; exact hσ.1.1 a ha,
          by rw [Function.update_of_ne (by norm_num)]; exact hσ.2,
          by rw [Function.update_of_ne (by norm_num)]; exact hσ.1.2.1,
          fun X hX => by
            rw [Function.update_of_ne (by omega)]
            exact hσ.1.2.2 X (by omega)⟩)
        (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact hσ.2.2.1⟩)
        (fun j σ z hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold IX at ha; omega)]; exact hσ.1 a ha,
          by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
          by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2.1,
          fun X hX => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2.2 X hX⟩)
      intro x hx
      exact indb_ht e hok σ0 hM v x hv hx
    have hmon := forCost_monoN (S := 1) (T := INDBc e.d) (Nat.pow_le_pow_right (n := 2) (by norm_num) hv.le)
    refine ((hin.seq (SHT.asg (i := 61) (e := .mul (.c 2) (.v 61))
      (Q := fun σ => InvO (v + 1) σ ∧ σ 60 = v) (by simp [Ex.depth]) ?_)).mono
      (fun σ h => h) (fun σ h => h) ?_)
    · rintro σ ⟨⟨hfr, h60, h61, htab⟩, h62⟩
      have hv2 : (2 : ℤ) * ((2 ^ v : ℕ) : ℤ) = ((2 ^ (v + 1) : ℕ) : ℤ) := by push_cast; ring
      refine ⟨by norm_num, ?_, ?_, ?_⟩
      · simp only [Ex.ok, Ex.eval, h61, hv2]
        refine ⟨?_, by norm_num, ?_⟩
        · show (2:ℤ).natAbs < 2 ^ W; simp; omega
        · rw [Int.natAbs_natCast]; omega
      · refine ⟨fun a ha => by rw [Function.update_of_ne (by unfold IX at ha; omega)]; exact hfr a ha,
          by simp only [Ex.eval, h61, hv2, Function.update_self], fun X hX => ?_⟩
        rw [Function.update_of_ne (by omega)]
        exact htab X (by rw [pow_succ] at hX; omega)
      · rw [Function.update_of_ne (by norm_num)]; exact h60
    · simp only [Ex.size]; omega
  have hW1 : 3 < 2 ^ W := by
    have : 4 * 1 ≤ 2 ^ W := le_trans (by omega) hW
    omega
  refine ((SHT.wr (a := .v 44) (v := .c 1) (Q := fun σ => σ = Function.update σ0 e.IT 1)
      (by simp [Ex.depth]) (by simp [Ex.depth]) ?_).seq
    ((SHT.asg (i := 61) (e := .c 1) (Q := InvO 0) (by simp [Ex.depth]) ?_).seq hloop)).mono
    (fun σ h => h) (fun σ h => h.1) ?_
  · rintro σ rfl
    simp only [Ex.ok, Ex.eval, hM.r44]
    refine ⟨by simp <;> omega, by simp <;> omega, by omega, by simp⟩
  · rintro σ rfl
    refine ⟨by norm_num, by simp [Ex.ok]; omega, ?_, ?_, ?_⟩
    · intro a ha
      unfold IX at ha
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · simp [Ex.eval]
    · intro X hX
      have : X = 0 := by simpa using hX
      subst this
      rw [Function.update_of_ne (by omega), add_zero, Function.update_self]
      simp [bits, indC_empty]
  · unfold INDc; simp only [Ex.size]; omega

end KColoringFaster.IE
end

section
open Classical Finset

namespace KColoringFaster.IE
open CongruencyTU KColoringFaster.RAM

theorem bits_and_dm (e : IED) (hD : ∀ j, e.D j ⊆ range e.d) (Y j : ℕ) (hY : Y < 2 ^ e.d) :
    bits (mkb (fun i => Y.testBit i && (e.dmM j).testBit i) e.d) = bits Y ∩ e.D j := by
  rw [bits_mkb]
  ext i
  simp only [mem_filter, mem_range, Bool.and_eq_true, mem_inter, mem_bits]
  have hdm : (e.dmM j).testBit i = true ↔ i < e.d ∧ i ∈ e.D j := by
    rw [← mem_bits]; unfold IED.dmM; rw [bits_mkb]; simp
  rw [hdm]
  constructor
  · rintro ⟨_, h1, _, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have := mem_range.mp (hD j h2)
    exact ⟨this, h1, this, h2⟩

noncomputable def gpr (e : IED) (Y j : ℕ) : ℕ := ∏ j' ∈ range j, indC e.A (bits Y ∩ e.D j')

theorem gpr_le (e : IED) (hD : ∀ j, e.D j ⊆ range e.d) (Y j : ℕ) : gpr e Y j ≤ (2 ^ e.d) ^ j := by
  unfold gpr
  calc ∏ j' ∈ range j, indC e.A (bits Y ∩ e.D j') ≤ ∏ _j' ∈ range j, 2 ^ e.d := by
        apply prod_le_prod' ; intro j' _
        exact indC_le _ _ _ ((inter_subset_right).trans (hD j'))
    _ = (2 ^ e.d) ^ j := by simp

theorem gpr_succ (e : IED) (Y j : ℕ) : gpr e Y (j + 1) = gpr e Y j * indC e.A (bits Y ∩ e.D j) := by
  unfold gpr; rw [prod_range_succ]

def GB2 : St := .seq (.asg 51 (.rd (.add (.v 43) (.v 66))))
  (.seq (BITOP ANDE) (.asg 65 (.mul (.v 65) (.rd (.add (.v 44) (.v 52))))))
def GB : St := .seq (.seq (.asg 50 (.v 63)) (.asg 65 (.c 1)))
  (.seq (St.forL 66 (.v 42) GB2) (.wr (.add (.v 45) (.v 63)) (.v 65)))
def GTAB : St := St.forL 63 (.v 61) GB

def GX (e : IED) (a : ℕ) : Prop :=
  (50 ≤ a ∧ a ≤ 56) ∨ (63 ≤ a ∧ a ≤ 66) ∨ (e.GT ≤ a ∧ a < e.GT + 2 ^ e.d)

noncomputable def GB2c (d : ℕ) : ℕ := 6 + ((2 + (2 + forCost d 1 (BITB ANDE).cost)) + 8)
noncomputable def GBc (d m : ℕ) : ℕ := 4 + (forCost m 1 (GB2c d) + 5)
noncomputable def GTc (d m : ℕ) : ℕ := forCost (2 ^ d) 1 (GBc d m)

structure GPre (e : IED) (σ : ℕ → ℤ) : Prop where
  hM : IEM e σ
  h61 : σ 61 = ((2 ^ e.d : ℕ) : ℤ)
  hit : ∀ X < 2 ^ e.d, σ (e.IT + X) = indC e.A (bits X)

theorem GPre.transfer {W : ℕ} {e : IED} (hok : IEOk W e) {σ σ' : ℕ → ℤ} (h : GPre e σ)
    (hf : ∀ a, ¬ GX e a → σ' a = σ a) : GPre e σ' := by
  have := hok.h1; have := hok.h2; have := hok.h3; have := hok.h4
  refine ⟨h.hM.transfer (fun a ha => hf a (by unfold GX; omega)) hok, ?_, fun X hX => ?_⟩
  · rw [hf 61 (by unfold GX; omega)]; exact h.h61
  · rw [hf _ (by unfold GX; omega)]; exact h.hit X hX

set_option maxHeartbeats 1000000 in
theorem gb2_ht {W : ℕ} (e : IED) (hok : IEOk W e) (σ1 : ℕ → ℤ) (hP : GPre e σ1) (Y j : ℕ)
    (hY : Y < 2 ^ e.d) (hj : j < e.m) :
    SHT W GB2
      (fun σ => ((∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧ σ 65 = gpr e Y j ∧
        ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m) ∧ σ 66 = j)
      (fun σ => ((∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧ σ 65 = gpr e Y (j + 1) ∧
        ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m) ∧ σ 66 = j)
      (GB2c e.d) := by
  have h1 := hok.h1; have h2 := hok.h2; have h3 := hok.h3; have h4 := hok.h4; have h5 := hok.h5
  have hW := hok.hW
  have hd1 := Nat.one_le_two_pow (n := e.d)
  have hdW : (2 ^ e.d) ^ e.m ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.pow_le_pow_right hd1 (by omega)
  have hjm : (2 ^ e.d) ^ (j + 1) ≤ (2 ^ e.d) ^ e.m := Nat.pow_le_pow_right hd1 (by omega)
  have hdd : 2 ^ e.d ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.le_self_pow (by omega) _
  set z := mkb (fun i => Y.testBit i && (e.dmM j).testBit i) e.d with hz
  have hzl : z < 2 ^ e.d := mkb_lt _ _
  have hbz : bits z = bits Y ∩ e.D j := bits_and_dm e hok.hD Y j hY
  have hdml : e.dmM j < 2 ^ e.d := mkb_lt _ _
  have hg1 := gpr_le e hok.hD Y (j + 1)
  have s1 : SHT W (.asg 51 (.rd (.add (.v 43) (.v 66))))
      (fun σ => ((∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧ σ 65 = gpr e Y j ∧
        ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m) ∧ σ 66 = j)
      (fun σ => ((∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧ σ 65 = gpr e Y j ∧
        ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m) ∧ σ 66 = j ∧ σ 51 = e.dmM j) 5 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hfr, h63, h50, h65, htab⟩, h66⟩
    have hP' := hP.transfer hok hfr
    have e1 : ((e.DM : ℤ) + (j : ℤ)).toNat = e.DM + j := by omega
    have hv : σ (e.DM + j) = e.dmM j := hP'.hM.hdm j hj
    simp only [Ex.ok, Ex.eval, hP'.hM.r43, h66, e1, hv]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, ?_⟩, by omega⟩, ⟨⟨fun a ha => ?_, ?_, ?_, ?_, fun Y' hY' => ?_⟩, ?_, ?_⟩⟩
    · rw [← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [Function.update_of_ne (by unfold GX at ha; omega)]; exact hfr a ha
    · rw [Function.update_of_ne (by norm_num)]; exact h63
    · rw [Function.update_of_ne (by norm_num)]; exact h50
    · rw [Function.update_of_ne (by norm_num)]; exact h65
    · rw [Function.update_of_ne (by omega)]; exact htab Y' hY'
    · rw [Function.update_of_ne (by norm_num)]; exact h66
    · rw [Function.update_self]
  have s2 : SHT W (BITOP ANDE)
      (fun σ => ((∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧ σ 65 = gpr e Y j ∧
        ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m) ∧ σ 66 = j ∧ σ 51 = e.dmM j)
      (fun σ => ((∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧ σ 65 = gpr e Y j ∧
        ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m) ∧ σ 66 = j ∧ σ 52 = z)
      (2 + (2 + forCost e.d 1 (BITB ANDE).cost)) := by
    apply SHT_of_forall
    rintro σ2 ⟨⟨hfr, h63, h50, h65, htab⟩, h66, h51⟩
    have hP' := hP.transfer hok hfr
    have hb := bitop_ht W ANDE _ (andE_ok W (by
        have : 4 ≤ 2 ^ W := by omega
        by_contra hc; push_neg at hc; interval_cases W <;> simp at this)) σ2 Y (e.dmM j) e.d hP'.hM.r40 h50 h51
      (by omega) (by omega) (by omega)
    refine hb.mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hfr2, h52⟩
    refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_, fun Y' hY' => ?_⟩, ?_, h52⟩
    · rw [hfr2 a (by unfold BX; unfold GX at ha; omega)]; exact hfr a ha
    · rw [hfr2 63 (by unfold BX; omega)]; exact h63
    · rw [hfr2 50 (by unfold BX; omega)]; exact h50
    · rw [hfr2 65 (by unfold BX; omega)]; exact h65
    · rw [hfr2 _ (by unfold BX; omega)]; exact htab Y' hY'
    · rw [hfr2 66 (by unfold BX; omega)]; exact h66
  have s3 : SHT W (.asg 65 (.mul (.v 65) (.rd (.add (.v 44) (.v 52)))))
      (fun σ => ((∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧ σ 65 = gpr e Y j ∧
        ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m) ∧ σ 66 = j ∧ σ 52 = z)
      (fun σ => ((∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧ σ 65 = gpr e Y (j + 1) ∧
        ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m) ∧ σ 66 = j) 7 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hfr, h63, h50, h65, htab⟩, h66, h52⟩
    have hP' := hP.transfer hok hfr
    have e1 : ((e.IT : ℤ) + (z : ℤ)).toNat = e.IT + z := by omega
    have hv : σ (e.IT + z) = indC e.A (bits z) := hP'.hit z hzl
    have hprod : (gpr e Y j : ℤ) * (indC e.A (bits z) : ℤ) = (gpr e Y (j + 1) : ℤ) := by
      rw [gpr_succ, hbz]; push_cast; ring
    simp only [Ex.ok, Ex.eval, hP'.hM.r44, h52, h65, e1, hv, hprod]
    refine ⟨by norm_num, ⟨by norm_num, ⟨⟨by norm_num, by norm_num, ?_⟩, by omega⟩, ?_⟩,
      ⟨⟨fun a ha => ?_, ?_, ?_, ?_, fun Y' hY' => ?_⟩, ?_⟩⟩
    · rw [← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [Int.natAbs_natCast]; omega
    · rw [Function.update_of_ne (by unfold GX at ha; omega)]; exact hfr a ha
    · rw [Function.update_of_ne (by norm_num)]; exact h63
    · rw [Function.update_of_ne (by norm_num)]; exact h50
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact htab Y' hY'
    · rw [Function.update_of_ne (by norm_num)]; exact h66
  exact (SHT.seq s1 (SHT.seq s2 s3)).mono (fun _ h => h) (fun _ h => h) (by unfold GB2c; omega)

set_option maxHeartbeats 1000000 in

theorem gtab_ht {W : ℕ} (e : IED) (hok : IEOk W e) (σ1 : ℕ → ℤ) (hP : GPre e σ1) :
    SHT W GTAB (· = σ1)
      (fun σ => (∀ a, ¬ GX e a → σ a = σ1 a) ∧ ∀ Y < 2 ^ e.d, σ (e.GT + Y) = gpr e Y e.m)
      (GTc e.d e.m) := by
  have h1 := hok.h1; have h2 := hok.h2; have h3 := hok.h3; have h4 := hok.h4; have h5 := hok.h5
  have hW := hok.hW
  have hd1 := Nat.one_le_two_pow (n := e.d)
  have hdW : (2 ^ e.d) ^ e.m ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.pow_le_pow_right hd1 (by omega)
  have hdd : 2 ^ e.d ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.le_self_pow (by omega) _
  let InvY : ℕ → (ℕ → ℤ) → Prop := fun Y σ => (∀ a, ¬ GX e a → σ a = σ1 a) ∧
    ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m
  refine (SHT.forL (2 ^ e.d) InvY (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ hσ => ⟨fun a ha => by subst hσ; rw [Function.update_of_ne (by unfold GX at ha; omega)],
      fun Y' hY' => absurd hY' (Nat.not_lt_zero _)⟩)
    (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hσ.1 61 (by unfold GX; omega)]; exact hP.h61⟩)
    (fun j σ z hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold GX at ha; omega)]; exact hσ.1 a ha,
      fun Y' hY' => by rw [Function.update_of_ne (by omega)]; exact hσ.2 Y' hY'⟩) ?_).mono
    (fun _ h => h) (fun _ h => h.1) le_rfl
  intro Y hY
  let InvJ : ℕ → (ℕ → ℤ) → Prop := fun j σ => (∀ a, ¬ GX e a → σ a = σ1 a) ∧ σ 63 = Y ∧ σ 50 = Y ∧
    σ 65 = gpr e Y j ∧ ∀ Y' < Y, σ (e.GT + Y') = gpr e Y' e.m
  have hm2 : e.m + 2 < 2 ^ W := by omega
  have hloop : SHT W (St.forL 66 (.v 42) GB2) (InvJ 0) (fun σ => InvJ e.m σ ∧ σ 66 = e.m)
      (forCost e.m 1 (GB2c e.d)) :=
    SHT.forL e.m InvJ (by norm_num) (by simp [Ex.depth]) hm2
      (fun σ hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold GX at ha; omega)]; exact hσ.1 a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2.2.1,
        fun Y' hY' => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2.2.2 Y' hY'⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by
        simp only [Ex.eval]; rw [hσ.1 42 (by unfold GX; omega)]; exact hP.hM.r42⟩)
      (fun j σ z hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold GX at ha; omega)]; exact hσ.1 a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2.2.1,
        fun Y' hY' => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2.2.2 Y' hY'⟩)
      (fun j hj => gb2_ht e hok σ1 hP Y j hY hj)
  have hg := gpr_le e hok.hD Y e.m
  have p1 : SHT W (.seq (.asg 50 (.v 63)) (.asg 65 (.c 1))) (fun σ => InvY Y σ ∧ σ 63 = Y) (InvJ 0) 4 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hfr, htab⟩, h63⟩
    simp only [wp, Ex.ok, Ex.eval, h63]
    refine ⟨by norm_num, by norm_num, by norm_num, by simp only [Int.natAbs_one]; omega, fun a ha => ?_, ?_, ?_, ?_, fun Y' hY' => ?_⟩
    · rw [Function.update_of_ne (by unfold GX at ha; omega), Function.update_of_ne (by unfold GX at ha; omega)]
      exact hfr a ha
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), h63]
    · rw [Function.update_of_ne (by norm_num), Function.update_self]
    · rw [Function.update_self]; simp [gpr]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact htab Y' hY'
  have p3 : SHT W (.wr (.add (.v 45) (.v 63)) (.v 65)) (fun σ => InvJ e.m σ ∧ σ 66 = e.m)
      (fun σ => InvY (Y + 1) σ ∧ σ 63 = Y) 5 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hfr, h63, h50, h65, htab⟩, h66⟩
    have hP' := hP.transfer hok hfr
    have e1 : ((e.GT : ℤ) + (Y : ℤ)).toNat = e.GT + Y := by omega
    simp only [wp, Ex.ok, Ex.eval, hP'.hM.r45, h63, h65, e1]
    refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num, by omega, ⟨fun a ha => ?_, fun Y' hY' => ?_⟩, ?_⟩
    · rw [← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [Function.update_of_ne (by unfold GX at ha; omega)]; exact hfr a ha
    · by_cases hYe : Y' = Y
      · subst hYe; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact htab Y' (by omega)
    · rw [Function.update_of_ne (by omega)]; exact h63
  exact SHT.seq p1 (SHT.seq hloop p3)

end KColoringFaster.IE
end



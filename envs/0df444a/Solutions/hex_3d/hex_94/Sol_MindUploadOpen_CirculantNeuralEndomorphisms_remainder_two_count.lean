-- Prove2me | solution 1 for MindUploadOpen.CirculantNeuralEndomorphisms.remainder_two_count
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:20.198357+00:00
-- url     : https://prove2.me/submissions/cae8c4e9-b29d-4680-a7b4-ebe2c76677b0

import Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms

noncomputable section
open MindUploadOpen.CirculantNeuralEndomorphisms

namespace RTC

theorem vsub {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + n - b.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem vadd {n : ℕ} (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.val_add]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
  · rw [show a.val + b.val = (a.val + b.val - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega

theorem coord (n p : ℕ) (j i : Fin n) :
    coordinate n p j i = if (i - j).val < p then 1 else 0 := by
  unfold coordinate
  have hj := j.isLt
  rw [Fin.val_sub, show i.val + n - j.val = n - j.val + i.val by omega]

theorem card_lt (n p : ℕ) (hpn : p ≤ n) :
    (Finset.univ.filter (fun y : Fin n => y.val < p)).card = p := by
  rw [← Finset.card_range p]
  apply Finset.card_bij (fun y _ => y.val)
  · intro a ha; simp at ha; simpa using ha
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb; simp at hb; exact ⟨⟨b, by omega⟩, by simpa using hb, rfl⟩

theorem card_shift (n : ℕ) [NeZero n] (P : Fin n → Prop) [DecidablePred P] (j : Fin n) :
    (Finset.univ.filter (fun x : Fin n => P (x - j))).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun x _ => x - j)
  · intro a ha; simpa using ha
  · intro a _ b _ h; simpa using h
  · intro b hb; refine ⟨b + j, by simpa using hb, by simp⟩

theorem card_shift' (n : ℕ) [NeZero n] (P : Fin n → Prop) [DecidablePred P] (x : Fin n) :
    (Finset.univ.filter (fun j : Fin n => P (x - j))).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun j _ => x - j)
  · intro a ha; simpa using ha
  · intro a _ b _ h; simpa using h
  · intro b hb; refine ⟨x - b, by simpa using hb, by simp⟩

theorem double (n p : ℕ) [NeZero n] (hpn : p ≤ n) (q : Fin n → Fin n) :
    ∑ j : Fin n, (Finset.univ.filter (fun i => (q i - j).val < p)).card = n * p := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ i : Fin n, (∑ j : Fin n, if (q i - j).val < p then 1 else 0) = p := by
    intro i
    rw [← Finset.card_filter, card_shift' n (fun y => y.val < p) (q i), card_lt n p hpn]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem exists_inv (p n : ℕ) (hn : 1 < n) (h : Nat.Coprime p n) : ∃ m, m * p % n = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  let u := ZMod.unitOfCoprime p h
  refine ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n).val, ?_⟩
  have h1 : ((((u⁻¹ : (ZMod n)ˣ) : ZMod n).val * p : ℕ) : ZMod n) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    have : ((u : ZMod n)) = (p : ZMod n) := ZMod.coe_unitOfCoprime p h
    rw [← this]; exact Units.inv_mul u
  rw [← ZMod.val_natCast, h1, ZMod.val_one]

theorem val_one {n : ℕ} [NeZero n] (h : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt h

theorem fin_induct {n : ℕ} [NeZero n] (hn : 2 ≤ n) (P : Fin n → Prop) (h0 : P 0)
    (hs : ∀ j, P j → P (j + 1)) : ∀ j, P j := by
  intro j
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => exact h0
  | succ m ih =>
    have := hs ⟨m, by omega⟩ (ih (by omega))
    have e : (⟨m + 1, hm⟩ : Fin n) = ⟨m, by omega⟩ + 1 := by
      apply Fin.ext
      rw [vadd, val_one hn]
      simp only [Fin.val_mk]
      split_ifs <;> omega
    rw [e]; exact this

theorem U1 {n p : ℕ} [NeZero n] (hp : 1 ≤ p) (hpn : p + 1 < n) (u j : Fin n) :
    ((u - j).val < p ∧ ¬ (u - (j + 1)).val < p) ↔ u = j := by
  rw [← sub_sub, ← sub_eq_zero (a := u), Fin.ext_iff,
    Fin.val_zero]
  generalize u - j = v
  have hv1 := vsub v 1
  rw [val_one (by omega)] at hv1
  have := v.isLt
  split_ifs at hv1 <;> omega

theorem periodA {n p : ℕ} [NeZero n] (hp : 1 ≤ p) (hpn : p + 1 < n) (u j : Fin n) :
    (u - j).val < p ↔ (u = j ∨ (u - (j + 1)).val < p - 1) := by
  rw [← sub_sub, ← sub_eq_zero (a := u), Fin.ext_iff,
    Fin.val_zero]
  generalize u - j = v
  have hv1 := vsub v 1
  rw [val_one (by omega)] at hv1
  have := v.isLt
  split_ifs at hv1 <;> omega

theorem periodB {n p : ℕ} [NeZero n] (hp : 1 ≤ p) (hpn : p + 1 < n) (u j : Fin n) :
    (u - (j + 1)).val < p ↔ (u = j + ⟨p, by omega⟩ ∨ (u - (j + 1)).val < p - 1) := by
  rw [← sub_sub,
    show (u = j + ⟨p, by omega⟩) ↔ (u - j = ⟨p, by omega⟩) by
      rw [sub_eq_iff_eq_add, add_comm], Fin.ext_iff]
  generalize u - j = v
  have hv1 := vsub v 1
  rw [val_one (by omega)] at hv1
  have := v.isLt
  simp only [Fin.val_mk]
  split_ifs at hv1 <;> omega

theorem disjA {n p : ℕ} [NeZero n] (hp : 1 ≤ p) (hpn : p + 1 < n) (u j : Fin n)
    (h : u = j ∨ u = j + ⟨p, by omega⟩) : ¬ (u - (j + 1)).val < p - 1 := by
  rw [← sub_sub]
  have h' : (u - j).val = 0 ∨ (u - j).val = p := by
    rcases h with h | h
    · left; rw [h, sub_self, Fin.val_zero]
    · right; rw [h, add_sub_cancel_left]
  generalize u - j = v at h'
  have hv1 := vsub v 1
  rw [val_one (by omega)] at hv1
  have := v.isLt
  split_ifs at hv1 <;> omega

theorem period (n p : ℕ) [NeZero n] (hp : 1 ≤ p) (hpn : p + 1 < n) (q : Fin n → Fin n)
    (j : Fin n)
    (h : (Finset.univ.filter (fun i => (q i - j).val < p)).card =
      (Finset.univ.filter (fun i => (q i - (j + 1)).val < p)).card) :
    (Finset.univ.filter (fun i => q i = j)).card =
      (Finset.univ.filter (fun i => q i = j + ⟨p, by omega⟩)).card := by
  have eA : Finset.univ.filter (fun i => (q i - j).val < p) =
      Finset.univ.filter (fun i => q i = j) ∪
        Finset.univ.filter (fun i => (q i - (j + 1)).val < p - 1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact periodA hp hpn (q i) j
  have eB : Finset.univ.filter (fun i => (q i - (j + 1)).val < p) =
      Finset.univ.filter (fun i => q i = j + ⟨p, by omega⟩) ∪
        Finset.univ.filter (fun i => (q i - (j + 1)).val < p - 1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact periodB hp hpn (q i) j
  have dA : Disjoint (Finset.univ.filter (fun i => q i = j))
      (Finset.univ.filter (fun i => (q i - (j + 1)).val < p - 1)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1
    exact disjA hp hpn (q i) j (Or.inl h1)
  have dB : Disjoint (Finset.univ.filter (fun i => q i = j + ⟨p, by omega⟩))
      (Finset.univ.filter (fun i => (q i - (j + 1)).val < p - 1)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1
    exact disjA hp hpn (q i) j (Or.inr h1)
  rw [eA, eB, Finset.card_union_of_disjoint dA, Finset.card_union_of_disjoint dB] at h
  omega

theorem key (n p : ℕ) [NeZero n] (hp : 2 ≤ p) (hpn : p + 1 < n) (q : Fin n → Fin n)
    (hinj : Function.Injective q) (j a b : Fin n)
    (hfib : ∀ i, q i = j ↔ ((i - a).val < p ∧ ¬ (i - b).val < p)) (hex : ∃ i, q i = j) :
    ((b - a).val = 1 ∧ q a = j) ∨
      ((b - a).val = n - 1 ∧ q (a + ⟨p - 1, by omega⟩) = j) := by
  have hc : ∀ c : Fin n, q (a + c) = j ↔ (c.val < p ∧ ¬ (c - (b - a)).val < p) := by
    intro c
    rw [hfib, add_sub_cancel_left, show a + c - b = c - (b - a) by
      rw [sub_sub_eq_add_sub, add_comm c a]]
  have hz : a + ⟨0, by omega⟩ = a := by
    have : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
    rw [this, add_zero]
  obtain ⟨i, hi⟩ := hex
  have hi' := (hc (i - a)).1 (by rwa [add_sub_cancel])
  have hvl := (b - a).isLt
  have mem : ∀ (c : ℕ) (hc' : c < n), c < p → c < (b - a).val →
      p ≤ c + n - (b - a).val → q (a + ⟨c, hc'⟩) = j := by
    intro c hc' h1 h2 h3
    rw [hc]; refine ⟨h1, ?_⟩
    rw [vsub]; simp only [Fin.val_mk]; split_ifs <;> omega
  by_cases h0 : (b - a).val = 0
  · exfalso
    have hs := vsub (i - a) (b - a)
    have := hi'.2; have := hi'.1
    split_ifs at hs <;> omega
  by_cases h1 : (b - a).val = 1
  · left; refine ⟨h1, ?_⟩
    have := mem 0 (by omega) (by omega) (by omega) (by omega)
    rwa [hz] at this
  by_cases hl : (b - a).val = n - 1
  · right; refine ⟨hl, ?_⟩
    exact mem (p - 1) (by omega) (by omega) (by omega) (by omega)
  exfalso
  by_cases h2 : (b - a).val ≤ n - p
  · have e0 := mem 0 (by omega) (by omega) (by omega) (by omega)
    have e1 := mem 1 (by omega) (by omega) (by omega) (by omega)
    have := congrArg Fin.val (add_left_cancel (hinj (e0.trans e1.symm)))
    simp at this
  · have e0 := mem ((b - a).val + p - n) (by omega) (by omega) (by omega) (by omega)
    have e1 := mem ((b - a).val + p - n + 1) (by omega) (by omega) (by omega) (by omega)
    have := congrArg Fin.val (add_left_cancel (hinj (e0.trans e1.symm)))
    simp at this

theorem tri (n : ℕ) [NeZero n] (x y z : Fin n) : x - (x + y - z) + y = z := by
  rw [add_sub_assoc, sub_add_cancel_left, neg_sub, sub_add_cancel]

theorem classify (n p : ℕ) [NeZero n] (hp : 2 < p) (hpn : p + 1 < n) (hcop : Nat.Coprime p n)
    (q : Fin n → Fin n)
    (hv : ∀ j : Fin n, (∀ i, ¬ (q i - j).val < p) ∨ (∀ i, (q i - j).val < p) ∨
      ∃ k : Fin n, ∀ i, ((q i - j).val < p ↔ (i - k).val < p)) :
    (∃ t, ∀ i, q i = t) ∨ (∃ t : Fin n, ∀ i, q i = i + t) ∨ (∃ t : Fin n, ∀ i, q i = t - i) := by
  by_cases hconst : ∃ t, ∀ i, q i = t
  · exact Or.inl hconst
  right
  simp only [not_exists, not_forall] at hconst
  obtain ⟨i1, hi1⟩ := hconst (q 0)
  let S : Fin n → Finset (Fin n) := fun j => Finset.univ.filter (fun i => (q i - j).val < p)
  have hG : ∀ j, (S j).card = 0 ∨ (S j).card = n ∨ (S j).card = p := by
    intro j
    rcases hv j with h | h | ⟨k, h⟩
    · left; simp [S, h]
    · right; left; simp [S, h]
    · right; right
      rw [show S j = Finset.univ.filter (fun i => (i - k).val < p) from
        Finset.filter_congr (fun i _ => h i)]
      rw [card_shift n (fun y => y.val < p) k, card_lt n p (by omega)]
  have hA : (Finset.univ.filter (fun j => (S j).card = n)).card < p := by
    have hxy : q i1 ≠ q 0 := hi1
    have hj0 : ∃ j0, (q 0 - j0).val < p ∧ ¬ (q i1 - j0).val < p := by
      have hv1 := vsub (q i1) (q 0)
      have hne : (q i1).val ≠ (q 0).val := fun h => hxy (Fin.ext h)
      have := (q i1).isLt; have := (q 0).isLt
      by_cases hyx : (q i1 - q 0).val < p
      · by_cases hov : (q i1 - q 0).val + (p - 1) < n
        · refine ⟨q 0 - ⟨p - 1, by omega⟩, ?_, ?_⟩
          · rw [sub_sub_cancel]
            simp only [Fin.val_mk]; omega
          · rw [sub_sub_eq_add_sub, add_sub_right_comm, vadd]
            simp only [Fin.val_mk]; split_ifs at hv1 ⊢ <;> omega
        · refine ⟨q i1 + 1, ?_, ?_⟩
          · rw [← sub_sub]
            have h1 := vsub (q 0) (q i1)
            have h2 := vsub (q 0 - q i1) 1
            rw [val_one (by omega)] at h2
            split_ifs at hv1 h1 h2 <;> omega
          · rw [← sub_sub, sub_self]
            have h2 := vsub (0 : Fin n) 1
            rw [val_one (by omega), Fin.val_zero] at h2
            split_ifs at h2 <;> omega
      · refine ⟨q 0, ?_, hyx⟩
        rw [vsub]; simp; omega
    obtain ⟨j0, hx0, hy0⟩ := hj0
    have hsub : Finset.univ.filter (fun j => (S j).card = n) ⊆
        (Finset.univ.filter (fun j => (q 0 - j).val < p)).erase j0 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have huniv : S j = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hj)
      have hx : (0 : Fin n) ∈ S j := huniv ▸ Finset.mem_univ _
      have hy : i1 ∈ S j := huniv ▸ Finset.mem_univ _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hx⟩
      rintro rfl; exact hy0 hy
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simpa using hx0),
      card_shift' n (fun y => y.val < p) (q 0), card_lt n p (by omega)] at hc
    omega
  have hsum : ∑ j : Fin n, (S j).card = n * p := double n p (by omega) q
  have hdecomp : ∀ j, (S j).card = (if (S j).card = n then n else 0) +
      (if (S j).card = p then p else 0) := by
    intro j
    rcases hG j with h | h | h <;> rw [h] <;> split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun j _ => hdecomp j), Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hsum
  have ha0 : (Finset.univ.filter (fun j => (S j).card = n)).card = 0 := by
    generalize (Finset.univ.filter (fun j => (S j).card = n)).card = a at hA hsum
    generalize (Finset.univ.filter (fun j => (S j).card = p)).card = b at hsum
    have hd : p ∣ a * n := by
      have h1 : p ∣ a * n + b * p := hsum ▸ dvd_mul_left p n
      rwa [Nat.dvd_add_left (dvd_mul_left p b)] at h1
    exact Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hd) hA
  rw [ha0, Nat.zero_mul, Nat.zero_add] at hsum
  have hbn : (Finset.univ.filter (fun j => (S j).card = p)).card = n :=
    Nat.eq_of_mul_eq_mul_right (by omega) hsum
  have hGp : ∀ j, (S j).card = p := by
    intro j
    have hB : Finset.univ.filter (fun j => (S j).card = p) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hbn)
    have := Finset.mem_univ j
    rw [← hB] at this
    simpa using this
  have hk : ∀ j, ∃ k : Fin n, ∀ i, ((q i - j).val < p ↔ (i - k).val < p) := by
    intro j
    rcases hv j with h | h | h
    · exfalso; have := hGp j; simp [S, h] at this; omega
    · exfalso; have := hGp j; simp [S, h] at this; omega
    · exact h
  choose k hk using hk
  have hper : ∀ j : Fin n, (Finset.univ.filter (fun i => q i = j)).card =
      (Finset.univ.filter (fun i => q i = j + ⟨p, by omega⟩)).card := by
    intro j
    apply period n p (by omega) hpn q j
    have h1 := hGp j; have h2 := hGp (j + 1)
    simp only [S] at h1 h2
    rw [h1, h2]
  have hstep : ∀ m : ℕ, (⟨(m + 1) * p % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
      ⟨m * p % n, Nat.mod_lt _ (by omega)⟩ + ⟨p, by omega⟩ := by
    intro m
    apply Fin.ext
    rw [Fin.val_add]
    simp only [Fin.val_mk]
    rw [Nat.mod_add_mod, Nat.succ_mul]
  have hiter : ∀ m : ℕ, ∀ j : Fin n, (Finset.univ.filter (fun i => q i = j)).card =
      (Finset.univ.filter (fun i => q i = j + ⟨m * p % n, Nat.mod_lt _ (by omega)⟩)).card := by
    intro m
    induction m with
    | zero =>
      intro j
      have : (⟨0 * p % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = 0 := Fin.ext (by simp)
      rw [this, add_zero]
    | succ m ih =>
      intro j
      rw [ih j, hper, hstep m, add_assoc]
  obtain ⟨m, hm⟩ := exists_inv p n (by omega) hcop
  have hconstf : ∀ j : Fin n, (Finset.univ.filter (fun i => q i = j)).card =
      (Finset.univ.filter (fun i => q i = 0)).card := by
    intro j
    have e : (0 : Fin n) + ⟨(j.val * m) * p % n, Nat.mod_lt _ (by omega)⟩ = j := by
      rw [zero_add]; apply Fin.ext; simp only [Fin.val_mk]
      rw [Nat.mul_assoc, Nat.mul_mod, hm, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hiter (j.val * m) 0, e]
  have htot : ∑ j : Fin n, (Finset.univ.filter (fun i => q i = j)).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := q)
      (fun x _ => Finset.mem_univ _)
    rw [← this]; simp
  have hf1 : ∀ j : Fin n, (Finset.univ.filter (fun i => q i = j)).card = 1 := by
    intro j
    rw [Finset.sum_congr rfl (fun j _ => hconstf j), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at htot
    rw [hconstf j]
    have : n * (Finset.univ.filter (fun i => q i = 0)).card = n * 1 := by
      rw [Nat.mul_one]; exact htot
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hinj : Function.Injective q := by
    intro a b hab
    have h := hf1 (q a)
    have ha : a ∈ Finset.univ.filter (fun i => q i = q a) := by simp
    have hb : b ∈ Finset.univ.filter (fun i => q i = q a) := by simp [hab]
    exact Finset.card_le_one.mp h.le a ha b hb
  have hsurj : ∀ j, ∃ i, q i = j := by
    intro j
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (by rw [hf1 j]; omega : 0 < (Finset.univ.filter (fun i => q i = j)).card)
    exact ⟨i, by simpa using hi⟩
  have hfib : ∀ j i, q i = j ↔ ((i - k j).val < p ∧ ¬ (i - k (j + 1)).val < p) := by
    intro j i
    rw [← U1 (by omega) hpn (q i) j, hk j i, hk (j + 1) i]
  have hkey : ∀ j, ((k (j + 1) - k j).val = 1 ∧ q (k j) = j) ∨
      ((k (j + 1) - k j).val = n - 1 ∧ q (k j + ⟨p - 1, by omega⟩) = j) :=
    fun j => key n p (by omega) hpn q hinj j (k j) (k (j + 1)) (hfib j) (hsurj j)
  have hback : ∀ j, (k (j + 1) - k j).val + (k (j + 1 + 1) - k (j + 1)).val ≠ n := by
    intro j hsum2
    have hz : (k (j + 1 + 1) - k (j + 1)) + (k (j + 1) - k j) = 0 := by
      apply Fin.ext; rw [vadd, Fin.val_zero]; split_ifs <;> omega
    rw [sub_add_sub_cancel, sub_eq_zero] at hz
    obtain ⟨i, hi⟩ := hsurj j
    have e1 := hk (j + 1 + 1) i
    rw [hz, ← hk j i, hi, sub_self, Fin.val_zero] at e1
    have hv2 : (j - (j + 1 + 1)).val = n - 2 := by
      rw [add_assoc, sub_add_eq_sub_sub, sub_self, vsub, Fin.val_zero, vadd, val_one (by omega)]
      split_ifs <;> omega
    have := e1.mpr (by omega)
    omega
  have hsign : ∀ j, (k (j + 1 + 1) - k (j + 1)).val = (k (j + 1) - k j).val := by
    intro j
    rcases hkey j with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hkey (j + 1) with ⟨h2, _⟩ | ⟨h2, _⟩
    · omega
    · exact absurd (by omega) (hback j)
    · exact absurd (by omega) (hback j)
    · omega
  have hs0 : ∀ j, (k (j + 1) - k j).val = (k (0 + 1) - k 0).val :=
    fin_induct (by omega) (fun j => (k (j + 1) - k j).val = (k (0 + 1) - k 0).val) rfl
      (fun j h => by rw [hsign j, h])
  rcases hkey 0 with ⟨h0, _⟩ | ⟨h0, _⟩
  · have hs1 : ∀ j, k (j + 1) = k j + 1 := by
      intro j
      have h := hs0 j
      rw [h0] at h
      have : k (j + 1) - k j = 1 := Fin.ext (by rw [h, val_one (by omega)])
      rw [sub_eq_iff_eq_add] at this
      rw [this, add_comm]
    have hq : ∀ j, q (k j) = j := by
      intro j
      rcases hkey j with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · have := hs0 j; omega
    have hkj : ∀ j, k j = k 0 + j :=
      fin_induct (by omega) (fun j => k j = k 0 + j) (by simp only [add_zero])
        (fun j h => by rw [hs1 j, h, add_assoc])
    refine Or.inl ⟨-(k 0), fun i => ?_⟩
    have := hq (i - k 0)
    rw [hkj, add_sub_cancel] at this
    rw [this, sub_eq_add_neg]
  · have hs1 : ∀ j, k (j + 1) = k j - 1 := by
      intro j
      have h := hs0 j
      rw [h0] at h
      have h' : k (j + 1) - k j + 1 = 0 := Fin.ext (by
        rw [vadd, h, val_one (by omega), Fin.val_zero]; split_ifs <;> omega)
      have := eq_neg_of_add_eq_zero_left h'
      rw [sub_eq_iff_eq_add] at this
      rw [this, neg_add_eq_sub]
    have hq : ∀ j, q (k j + ⟨p - 1, by omega⟩) = j := by
      intro j
      rcases hkey j with ⟨h, _⟩ | ⟨_, h⟩
      · have := hs0 j; omega
      · exact h
    have hkj : ∀ j, k j = k 0 - j :=
      fin_induct (by omega) (fun j => k j = k 0 - j) (by simp only [sub_zero])
        (fun j h => by rw [hs1 j, h, sub_sub])
    refine Or.inr ⟨k 0 + ⟨p - 1, by omega⟩, fun i => ?_⟩
    have := hq (k 0 + ⟨p - 1, by omega⟩ - i)
    rw [hkj, tri] at this
    exact this

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

theorem ringHom_to_zmod2_eval (n : ℕ) (ψ : (Fin n → ZMod 2) →+* ZMod 2) :
    ∃ k : Fin n, ∀ f : Fin n → ZMod 2, ψ f = f k := by
  classical
  have hsum : ∑ k : Fin n, ψ (Pi.single k 1) = 1 := by
    rw [← map_sum]
    have : (∑ k : Fin n, (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2)) = 1 := by
      ext i
      have h := map_sum (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod 2) i)
        (fun k : Fin n => (Pi.single k (1 : ZMod 2) : Fin n → ZMod 2)) Finset.univ
      simp only [Pi.evalAddMonoidHom_apply] at h
      rw [h]
      simp [Pi.single_apply]
    rw [this, map_one]
  have hex : ∃ k : Fin n, ψ (Pi.single k 1) = 1 := by
    by_contra h
    push Not at h
    have : ∀ k : Fin n, ψ (Pi.single k 1) = 0 := fun k =>
      (zmod2_cases _).resolve_right (h k)
    rw [Finset.sum_eq_zero (fun k _ => this k)] at hsum
    exact zero_ne_one hsum
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, fun f => ?_⟩
  have hmul : f * Pi.single k 1 = Pi.single k (f k) := by
    ext i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  have h1 : ψ f = ψ (Pi.single k (f k)) := by
    rw [← hmul, map_mul, hk, mul_one]
  rw [h1]
  rcases zmod2_cases (f k) with h | h
  · rw [h]; simp
  · rw [h]; exact hk

theorem endo_eq_code (n p : ℕ) : endomorphismCount n p = codeMapCount n p := by
  classical
  have hbij : Function.Bijective (neuralPullback n p) := by
    constructor
    · intro q q' h
      have h' : pullback n q.val = pullback n q'.val := congrArg Subtype.val h
      apply Subtype.ext
      funext i
      have := congrFun (RingHom.congr_fun h' (Pi.single (q.val i) 1)) i
      simp only [pullback, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at this
      by_contra hne
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at this
      exact one_ne_zero this
    · intro φ
      have hk : ∀ i : Fin n, ∃ k : Fin n, ∀ f : Fin n → ZMod 2, φ.val f i = f k :=
        fun i => ringHom_to_zmod2_eval n ((Pi.evalRingHom (fun _ : Fin n => ZMod 2) i).comp φ.val)
      choose q hq using hk
      have hφ : φ.val = pullback n q := by
        ext f i
        exact hq i f
      have hcode : IsNeuralCodeMap n p q := by
        intro j
        have := φ.property j
        rw [hφ] at this
        exact this
      refine ⟨⟨q, hcode⟩, ?_⟩
      apply Subtype.ext
      exact hφ.symm
  unfold endomorphismCount codeMapCount
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

theorem hv_of_code (n p : ℕ) (q : Fin n → Fin n) (h : IsNeuralCodeMap n p q) :
    ∀ j : Fin n, (∀ i, ¬ (q i - j).val < p) ∨ (∀ i, (q i - j).val < p) ∨
      ∃ k : Fin n, ∀ i, ((q i - j).val < p ↔ (i - k).val < p) := by
  intro j
  rcases h j with h | h | ⟨k, h⟩
  · left; intro i hi
    have := congrFun h i
    simp only [coord, hi, if_true, Pi.zero_apply] at this
    exact one_ne_zero this
  · right; left; intro i; by_contra hi
    have := congrFun h i
    simp only [coord, hi, if_false, Pi.one_apply] at this
    exact zero_ne_one this
  · right; right; refine ⟨k, fun i => ?_⟩
    have := congrFun h i
    simp only [coord] at this
    by_cases h1 : (q i - j).val < p <;> by_cases h2 : (i - k).val < p <;>
      simp [h1, h2] at this ⊢

theorem const_code (n p : ℕ) (t : Fin n) : IsNeuralCodeMap n p (fun _ => t) := by
  intro j
  by_cases h : (t - j).val < p
  · right; left; funext i; simp [coord, h]
  · left; funext i; simp [coord, h]

theorem rot_code (n p : ℕ) [NeZero n] (t : Fin n) : IsNeuralCodeMap n p (fun i => i + t) := by
  intro j; right; right; refine ⟨j - t, ?_⟩; funext i
  rw [coord, coord, show i + t - j = i - (j - t) from (sub_sub_eq_add_sub i j t).symm]

theorem refl_aux (n p : ℕ) (hp : 1 ≤ p) (hpn : p < n) (x : Fin n) :
    x.val < p ↔ ((⟨p - 1, by omega⟩ : Fin n) - x).val < p := by
  rw [vsub]; simp only [Fin.val_mk]; have := x.isLt; split_ifs <;> omega

theorem refl_code (n p : ℕ) [NeZero n] (hp : 1 ≤ p) (hpn : p < n) (t : Fin n) :
    IsNeuralCodeMap n p (fun i => t - i) := by
  intro j; right; right; refine ⟨t - j - ⟨p - 1, by omega⟩, ?_⟩; funext i
  rw [coord, coord]
  have e1 : t - i - j = t - j - i := sub_right_comm t i j
  have e2 : i - (t - j - ⟨p - 1, by omega⟩) = (⟨p - 1, by omega⟩ : Fin n) - (t - j - i) := by
    rw [sub_sub_eq_add_sub i (t - j) (⟨p - 1, by omega⟩ : Fin n),
      sub_sub_eq_add_sub (⟨p - 1, by omega⟩ : Fin n) (t - j) i, add_comm i]
  rw [e1, e2]
  by_cases h : (t - j - i).val < p
  · rw [if_pos h, if_pos ((refl_aux n p hp hpn _).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((refl_aux n p hp hpn _).mpr h'))]

def fam (n : ℕ) [NeZero n] : Fin n ⊕ Fin n ⊕ Fin n → (Fin n → Fin n)
  | Sum.inl t => fun _ => t
  | Sum.inr (Sum.inl t) => fun i => i + t
  | Sum.inr (Sum.inr t) => fun i => t - i

theorem fam_inj (n : ℕ) [NeZero n] (hn : 3 ≤ n) : Function.Injective (fam n) := by
  have h01 : (0 : Fin n) ≠ 1 := fun h => by
    have := congrArg Fin.val h; rw [Fin.val_zero, val_one (by omega)] at this; omega
  have h2 : (1 : Fin n) + 1 ≠ 0 := fun h => by
    have := congrArg Fin.val h; rw [vadd, val_one (by omega), Fin.val_zero] at this
    split_ifs at this <;> omega
  rintro (a | a | a) (b | b | b) h <;> have e0 := congrFun h 0 <;> have e1 := congrFun h 1 <;>
    simp only [fam, zero_add, sub_zero] at e0 e1
  · rw [e0]
  · exact absurd (add_right_cancel ((zero_add b).trans (e0.symm.trans e1))) h01
  · exact absurd (sub_right_injective (show b - 0 = b - 1 from (sub_zero b).trans (e0.symm.trans e1))) h01
  · exact absurd (add_right_cancel ((zero_add a).trans (e0.trans e1.symm))) h01
  · rw [e0]
  · subst e0
    have e : (1 : Fin n) + 1 + a = 0 + a := by rw [add_right_comm, e1, sub_add_cancel, zero_add]
    exact absurd (add_right_cancel e) h2
  · exact absurd (sub_right_injective (show a - 0 = a - 1 from (sub_zero a).trans (e0.trans e1.symm))) h01
  · subst e0
    have e : (1 : Fin n) + 1 + a = 0 + a := by rw [add_right_comm, ← e1, sub_add_cancel, zero_add]
    exact absurd (add_right_cancel e) h2
  · rw [e0]

end RTC

theorem solution
    (n p d : ℕ) (hp : 2 < p) (hpn : p < n - 1)
    (hcoprime : Nat.Coprime p n) (hn : n = p * d + 2) :
    endomorphismCount n p = 3 * n := by
  have hn3 : p + 1 < n := by omega
  haveI : NeZero n := ⟨by omega⟩
  rw [RTC.endo_eq_code]
  unfold codeMapCount NeuralCodeMaps
  have hiff : ∀ q : Fin n → Fin n, IsNeuralCodeMap n p q ↔ q ∈ Set.range (RTC.fam n) := by
    intro q; constructor
    · intro hq
      rcases RTC.classify n p (by omega) hn3 hcoprime q (RTC.hv_of_code n p q hq) with
        ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨Sum.inl t, funext fun i => (ht i).symm⟩
      · exact ⟨Sum.inr (Sum.inl t), funext fun i => (ht i).symm⟩
      · exact ⟨Sum.inr (Sum.inr t), funext fun i => (ht i).symm⟩
    · rintro ⟨(t | t | t), rfl⟩
      · exact RTC.const_code n p t
      · exact RTC.rot_code n p t
      · exact RTC.refl_code n p (by omega) (by omega) t
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  calc Nat.card {x // x ∈ Set.range (RTC.fam n)} = Nat.card (Fin n ⊕ Fin n ⊕ Fin n) :=
        Nat.card_range_of_injective (RTC.fam_inj n (by omega))
    _ = 3 * n := by simp; omega

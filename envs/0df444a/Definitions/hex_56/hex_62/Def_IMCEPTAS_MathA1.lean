-- Prove2me | Definitions.hex_56.hex_62.Def_IMCEPTAS_MathA1
-- name    : IMCEPTAS_MathA1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:41:44.926835+00:00
-- url     : https://prove2.me/theorems/566222d0-1dc9-4618-ba9e-fb6c4feaf3cf
-- title:
--   EPTAS for interval Max-Cut: rank coordinates
-- statement:
--   Rank coordinates for the program of Theorem 1.1 (Section 4.1 of the source).
--
--   For an integer representation $J$ of $n$ intervals, the position of an endpoint is its rank in the order by (value, left endpoints before right endpoints, index). This file proves that these positions are injective, lie in $\{1,\dots,2n\}$, and that every left position is smaller than the corresponding right position. It also contains the supporting order-theoretic lemmas (admissible orders, transfer along representations with the same endpoint comparisons) and facts about the rounded intervals used later.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_72.hex_ac.Def_IMCEPTAS_Core
import Mathlib
import Definitions.hex_ac.hex_ec.Def_IntervalMaxCutEPTAS_Scheme_Rank
import Definitions.hex_22.hex_cb.Def_IntervalMaxCutEPTAS_Scheme_Hierarchy

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

variable {n : ℕ}

def ma_etag : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def ma_eidx : Fin n ⊕ Fin n → ℕ := Sum.elim (fun v => v.val) (fun v => v.val)

def ma_ekey {R : Type} [LinearOrder R] (I : Rep R n) (a : Fin n ⊕ Fin n) : R ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (I.ends a, toLex (ma_etag a, ma_eidx a))

theorem ma_ekey_inj {R : Type} [LinearOrder R] (I : Rep R n) : Function.Injective (ma_ekey I) := by
  intro a b h
  simp only [ma_ekey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨_, h2, h3⟩ := h
  rcases a with a | a <;> rcases b with b | b <;> simp_all [ma_etag, ma_eidx, Fin.ext_iff]

theorem ma_ekey_lt {R : Type} [LinearOrder R] (I : Rep R n) (a b : Fin n ⊕ Fin n) :
    ma_ekey I a < ma_ekey I b ↔ I.ends a < I.ends b ∨ (I.ends a = I.ends b ∧
      (ma_etag a < ma_etag b ∨ (ma_etag a = ma_etag b ∧ ma_eidx a < ma_eidx b))) := by
  simp only [ma_ekey, Prod.Lex.toLex_lt_toLex]

noncomputable def ma_epos {R : Type} [LinearOrder R] (I : Rep R n) (a : Fin n ⊕ Fin n) : ℕ :=
  1 + (Finset.univ.filter (fun b => ma_ekey I b < ma_ekey I a)).card

theorem ma_epos_strict {R : Type} [LinearOrder R] (I : Rep R n) (a b : Fin n ⊕ Fin n)
    (h : ma_ekey I a < ma_ekey I b) : ma_epos I a < ma_epos I b := by
  unfold ma_epos
  have : (Finset.univ.filter (fun c => ma_ekey I c < ma_ekey I a)) ⊂
      (Finset.univ.filter (fun c => ma_ekey I c < ma_ekey I b)) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [h], by simp⟩
    · intro c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hc; exact hc.trans h
  have := Finset.card_lt_card this
  omega

theorem ma_epos_inj {R : Type} [LinearOrder R] (I : Rep R n) : Function.Injective (ma_epos I) := by
  intro a b h
  by_contra hne
  rcases lt_trichotomy (ma_ekey I a) (ma_ekey I b) with h1 | h1 | h1
  · exact absurd h (ma_epos_strict I a b h1).ne
  · exact hne (ma_ekey_inj I h1)
  · exact absurd h (ma_epos_strict I b a h1).ne'

theorem ma_epos_range {R : Type} [LinearOrder R] (I : Rep R n) (a : Fin n ⊕ Fin n) :
    1 ≤ ma_epos I a ∧ ma_epos I a ≤ 2 * n := by
  unfold ma_epos
  refine ⟨by omega, ?_⟩
  have : (Finset.univ.filter (fun b => ma_ekey I b < ma_ekey I a)) ⊆ Finset.univ.erase a := by
    intro c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    intro hc; exact ⟨fun h => by subst h; exact lt_irrefl _ hc, trivial⟩
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin] at h2
  have : 0 < 2 * n := by
    rcases a with v | v <;> exact by have := v.pos; omega
  omega

theorem ma_epos_admissible {R : Type} [LinearOrder R] (I : Rep R n) : AdmissibleOrder I (ma_epos I) := by
  refine ⟨ma_epos_range I, ma_epos_inj I, ?_, ?_⟩
  · intro a b h; exact ma_epos_strict I a b ((ma_ekey_lt I a b).2 (Or.inl h))
  · intro u v h
    refine ma_epos_strict I _ _ ((ma_ekey_lt I _ _).2 (Or.inr ⟨h, Or.inl ?_⟩))
    simp [ma_etag]

theorem ma_admissible_transfer {R R' : Type} [LinearOrder R] [LinearOrder R'] (I : Rep R n)
    (J : Rep R' n) (h : ∀ a b, I.ends a ≤ I.ends b ↔ J.ends a ≤ J.ends b)
    (pos : Fin n ⊕ Fin n → ℕ) (hJ : AdmissibleOrder J pos) : AdmissibleOrder I pos := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  refine ⟨h1, h2, ?_, ?_⟩
  · intro a b hab
    apply h3
    have := (not_congr (h b a)).1 (not_le.2 hab)
    exact not_le.1 this
  · intro u v huv
    apply h4
    have e1 := (h (Sum.inl u) (Sum.inr v)).1 (le_of_eq (by simpa [Rep.ends] using huv))
    have e2 := (h (Sum.inr v) (Sum.inl u)).1 (le_of_eq (by simpa [Rep.ends] using huv.symm))
    exact le_antisymm (by simpa [Rep.ends] using e1) (by simpa [Rep.ends] using e2)

theorem ma_admissible_lr {R : Type} [LinearOrder R] (I : Rep R n) (pos : Fin n ⊕ Fin n → ℕ)
    (h : AdmissibleOrder I pos) (u v : Fin n) :
    I.l u ≤ I.r v ↔ pos (Sum.inl u) ≤ pos (Sum.inr v) := by
  obtain ⟨_, _, h3, h4⟩ := h
  constructor
  · intro huv
    rcases lt_or_eq_of_le huv with h' | h'
    · exact (h3 (Sum.inl u) (Sum.inr v) (by simpa [Rep.ends] using h')).le
    · exact (h4 u v h').le
  · intro hp
    by_contra hc
    have := h3 (Sum.inr v) (Sum.inl u) (by simpa [Rep.ends] using not_le.1 hc)
    omega

def ma_rankOf {R : Type} [LinearOrder R] (I : Rep R n) (pos : Fin n ⊕ Fin n → ℕ)
    (h : AdmissibleOrder I pos) : RankRep n where
  l := fun v => pos (Sum.inl v)
  r := fun v => pos (Sum.inr v)
  inj := by
    have : endsOf (fun v => pos (Sum.inl v)) (fun v => pos (Sum.inr v)) = pos := by
      funext a; rcases a with a | a <;> rfl
    rw [this]; exact h.2.1
  range := by
    have : endsOf (fun v => pos (Sum.inl v)) (fun v => pos (Sum.inr v)) = pos := by
      funext a; rcases a with a | a <;> rfl
    rw [this]; exact h.1
  lt := by
    intro v
    have h1 := (ma_admissible_lr I pos h v v).1 (I.le v)
    have h2 : pos (Sum.inl v) ≠ pos (Sum.inr v) := fun e => by
      have := h.2.1 e; simp at this
    omega

theorem ma_rankOf_ends {R : Type} [LinearOrder R] (I : Rep R n) (pos : Fin n ⊕ Fin n → ℕ)
    (h : AdmissibleOrder I pos) : (ma_rankOf I pos h).ends = pos := by
  funext a; rcases a with a | a <;> rfl

theorem ma_rankOf_graph {R : Type} [LinearOrder R] (I : Rep R n) (pos : Fin n ⊕ Fin n → ℕ)
    (h : AdmissibleOrder I pos) : (ma_rankOf I pos h).graph = I.graph := by
  ext u v
  simp only [RankRep.graph, RankRep.toRep, Rep.graph, max_le_iff, le_min_iff]
  have a1 := ma_admissible_lr I pos h u u
  have a2 := ma_admissible_lr I pos h u v
  have a3 := ma_admissible_lr I pos h v u
  have a4 := ma_admissible_lr I pos h v v
  simp only [ma_rankOf]
  constructor
  · rintro ⟨hne, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨hne, ⟨a1.2 h1, a3.2 h2⟩, a2.2 h3, a4.2 h4⟩
  · rintro ⟨hne, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨hne, ⟨a1.1 h1, a3.1 h2⟩, a2.1 h3, a4.1 h4⟩

theorem ma_rank_coordinates_core {R : Type} [LinearOrder R] (I : Rep R n) :
    (∃ pos, AdmissibleOrder I pos) ∧
    ∀ pos, AdmissibleOrder I pos →
      (∀ u v, I.l u ≤ I.r v ↔ pos (Sum.inl u) ≤ pos (Sum.inr v)) ∧
      ∃ ρ : RankRep n, ρ.ends = pos ∧ ρ.graph = I.graph :=
  ⟨⟨ma_epos I, ma_epos_admissible I⟩, fun pos h =>
    ⟨ma_admissible_lr I pos h, ma_rankOf I pos h, ma_rankOf_ends I pos h, ma_rankOf_graph I pos h⟩⟩

end IntervalMaxCutEPTAS.MA
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

variable {n : ℕ}

def ma_kM (n : ℕ) : ℕ := Nat.clog 2 (2 * n + 1)

theorem ma_bigM_eq (n : ℕ) : bigM n = 2 ^ ma_kM n := rfl

theorem ma_bigM_ge (n : ℕ) : 2 * n + 1 ≤ bigM n := Nat.le_pow_clog (by norm_num) _

theorem ma_four_bigM (n : ℕ) : 4 * bigM n = 2 ^ (ma_kM n + 2) := by
  rw [ma_bigM_eq, pow_add]; ring

theorem ma_rankLen_pos (P : Setup n) (v : Fin n) : 1 ≤ rankLen P v := by
  unfold rankLen; have := P.ρ.lt v; omega

theorem ma_scale_le (P : Setup n) (v : Fin n) : scale P v ≤ rankLen P v :=
  Nat.pow_log_le_self 2 (by have := ma_rankLen_pos P v; omega)

theorem ma_lt_two_scale (P : Setup n) (v : Fin n) : rankLen P v < 2 * scale P v := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (rankLen P v)
  unfold scale; rw [pow_succ] at this; linarith

theorem ma_homeLen_pow (P : Setup n) (v : Fin n) :
    ∃ e, homeLen P v = 2 ^ e ∧ e ≤ ma_kM n + 2 := by
  unfold homeLen scale
  rw [ma_four_bigM, ← pow_add]
  rcases le_total (ma_kM n + 2) (Nat.log 2 (rankLen P v) + P.b) with h | h
  · refine ⟨ma_kM n + 2, ?_, le_rfl⟩
    rw [min_eq_left (Nat.pow_le_pow_right (by norm_num) h)]
  · refine ⟨Nat.log 2 (rankLen P v) + P.b, ?_, h⟩
    rw [min_eq_right (Nat.pow_le_pow_right (by norm_num) h)]

theorem ma_homeLen_le (P : Setup n) (v : Fin n) : homeLen P v ≤ 4 * bigM n := min_le_left _ _

theorem ma_cellLen_eq_pow (C e : ℕ) (_hC : 1 ≤ C) (he : e ≤ ma_kM n + 2) :
    cellLen n C = 2 ^ e ↔ cellDepth C = ma_kM n + 2 - e := by
  unfold cellLen
  rw [ma_four_bigM]
  constructor
  · intro h
    by_cases hd : cellDepth C ≤ ma_kM n + 2
    · rw [Nat.pow_div hd (by norm_num)] at h
      have := Nat.pow_right_injective (le_refl 2) h
      omega
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at h
      exact absurd h.symm (by positivity)
  · intro h
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1; omega

theorem ma_cellDepth_eq (d j : ℕ) (hj : j < 2 ^ d) : cellDepth (2 ^ d + j) = d := by
  unfold cellDepth
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  constructor
  · omega
  · rw [pow_succ]; omega

theorem ma_exists_cell_iff (e : ℕ) (he : e ≤ ma_kM n + 2) (x L : ℤ) (hx0 : 0 < x)
    (hx1 : x < 4 * bigM n) (hL : 0 ≤ L) :
    (∃ C, IsCell n C ∧ cellLen n C = 2 ^ e ∧
        CellContains n C (x - 2 * bigM n) (x - 2 * bigM n + L)) ↔
      (x % (2 ^ e : ℕ) ≠ 0 ∧ x % (2 ^ e : ℕ) + L < (2 ^ e : ℕ)) := by
  set D : ℕ := 2 ^ e with hD
  set d := ma_kM n + 2 - e with hd
  have hDpos : (0 : ℤ) < D := by positivity
  have h4M : (4 * bigM n : ℤ) = (2 ^ d : ℕ) * D := by
    rw [hD, ← Nat.cast_mul, ← pow_add]
    have := ma_four_bigM n
    have e1 : d + e = ma_kM n + 2 := by omega
    rw [e1]; exact_mod_cast this
  constructor
  · rintro ⟨C, ⟨hC1, hC2⟩, hlen, hlo, hhi⟩
    unfold cellHi at hhi
    unfold cellLo at hlo hhi
    rw [hlen] at hlo hhi
    set j : ℕ := C - 2 ^ cellDepth C
    have hj : (j : ℤ) * D < x := by linarith
    have hj2 : x + L < (j : ℤ) * D + D := by linarith
    set r := x - j * D with hr
    have hr0 : 0 < r := by linarith
    have hr1 : r + L < D := by linarith
    have hmod : x % (D : ℤ) = r := by
      have : x = r + D * j := by rw [hr]; ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    rw [hmod]; exact ⟨hr0.ne', hr1⟩
  · rintro ⟨h0, h1⟩
    have hq0 : 0 ≤ x / D := Int.ediv_nonneg hx0.le hDpos.le
    have hmd := Int.emod_add_ediv_mul x D
    have hr0 : 0 ≤ x % D := Int.emod_nonneg _ hDpos.ne'
    have hrD : x % D < D := Int.emod_lt_of_pos _ hDpos
    have hq1 : x / D < (2 ^ d : ℕ) := by
      by_contra hc
      push Not at hc
      have : (2 ^ d : ℕ) * (D : ℤ) ≤ D * (x / D) := by nlinarith
      linarith
    set j : ℕ := (x / D).toNat with hjdef
    have hjz : (j : ℤ) = x / D := Int.toNat_of_nonneg hq0
    have hj : j < 2 ^ d := by have := hq1; rw [← hjz] at this; exact_mod_cast this
    have hdep := ma_cellDepth_eq d j hj
    have hlen := (ma_cellLen_eq_pow (2 ^ d + j) e (by have := Nat.one_le_two_pow (n := d); omega) he).2 hdep
    have hlo : cellLo n (2 ^ d + j) = -2 * (bigM n : ℤ) + (j : ℤ) * D := by
      unfold cellLo; rw [hdep, hlen]; simp only [Nat.add_sub_cancel_left, hD]
    have hrpos : 0 < x % D := lt_of_le_of_ne hr0 (Ne.symm h0)
    refine ⟨2 ^ d + j, ⟨by have := Nat.one_le_two_pow (n := d); omega, ?_⟩, hlen, ?_, ?_⟩
    · have : 2 ^ d + j < 2 ^ (d + 1) := by rw [pow_succ]; omega
      have h2 : 2 ^ (d + 1) ≤ 8 * bigM n := by
        rw [ma_bigM_eq, show 8 * 2 ^ ma_kM n = 2 ^ (ma_kM n + 3) by rw [pow_add]; ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [hlo, hjz]; linarith
    · unfold cellHi; rw [hlo, hlen, hjz]; linarith

theorem ma_rejected_iff_core (S : Setup n) (hθ : S.θ < 2 * bigM n) (v : Fin n) :
    Rejected S v ↔ homeLen S v < 4 * bigM n ∧
      (((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) = 0 ∨
        (homeLen S v : ℤ) ≤ ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) % (homeLen S v : ℤ) +
          rankLen S v) := by
  obtain ⟨e, hDe, he⟩ := ma_homeLen_pow S v
  have hl := S.ρ.range (Sum.inl v)
  have hr := S.ρ.range (Sum.inr v)
  simp only [endsOf, Sum.elim_inl, Sum.elim_inr] at hl hr
  have hlt := S.ρ.lt v
  have hM := ma_bigM_ge n
  have hsr : sr S v = sl S v + (rankLen S v : ℤ) := by
    unfold sr sl rankLen; push_cast [hlt.le]; ring
  have key := ma_exists_cell_iff (n := n) e he ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) (rankLen S v)
    (by omega) (by omega) (by positivity)
  have hsl : sl S v = ((S.ρ.l v : ℤ) - S.θ + 2 * bigM n) - 2 * bigM n := by unfold sl; ring
  unfold Rejected
  rw [hDe, hsr, hsl, key]
  obtain ⟨a', ha'⟩ : ∃ a', a' = (S.ρ.l v : ℤ) - S.θ + 2 * bigM n := ⟨_, rfl⟩
  rw [← ha']
  constructor
  · intro h
    push Not at h
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le (show 2 ^ e ≤ 4 * bigM n from hDe ▸ ma_homeLen_le S v) with h' | h'
      · exact h'
      · exfalso
        have hh : ((2 ^ e : ℕ) : ℤ) = 4 * (bigM n : ℤ) := by rw [h']; push_cast; ring
        have hmod : a' % ((2 ^ e : ℕ) : ℤ) = a' := by
          rw [hh]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have h2 := h (by rw [hmod]; omega)
        rw [hmod, hh] at h2
        have hrl : (rankLen S v : ℤ) = (S.ρ.r v : ℤ) - S.ρ.l v := by
          unfold rankLen; push_cast [hlt.le]; ring
        rw [hrl] at h2
        omega
    · by_cases h0 : a' % ((2 ^ e : ℕ) : ℤ) = 0
      · exact Or.inl h0
      · exact Or.inr (h h0)
  · rintro ⟨_, h⟩ ⟨h1, h2⟩
    rcases h with h | h
    · exact h1 h
    · linarith

theorem ma_sum_periodic (D : ℕ) (g : ℕ → ℕ) (hg : ∀ i x, g (i * D + x) = g x) (c : ℕ) :
    ∑ θ ∈ Finset.range (c * D), g θ = c * ∑ t ∈ Finset.range D, g t := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show (c + 1) * D = c * D + D by ring, Finset.sum_range_add, ih]
    simp only [hg]
    ring

theorem ma_res_count (D L : ℕ) (hD : 0 < D) (a z : ℤ) :
    ((Finset.range D).filter (fun t : ℕ => (a - t + z) % (D : ℤ) = 0 ∨
      (D : ℤ) ≤ (a - t + z) % (D : ℤ) + L)).card ≤ L + 1 := by
  set F := (Finset.range D).filter (fun t : ℕ => (a - t + z) % (D : ℤ) = 0 ∨
      (D : ℤ) ≤ (a - t + z) % (D : ℤ) + L)
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  have hinj : Set.InjOn (fun t : ℕ => (a - t + z) % (D : ℤ)) F := by
    intro t1 ht1 t2 ht2 h
    have ht1' : t1 < D := Finset.mem_range.1 (Finset.mem_filter.1 ht1).1
    have ht2' : t2 < D := Finset.mem_range.1 (Finset.mem_filter.1 ht2).1
    simp only at h
    have h1 : (t1 : ℤ) % D = (t2 : ℤ) % D := by
      have hm : (a + z) + -(t1 : ℤ) ≡ (a + z) + -(t2 : ℤ) [ZMOD D] := by
        have e1 : (a + z) + -(t1 : ℤ) = a - t1 + z := by ring
        have e2 : (a + z) + -(t2 : ℤ) = a - t2 + z := by ring
        rw [e1, e2]; exact h
      have := Int.ModEq.neg (Int.ModEq.add_left_cancel' (a + z) hm)
      simpa [Int.ModEq] using this
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht1'),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht2')] at h1
    exact_mod_cast h1
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : F.image (fun t : ℕ => (a - t + z) % (D : ℤ)) ⊆
      insert 0 (Finset.Ico ((D : ℤ) - L) D) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
    simp only [F, Finset.mem_filter] at ht
    rcases ht.2 with h | h
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_Ico.2 ⟨by linarith, Int.emod_lt_of_pos _ hDz⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  rw [Int.card_Ico]; omega

open Classical in
theorem ma_bad_count (ρ : RankRep n) (b : ℕ) (v : Fin n) :
    2 ^ b * ((Finset.range (2 * bigM n)).filter
      (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card ≤ 4 * bigM n := by
  set P0 : Setup n := ⟨ρ, b, 0⟩
  obtain ⟨e, hDe, he⟩ := ma_homeLen_pow P0 v
  obtain ⟨D, hD⟩ : ∃ D, homeLen P0 v = D := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, rankLen P0 v = L := ⟨_, rfl⟩
  have hDle : D ≤ 4 * bigM n := hD ▸ ma_homeLen_le P0 v
  rw [hD] at hDe
  have hind : ∀ θ, homeLen (⟨ρ, b, θ⟩ : Setup n) v = D := fun θ => hD
  have hindL : ∀ θ, rankLen (⟨ρ, b, θ⟩ : Setup n) v = L := fun θ => hL
  rcases lt_or_eq_of_le hDle with hlt | heq
  · have hDs : D = scale P0 v * 2 ^ b := by
      have : homeLen P0 v = min (4 * bigM n) (scale P0 v * 2 ^ b) := rfl
      rw [hD] at this; rw [this] at hlt ⊢; exact min_eq_right (by omega)
    have he1 : e ≤ ma_kM n + 1 := by
      by_contra hc
      have : e = ma_kM n + 2 := by omega
      rw [hDe, this, ← ma_four_bigM] at hlt; omega
    have hdvd : D * 2 ^ (ma_kM n + 1 - e) = 2 * bigM n := by
      rw [hDe, ← pow_add, ma_bigM_eq, show e + (ma_kM n + 1 - e) = ma_kM n + 1 by omega, pow_succ]
      ring
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ (ma_kM n + 1 - e) = c := ⟨_, rfl⟩
    rw [hc] at hdvd
    have hDpos : 0 < D := by rw [hDe]; positivity
    let bad : ℕ → Prop := fun t => ((ρ.l v : ℤ) - t + 2 * bigM n) % (D : ℤ) = 0 ∨
      (D : ℤ) ≤ ((ρ.l v : ℤ) - t + 2 * bigM n) % (D : ℤ) + L
    have hsub : (Finset.range (2 * bigM n)).filter (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v) ⊆
        (Finset.range (c * D)).filter bad := by
      intro θ hθ
      simp only [Finset.mem_filter, Finset.mem_range] at hθ ⊢
      have := (ma_rejected_iff_core (⟨ρ, b, θ⟩ : Setup n) hθ.1 v).1 hθ.2
      rw [hind θ, hindL θ] at this
      refine ⟨by rw [mul_comm, hdvd]; exact hθ.1, ?_⟩
      exact this.2
    have hper : ∀ i t, (if bad (i * D + t) then 1 else 0) = (if bad t then 1 else 0) := by
      intro i t
      have : ((ρ.l v : ℤ) - ((i * D + t : ℕ) : ℤ) + 2 * bigM n) % (D : ℤ) =
          ((ρ.l v : ℤ) - (t : ℤ) + 2 * bigM n) % (D : ℤ) := by
        rw [show ((ρ.l v : ℤ) - ((i * D + t : ℕ) : ℤ) + 2 * bigM n) =
          ((ρ.l v : ℤ) - (t : ℤ) + 2 * bigM n) + (D : ℤ) * (-(i : ℤ)) by push_cast; ring]
        exact Int.add_mul_emod_self_left _ _ _
      simp only [bad, this]
    have hcount : ((Finset.range (c * D)).filter bad).card =
        c * ((Finset.range D).filter bad).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact ma_sum_periodic D _ hper c
    have hres : ((Finset.range D).filter bad).card ≤ L + 1 :=
      ma_res_count D L hDpos (ρ.l v) (2 * bigM n)
    have hL2 : L + 1 ≤ 2 * scale P0 v := hL ▸ ma_lt_two_scale P0 v
    calc 2 ^ b * ((Finset.range (2 * bigM n)).filter
          (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card
        ≤ 2 ^ b * (c * (L + 1)) := by
          gcongr
          exact (Finset.card_le_card hsub).trans (hcount ▸ Nat.mul_le_mul_left c hres)
      _ ≤ 2 ^ b * (c * (2 * scale P0 v)) := by gcongr
      _ = 2 * (D * c) := by rw [hDs]; ring
      _ = 4 * bigM n := by rw [hdvd]; ring
  · have : (Finset.range (2 * bigM n)).filter (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro θ hθ hrej
      have := (ma_rejected_iff_core (⟨ρ, b, θ⟩ : Setup n) (Finset.mem_range.1 hθ) v).1 hrej
      rw [hind θ] at this
      omega
    rw [this]; simp

open Classical in
theorem ma_lemma_4_2_core (ρ : RankRep n) (b : ℕ) :
    ∃ θ : ℕ, θ < 2 * bigM n ∧ GoodShift (⟨ρ, b, θ⟩ : Setup n) := by
  have hsum : ∑ θ ∈ Finset.range (2 * bigM n),
      2 ^ b * ∑ v ∈ Z (⟨ρ, b, θ⟩ : Setup n), ρ.graph.degree v ≤
      ∑ θ ∈ Finset.range (2 * bigM n), 4 * ρ.graph.edgeFinset.card := by
    have e1 : ∀ θ, 2 ^ b * ∑ v ∈ Z (⟨ρ, b, θ⟩ : Setup n), ρ.graph.degree v =
        ∑ v, if Rejected (⟨ρ, b, θ⟩ : Setup n) v then 2 ^ b * ρ.graph.degree v else 0 := by
      intro θ
      unfold Z
      rw [Finset.mul_sum, Finset.sum_filter]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ v, ∑ θ ∈ Finset.range (2 * bigM n),
        (if Rejected (⟨ρ, b, θ⟩ : Setup n) v then 2 ^ b * ρ.graph.degree v else 0) =
        ((Finset.range (2 * bigM n)).filter
          (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card * (2 ^ b * ρ.graph.degree v) := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    simp only [e2]
    calc ∑ v, ((Finset.range (2 * bigM n)).filter
          (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card * (2 ^ b * ρ.graph.degree v)
        ≤ ∑ v, 4 * bigM n * ρ.graph.degree v := by
          apply Finset.sum_le_sum
          intro v _
          have := ma_bad_count ρ b v
          calc _ = (2 ^ b * ((Finset.range (2 * bigM n)).filter
                (fun θ => Rejected (⟨ρ, b, θ⟩ : Setup n) v)).card) * ρ.graph.degree v := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ this
      _ = ∑ θ ∈ Finset.range (2 * bigM n), 4 * ρ.graph.edgeFinset.card := by
          rw [← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.sum_const,
            Finset.card_range, smul_eq_mul]; ring
  have hne : (Finset.range (2 * bigM n)).Nonempty := by
    rw [Finset.nonempty_range_iff]; have := ma_bigM_ge n; omega
  obtain ⟨θ, hθ, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨θ, Finset.mem_range.1 hθ, hle⟩

end IntervalMaxCutEPTAS.MA
end

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.MA

variable {n : ℕ}

theorem ma_card_filter_sum (p : Fin n ⊕ Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter (fun u => p (Sum.inl u))).card +
      (Finset.univ.filter (fun u => p (Sum.inr u))).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

theorem ma_rkL_eq (J : Rep ℤ n) (v : Fin n) : rkL J v = ma_epos J (Sum.inl v) := by
  unfold rkL ma_epos
  rw [ma_card_filter_sum]
  have e1 : Finset.univ.filter (fun u => ma_ekey J (Sum.inl u) < ma_ekey J (Sum.inl v)) =
      Finset.univ.filter (fun u : Fin n => J.l u < J.l v ∨ (J.l u = J.l v ∧ u < v)) := by
    ext u; simp [ma_ekey_lt, Rep.ends, ma_etag, ma_eidx]
  have e2 : Finset.univ.filter (fun u => ma_ekey J (Sum.inr u) < ma_ekey J (Sum.inl v)) =
      Finset.univ.filter (fun u : Fin n => J.r u < J.l v) := by
    ext u; simp [ma_ekey_lt, Rep.ends, ma_etag, ma_eidx]
  rw [e1, e2]; ring

theorem ma_rkR_eq (J : Rep ℤ n) (v : Fin n) : rkR J v = ma_epos J (Sum.inr v) := by
  unfold rkR ma_epos
  rw [ma_card_filter_sum]
  have e1 : Finset.univ.filter (fun u => ma_ekey J (Sum.inl u) < ma_ekey J (Sum.inr v)) =
      Finset.univ.filter (fun u : Fin n => J.l u ≤ J.r v) := by
    ext u; simp [ma_ekey_lt, Rep.ends, ma_etag, ma_eidx, le_iff_lt_or_eq]
  have e2 : Finset.univ.filter (fun u => ma_ekey J (Sum.inr u) < ma_ekey J (Sum.inr v)) =
      Finset.univ.filter (fun u : Fin n => J.r u < J.r v ∨ (J.r u = J.r v ∧ u < v)) := by
    ext u; simp [ma_ekey_lt, Rep.ends, ma_etag, ma_eidx]
  rw [e1, e2]; ring

theorem ma_endsOf_rk (J : Rep ℤ n) : endsOf (rkL J) (rkR J) = ma_epos J := by
  funext a; rcases a with a | a
  · exact ma_rkL_eq J a
  · exact ma_rkR_eq J a

theorem rk_props_pf (J : Rep ℤ n) :
    Function.Injective (endsOf (rkL J) (rkR J)) ∧
    (∀ a, 1 ≤ endsOf (rkL J) (rkR J) a ∧ endsOf (rkL J) (rkR J) a ≤ 2 * n) ∧
    ∀ v, rkL J v < rkR J v := by
  rw [ma_endsOf_rk]
  refine ⟨ma_epos_inj J, ma_epos_range J, fun v => ?_⟩
  have h := (ma_rankOf J (ma_epos J) (ma_epos_admissible J)).lt v
  simpa [ma_rankOf, ma_rkL_eq, ma_rkR_eq] using h
end IntervalMaxCutEPTAS.Impl
end



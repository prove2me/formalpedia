-- Prove2me | solution 1 for OptLocalHamSim.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:19:04.032145+00:00
-- url     : https://prove2.me/submissions/00cb5e92-1e25-4ff7-8c84-81733c754ffa

import Mathlib
import Definitions.hex_ad.hex_bb.Def_OptLocalHamSim_LCUData

section
set_option autoImplicit false

namespace OptLocalHamSim.Dev.Lem9

open OptLocalHamSim

variable {n : Type} [Fintype n] [DecidableEq n] (d : LCUData n)

abbrev Letter : Type := Bool × Fin d.A × Fin d.B0

noncomputable def p1 (x : Letter d) : ℝ :=
  (if x.1 then d.a else 1 - d.a) * (1 / (d.A : ℝ)) * ((1 / 2 : ℝ) ^ (x.2.2 : ℕ) / d.Z0)

def nextb (x : Letter d) (b : ℕ) : ℕ :=
  if x.1 then (b + (x.2.2 : ℕ) + d.p + 1) % d.Lb else 0

def nexts (x : Letter d) (s : ℕ) : ℕ := if x.1 then s else s - 1

noncomputable def slot (x : Letter d) (m : ℕ) : ℂ :=
  (d.fJ x.2.2 : ℂ) * (d.gam m : ℂ) * d.χ x.2.1 *
    ∏ β : Fin d.m, (if (x.2.2 : ℕ).testBit β then d.zfac x.2.1 β else 1)

noncomputable def Zr : (k : ℕ) → ℕ → ℕ → (Fin k → Letter d) → ℂ
  | 0, _, _, _ => 1
  | k+1, s, b, z =>
    (if 0 < s ∧ (z 0).1 = true then slot d (z 0) (nextb d (z 0) b) else 1) *
      Zr k (nexts d (z 0) s) (nextb d (z 0) b) (Fin.tail z)

def Dr : (k : ℕ) → ℕ → (Fin k → Letter d) → ℕ
  | 0, _, _ => 0
  | k+1, s, z =>
    (if 0 < s ∧ (z 0).1 = true then d.p + ((z 0).2.2 : ℕ) + 1 else 0) +
      Dr k (nexts d (z 0) s) (Fin.tail z)

def Gr (x : Letter d) (s : ℕ) : Matrix n n ℂ :=
  if 0 < s then (if x.1 then d.P x.2.1 else d.C) else 1

def Wr : (k : ℕ) → ℕ → (Fin k → Letter d) → Matrix n n ℂ
  | 0, _, _ => 1
  | k+1, s, z => Wr k (nexts d (z 0) s) (Fin.tail z) * Gr d (z 0) s

/-! ### Relating the label quantities to the recursions -/

def cnt (z : d.Label) (u : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin d.N => (a : ℕ) < u ∧ (z a).1 = false).card

lemma cnt_zero (z : d.Label) : cnt d z 0 = 0 := by simp [cnt]

lemma cnt_succ (z : d.Label) (u : ℕ) (hu : u < d.N) :
    cnt d z (u+1) = cnt d z u + if (z ⟨u, hu⟩).1 = false then 1 else 0 := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter]
  have : ∀ a : Fin d.N, (if (a : ℕ) < u + 1 ∧ (z a).1 = false then 1 else 0)
      = (if (a : ℕ) < u ∧ (z a).1 = false then 1 else 0)
        + (if a = ⟨u, hu⟩ then (if (z ⟨u, hu⟩).1 = false then 1 else 0) else 0) := by
    intro a
    by_cases h : a = ⟨u, hu⟩
    · subst h; simp
    · have h' : (a : ℕ) ≠ u := fun e => h (Fin.ext e)
      have : ((a : ℕ) < u + 1) ↔ ((a : ℕ) < u) := by omega
      simp [h, this]
  rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_add_distrib]
  simp

lemma nexts_cnt (z : d.Label) (u : ℕ) (hu : u < d.N) :
    nexts d (z ⟨u, hu⟩) (d.r - cnt d z u) = d.r - cnt d z (u+1) := by
  rw [cnt_succ d z u hu]
  unfold nexts
  cases (z ⟨u, hu⟩).1
  · simp; omega
  · simp

lemma nextb_btil (z : d.Label) (u : ℕ) (hu : u < d.N) :
    nextb d (z ⟨u, hu⟩) (d.btilAux z u) = d.btilAux z (u+1) := by
  rw [LCUData.btilAux]
  simp only [hu, dif_pos]
  rfl

lemma active_iff (z : d.Label) (u : Fin d.N) :
    d.IsActive z u ↔ 0 < d.r - cnt d z u := by
  have : d.fsteps z u = cnt d z u := rfl
  unfold LCUData.IsActive
  rw [this]; omega

def sh (z : d.Label) (u k : ℕ) (h : u + k = d.N) : Fin k → Letter d :=
  fun i => z ⟨u + i, by omega⟩

lemma tail_sh (z : d.Label) (u k : ℕ) (h : u + (k+1) = d.N) :
    Fin.tail (sh d z u (k+1) h) = sh d z (u+1) k (by omega) := by
  funext i
  simp only [Fin.tail, sh, Fin.val_succ]
  congr 1
  exact Fin.ext (by simp; omega)

lemma rel (z : d.Label) : ∀ (k u : ℕ) (h : u + k = d.N),
    (Zr d k (d.r - cnt d z u) (d.btilAux z u) (sh d z u k h)
        = ∏ i : Fin k, d.ζ z ⟨u + i, by omega⟩) ∧
    (Dr d k (d.r - cnt d z u) (sh d z u k h)
        = ∑ i : Fin k, if d.IsActive z ⟨u + i, by omega⟩ ∧ (z ⟨u + i, by omega⟩).1 = true
            then d.p + ((z ⟨u + i, by omega⟩).2.2 : ℕ) + 1 else 0) ∧
    (Wr d k (d.r - cnt d z u) (sh d z u k h)
        = (List.ofFn fun i : Fin k => d.G z ⟨u + i, by omega⟩).reverse.prod) := by
  intro k
  induction k with
  | zero => intro u h; simp [Zr, Dr, Wr]
  | succ k ih =>
    intro u h
    have hu : u < d.N := by omega
    have h0 : sh d z u (k+1) h 0 = z ⟨u, hu⟩ := rfl
    have hshift : ∀ i : Fin k, (⟨u + (i.succ : ℕ), by simp; omega⟩ : Fin d.N)
        = ⟨u + 1 + i, by omega⟩ := fun i => Fin.ext (by simp; omega)
    have hz : (⟨u + ((0 : Fin (k+1)) : ℕ), by simp; omega⟩ : Fin d.N) = ⟨u, hu⟩ :=
      Fin.ext (by simp)
    obtain ⟨i1, i2, i3⟩ := ih (u+1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [Zr, h0, tail_sh, nexts_cnt d z u hu, nextb_btil d z u hu, i1, Fin.prod_univ_succ]
      congr 1
      · rw [hz]
        unfold LCUData.ζ
        have : d.btil z ⟨u, hu⟩ = d.btilAux z (u+1) := rfl
        rw [this]
        refine if_congr ?_ rfl rfl
        rw [active_iff]
      · exact Finset.prod_congr rfl fun i _ => by rw [hshift]
    · rw [Dr, h0, tail_sh, nexts_cnt d z u hu, i2, Fin.sum_univ_succ]
      congr 1
      · rw [hz]
        refine if_congr ?_ rfl rfl
        rw [active_iff]
      · exact Finset.sum_congr rfl fun i _ => by rw [hshift]
    · rw [Wr, h0, tail_sh, nexts_cnt d z u hu, i3, List.ofFn_succ, List.reverse_cons,
        List.prod_append, List.prod_singleton]
      congr 1
      · congr 3
        funext i
        rw [hshift]
      · rw [hz]
        unfold Gr LCUData.G
        exact if_congr (active_iff d z ⟨u, hu⟩).symm rfl rfl

lemma rel0 (z : d.Label) :
    Zr d d.N d.r 0 z = ∏ u, d.ζ z u ∧ Dr d d.N d.r z = d.deg z ∧ Wr d d.N d.r z = d.Wz z := by
  have := rel d z d.N 0 (by omega)
  have hs : sh d z 0 d.N (by omega) = z := by
    funext i; simp [sh]
  have hb : d.btilAux z 0 = 0 := rfl
  rw [hs, cnt_zero, hb, Nat.sub_zero] at this
  have e : ∀ i : Fin d.N, (⟨0 + (i : ℕ), by omega⟩ : Fin d.N) = i := fun i => Fin.ext (by simp)
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact Finset.prod_congr rfl fun i _ => by rw [e]
  · rw [h2, LCUData.deg, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by rw [e]
  · rw [h3, LCUData.Wz]
    congr 3
    funext i
    rw [e]

/-! ### The weighted word sums -/

noncomputable def V (k s b B : ℕ) : Matrix n n ℂ :=
  ∑ z : Fin k → Letter d, if Dr d k s z ≤ B then
    (((∏ i, p1 d (z i) : ℝ) : ℂ) * Zr d k s b z) • Wr d k s z else 0

lemma B0_pos : 0 < d.B0 := Nat.pow_pos (by norm_num)

lemma Z0_pos : 0 < d.Z0 := by
  unfold LCUData.Z0
  have : Nonempty (Fin d.B0) := ⟨⟨0, B0_pos d⟩⟩
  exact Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty

lemma sum_inner (hA : 0 < d.A) (t : ℝ) :
    (∑ l : Fin d.A, ∑ J : Fin d.B0, t * (1 / (d.A : ℝ)) * ((1 / 2 : ℝ) ^ (J : ℕ) / d.Z0)) = t := by
  have hZ := (Z0_pos d).ne'
  have hA' : (d.A : ℝ) ≠ 0 := by positivity
  simp_rw [← Finset.mul_sum, ← Finset.sum_div]
  have e : (∑ J : Fin d.B0, (1 / 2 : ℝ) ^ (J : ℕ)) = d.Z0 := rfl
  rw [e]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma sum_p1 (hA : 0 < d.A) : ∑ x : Letter d, p1 d x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, p1]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [sum_inner d hA, sum_inner d hA]
  ring

lemma inactive (k : ℕ) : ∀ (b : ℕ) (z : Fin k → Letter d),
    Zr d k 0 b z = 1 ∧ Dr d k 0 z = 0 ∧ Wr d k 0 z = 1 := by
  induction k with
  | zero => intro b z; simp [Zr, Dr, Wr]
  | succ k ih =>
    intro b z
    have hs : nexts d (z 0) 0 = 0 := by unfold nexts; split <;> rfl
    obtain ⟨h1, h2, h3⟩ := ih (nextb d (z 0) b) (Fin.tail z)
    refine ⟨?_, ?_, ?_⟩
    · rw [Zr, hs, h1]; simp
    · rw [Dr, hs, h2]; simp
    · rw [Wr, hs, h3]; simp [Gr]

lemma V_zero_s (hA : 0 < d.A) (k b B : ℕ) : V d k 0 b B = 1 := by
  unfold V
  have : ∀ z : Fin k → Letter d, (if Dr d k 0 z ≤ B then
      (((∏ i, p1 d (z i) : ℝ) : ℂ) * Zr d k 0 b z) • Wr d k 0 z else 0)
        = ((∏ i, p1 d (z i) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    intro z
    obtain ⟨h1, h2, h3⟩ := inactive d k b z
    rw [h1, h2, h3, mul_one, if_pos (Nat.zero_le _)]
  rw [Finset.sum_congr rfl fun z _ => this z, ← Finset.sum_smul, ← Complex.ofReal_sum,
    ← Fintype.prod_sum (fun (_ : Fin k) (x : Letter d) => p1 d x)]
  simp [sum_p1 d hA]

noncomputable def stepV (k s b B : ℕ) (x : Letter d) : Matrix n n ℂ :=
  if x.1 then
    (if d.p + (x.2.2 : ℕ) + 1 ≤ B then
      ((p1 d x : ℂ) * slot d x (nextb d x b)) •
        (V d k (s+1) (nextb d x b) (B - (d.p + (x.2.2 : ℕ) + 1)) * d.P x.2.1)
     else 0)
  else (p1 d x : ℂ) • (V d k s 0 B * d.C)

lemma V_succ (k s b B : ℕ) : V d (k+1) (s+1) b B = ∑ x : Letter d, stepV d k s b B x := by
  unfold V
  rw [← (Fin.consEquiv fun _ : Fin (k+1) => Letter d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have key : ∀ z : Fin k → Letter d,
      ((∏ i, p1 d ((Fin.cons x z : Fin (k+1) → Letter d) i) : ℝ) : ℂ)
        = (p1 d x : ℂ) * ((∏ i, p1 d (z i) : ℝ) : ℂ) := by
    intro z; rw [Fin.prod_univ_succ]; simp
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  unfold stepV
  cases hx : x.1
  · have hns : nexts d x (s+1) = s := by simp [nexts, hx]
    have hnb : nextb d x b = 0 := by simp [nextb, hx]
    simp only [Bool.false_eq_true, if_false]
    unfold V
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Dr, Zr, Wr, Fin.cons_zero, Fin.tail_cons, hx, hns, hnb, key, Gr,
      Bool.false_eq_true, and_false, if_false, zero_add, one_mul, Nat.succ_pos, if_true]
    split
    · rw [smul_mul_assoc, smul_smul, mul_assoc]
    · rw [zero_mul, smul_zero]
  · have hns : nexts d x (s+1) = s+1 := by simp [nexts, hx]
    simp only [if_true]
    have hD : ∀ z : Fin k → Letter d, Dr d (k+1) (s+1) (Fin.cons x z : Fin (k+1) → Letter d)
        = (d.p + (x.2.2 : ℕ) + 1) + Dr d k (s+1) z := by
      intro z
      simp [Dr, hx, hns]
    split
    · rename_i hB
      unfold V
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hD]
      have hiff : (d.p + (x.2.2 : ℕ) + 1) + Dr d k (s+1) z ≤ B
          ↔ Dr d k (s+1) z ≤ B - (d.p + (x.2.2 : ℕ) + 1) := by omega
      simp only [hiff]
      split
      · simp only [Zr, Wr, Fin.cons_zero, Fin.tail_cons, hx, hns, key, Gr, Nat.succ_pos,
          and_self, if_true]
        rw [smul_mul_assoc, smul_smul]
        congr 1
        ring
      · rw [zero_mul, smul_zero]
    · rename_i hB
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [hD]
      exact if_neg (by omega)

/-! ### Path recursion -/

noncomputable def e (l : Fin d.A) (q m : ℕ) : ℂ :=
  (-Complex.I * d.c l * (Complex.I * d.ω l) ^ q * (d.h : ℂ) ^ (q + 1)) /
    ((q.factorial : ℂ) * (m : ℂ))

noncomputable def U : ℕ → ℕ → ℕ → Matrix n n ℂ
  | 0, _, _ => 1
  | s+1, b, B =>
    U s 0 B * d.C +
      ∑ l : Fin d.A, ∑ q : Fin (d.Q+1),
        if _h : d.p ≤ (q : ℕ) ∧ (q : ℕ) + 1 ≤ B then
          e d l q (b + q + 1) • (U (s+1) (b + q + 1) (B - ((q : ℕ) + 1)) * d.P l)
        else 0
  termination_by s _ B => (s, B)

/-! ### The slot identity -/

lemma sum_bits (J k : ℕ) : (∑ β ∈ Finset.range k, if J.testBit β then 2 ^ β else 0) = J % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (J / 2 ^ k) with h | h <;> simp [h]

lemma prod_bits (x : ℂ) (J k : ℕ) (hJ : J < 2 ^ k) :
    (∏ β : Fin k, if J.testBit β then x ^ (2 ^ (β : ℕ)) else 1) = x ^ J := by
  rw [Fin.prod_univ_eq_prod_range (fun β => if J.testBit β then x ^ (2 ^ β) else 1)]
  have : ∀ β, (if J.testBit β then x ^ (2 ^ β) else 1)
      = x ^ (if J.testBit β then 2 ^ β else 0) := by
    intro β; split <;> simp
  rw [Finset.prod_congr rfl fun β _ => this β, Finset.prod_pow_eq_pow_sum, sum_bits,
    Nat.mod_eq_of_lt hJ]

lemma a_pos (hr : 1 ≤ d.r) : 0 < d.a := by
  unfold LCUData.a
  have : (2:ℝ) ^ (-(1 / (d.r:ℝ))) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
    have : (0:ℝ) < d.r := by exact_mod_cast hr
    exact neg_neg_of_pos (by positivity)
  linarith

lemma one_sub_a_pow (hr : 1 ≤ d.r) : (1 - d.a) ^ d.r = 1 / 2 := by
  unfold LCUData.a
  rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  have : (d.r:ℝ) ≠ 0 := by
    have : (0:ℝ) < d.r := by exact_mod_cast hr
    exact this.ne'
  rw [show -(1 / (d.r:ℝ)) * (d.r:ℝ) = -1 by field_simp, Real.rpow_neg_one]
  norm_num

lemma slot_identity (hA : 0 < d.A) (hr : 1 ≤ d.r) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (l : Fin d.A) (J : Fin d.B0) (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ d.Q) :
    (p1 d (true, l, J) : ℂ) * slot d (true, l, J) m = e d l (d.p + J) m := by
  have hz : (∏ β : Fin d.m, (if (J : ℕ).testBit β then d.zfac l β else 1))
      = (2 * Complex.I * d.ω l * d.h) ^ (J : ℕ) := by
    unfold LCUData.zfac
    exact prod_bits _ _ _ J.isLt
  have hg : d.gam m = 1 / (m : ℝ) := by
    unfold LCUData.gam; rw [if_pos ⟨hm1, hm⟩]
  have ha := (a_pos d hr).ne'
  have hZ := (Z0_pos d).ne'
  have ha' : (d.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  have hZ' : (d.Z0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ
  have hA' : (d.A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hcs' : (d.cs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hωs' : (d.ωs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hpf : (d.p.factorial : ℂ) ≠ 0 := by exact_mod_cast d.p.factorial_ne_zero
  have hJf : ((d.p + (J:ℕ)).factorial : ℂ) ≠ 0 := by exact_mod_cast (d.p + (J:ℕ)).factorial_ne_zero
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h2 : (2:ℂ) ^ (J:ℕ) ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold slot p1 e
  simp only [if_true]
  rw [hz, hg]
  unfold LCUData.fJ LCUData.χ LCUData.κ LCUData.tω
  push_cast
  rw [show (2 * Complex.I * (d.ω l : ℂ) * (d.h:ℂ)) = 2 * (Complex.I * (d.ω l : ℂ)) * (d.h:ℂ) by ring]
  generalize Complex.I * (d.ω l : ℂ) = w
  rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, one_pow, pow_add w, pow_succ (d.h:ℂ),
    pow_add (d.h:ℂ)]
  field_simp

lemma sum_J (hQ : d.p + 1 ≤ d.Q) {M : Type} [AddCommMonoid M] (B : ℕ) (hB : B ≤ d.Q) (g : ℕ → M) :
    (∑ J : Fin d.B0, if d.p + (J : ℕ) + 1 ≤ B then g (d.p + J) else 0)
      = ∑ q : Fin (d.Q+1), if d.p ≤ (q : ℕ) ∧ (q : ℕ) + 1 ≤ B then g q else 0 := by
  have hB0 : d.Q - d.p ≤ d.B0 := Nat.le_pow_clog one_lt_two _
  rw [Fin.sum_univ_eq_sum_range (fun J => if d.p + J + 1 ≤ B then g (d.p + J) else 0),
    Fin.sum_univ_eq_sum_range (fun q => if d.p ≤ q ∧ q + 1 ≤ B then g q else 0),
    ← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : (Finset.range d.B0).filter (fun J => d.p + J + 1 ≤ B) = Finset.range (B - d.p) := by
    ext J; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : (Finset.range (d.Q+1)).filter (fun q => d.p ≤ q ∧ q + 1 ≤ B) = Finset.Ico d.p B := by
    ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range]

lemma V_eq_U (hA : 0 < d.A) (hr : 1 ≤ d.r) (hQ : d.p + 1 ≤ d.Q) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs) :
    ∀ (k s b B : ℕ), s + B / (d.p+1) ≤ k → b + B ≤ d.Q →
      V d k s b B = (((1 - d.a) ^ s : ℝ) : ℂ) • U d s b B := by
  intro k
  induction k with
  | zero =>
    intro s b B hk _
    have hs : s = 0 := (Nat.add_eq_zero_iff.1 (Nat.le_zero.1 hk)).1
    subst hs
    rw [V_zero_s d hA, U]; simp
  | succ k ih =>
    intro s b B hk hbB
    cases s with
    | zero => rw [V_zero_s d hA, U]; simp
    | succ s =>
      have hLb : d.Q < d.Lb := by
        have := Nat.le_pow_clog one_lt_two (d.Q+1)
        unfold LCUData.Lb; omega
      have hfalse : ∀ (l : Fin d.A) (J : Fin d.B0), stepV d k s b B (false, l, J)
          = ((((1 - d.a) * (1 / (d.A : ℝ)) * ((1 / 2 : ℝ) ^ (J : ℕ) / d.Z0)) : ℝ) : ℂ)
              • (V d k s 0 B * d.C) := by
        intro l J
        simp [stepV, p1]
      have htrue : ∀ (l : Fin d.A) (J : Fin d.B0), stepV d k s b B (true, l, J)
          = if d.p + (J : ℕ) + 1 ≤ B then
              (fun q : ℕ => (((1 - d.a) ^ (s+1) : ℝ) : ℂ) •
                (e d l q (b + q + 1) • (U d (s+1) (b + q + 1) (B - (q + 1)) * d.P l)))
                (d.p + J)
            else 0 := by
        intro l J
        unfold stepV
        simp only [if_true]
        split
        · rename_i hJ
          have hm : b + (d.p + (J:ℕ)) + 1 ≤ d.Q := by omega
          have hnb : nextb d (true, l, J) b = b + (d.p + (J:ℕ)) + 1 := by
            unfold nextb
            simp only [if_true]
            rw [show b + (J:ℕ) + d.p + 1 = b + (d.p + (J:ℕ)) + 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hnb, slot_identity d hA hr hcs hωs l J _ (by omega) hm]
          have hk' : s + 1 + (B - (d.p + (J:ℕ) + 1)) / (d.p+1) ≤ k := by
            have h1 : (B - (d.p + (J:ℕ) + 1)) / (d.p+1) + 1 ≤ B / (d.p+1) := by
              rw [← Nat.add_div_right _ (Nat.succ_pos d.p)]
              exact Nat.div_le_div_right (by omega)
            omega
          rw [ih (s+1) _ _ hk' (by omega), smul_mul_assoc, smul_comm]
        · rfl
      have hk0 : s + B / (d.p+1) ≤ k := by omega
      rw [V_succ, Fintype.sum_prod_type, Fintype.sum_bool, U, smul_add]
      simp only [Fintype.sum_prod_type]
      rw [add_comm]
      congr 1
      · simp only [hfalse, ← Finset.sum_smul, ← Complex.ofReal_sum]
        rw [sum_inner d hA, ih s 0 B hk0 (by omega), smul_mul_assoc, smul_smul,
          ← Complex.ofReal_mul, ← pow_succ']
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [htrue]
        rw [sum_J d hQ B (by omega) (fun q => (((1 - d.a) ^ (s+1) : ℝ) : ℂ) •
                (e d l q (b + q + 1) • (U d (s+1) (b + q + 1) (B - (q + 1)) * d.P l))),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split
        · rfl
        · rw [smul_zero]

/-! ### Paths -/

abbrev Ins : Type := Fin d.A × Fin (d.Q + 1)

def wdeg {k : ℕ} (w : Fin k → Ins d) : ℕ := ∑ i, (((w i).2 : ℕ) + 1)

def wvalid {k : ℕ} (w : Fin k → Ins d) : Prop := ∀ i, d.p ≤ ((w i).2 : ℕ)

instance {k : ℕ} (w : Fin k → Ins d) : Decidable (wvalid d w) := by unfold wvalid; infer_instance

noncomputable def wcoef (b : ℕ) {k : ℕ} (w : Fin k → Ins d) : ℂ :=
  ∏ i, e d (w i).1 (w i).2 (b + ∑ a ∈ Finset.univ.filter (fun a => a ≤ i), (((w a).2 : ℕ) + 1))

def wP {k : ℕ} (w : Fin k → Ins d) : Matrix n n ℂ := (List.ofFn fun i => d.P (w i).1).reverse.prod

noncomputable def H (X : ℕ → Matrix n n ℂ) (k b B : ℕ) : Matrix n n ℂ :=
  ∑ w : Fin k → Ins d, if wvalid d w ∧ wdeg d w ≤ B then
    wcoef d b w • (X (B - wdeg d w) * (d.C * wP d w)) else 0

lemma H_zero (X : ℕ → Matrix n n ℂ) (b B : ℕ) : H d X 0 b B = X B * d.C := by
  unfold H
  rw [Fintype.sum_unique]
  simp [wvalid, wdeg, wcoef, wP]

lemma H_succ (X : ℕ → Matrix n n ℂ) (k b B : ℕ) :
    H d X (k+1) b B = ∑ v : Ins d, if d.p ≤ (v.2 : ℕ) ∧ (v.2 : ℕ) + 1 ≤ B then
      e d v.1 v.2 (b + v.2 + 1) •
        (H d X k (b + v.2 + 1) (B - ((v.2 : ℕ) + 1)) * d.P v.1) else 0 := by
  unfold H
  rw [← (Fin.consEquiv fun _ : Fin (k+1) => Ins d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  have hv : ∀ w : Fin k → Ins d, wvalid d (Fin.cons v w : Fin (k+1) → Ins d)
      ↔ d.p ≤ (v.2 : ℕ) ∧ wvalid d w := by
    intro w; unfold wvalid; rw [Fin.forall_fin_succ]; simp
  have hdg : ∀ w : Fin k → Ins d, wdeg d (Fin.cons v w : Fin (k+1) → Ins d)
      = ((v.2:ℕ) + 1) + wdeg d w := by
    intro w; unfold wdeg; rw [Fin.sum_univ_succ]; simp
  have hc : ∀ w : Fin k → Ins d, wcoef d b (Fin.cons v w : Fin (k+1) → Ins d)
      = e d v.1 v.2 (b + v.2 + 1) * wcoef d (b + v.2 + 1) w := by
    intro w
    unfold wcoef
    rw [Fin.prod_univ_succ]
    congr 1
    · rw [Fin.cons_zero]
      congr 1
      have : Finset.univ.filter (fun a : Fin (k+1) => a ≤ 0) = {0} := by
        ext a; simp
      rw [this, Finset.sum_singleton, Fin.cons_zero, add_assoc]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.cons_succ]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
      simp only [Fin.zero_le, if_true, Fin.cons_zero, Fin.cons_succ, Fin.succ_le_succ_iff]
      omega
  have hP : ∀ w : Fin k → Ins d, wP d (Fin.cons v w : Fin (k+1) → Ins d)
      = wP d w * d.P v.1 := by
    intro w
    unfold wP
    rw [List.ofFn_succ]
    simp
  split
  · rename_i hc'
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hiff : (wvalid d (Fin.cons v w : Fin (k+1) → Ins d)
          ∧ wdeg d (Fin.cons v w : Fin (k+1) → Ins d) ≤ B)
        ↔ (wvalid d w ∧ wdeg d w ≤ B - ((v.2:ℕ)+1)) := by
      rw [hv, hdg]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, by omega⟩
      · rintro ⟨h2, h3⟩; exact ⟨⟨hc'.1, h2⟩, by omega⟩
    simp only [hiff]
    split
    · rw [hc, hP, hdg, Nat.sub_add_eq, smul_mul_assoc, smul_smul]
      simp only [mul_assoc]
    · rw [zero_mul, smul_zero]
  · rename_i hc'
    refine Finset.sum_eq_zero fun w _ => if_neg ?_
    rw [hv, hdg]
    rintro ⟨⟨h1, _⟩, h3⟩
    exact hc' ⟨h1, by omega⟩

lemma H_vanish (X : ℕ → Matrix n n ℂ) (k b B : ℕ) (h : B < k) : H d X k b B = 0 := by
  refine Finset.sum_eq_zero fun w _ => if_neg ?_
  rintro ⟨_, h2⟩
  have : k ≤ wdeg d w := by
    unfold wdeg
    rw [Finset.sum_add_distrib]
    simp
  omega

lemma seg_eq_U (s : ℕ) : ∀ (B b : ℕ), B ≤ d.Q →
    (∑ k : Fin (d.Q+1), H d (U d s 0) k b B) = U d (s+1) b B := by
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro b hB
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [H_zero, U]
    congr 1
    simp only [H_succ]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    split
    · rename_i hc
      rw [← Finset.smul_sum, ← Finset.sum_mul]
      congr 2
      rw [← ih (B - ((q:ℕ)+1)) (by omega) (b + q + 1) (by omega),
        Fin.sum_univ_castSucc (n := d.Q)]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [H_vanish d _ d.Q _ _ (by omega), add_zero]
    · exact Finset.sum_const_zero

noncomputable def Φ (s B : ℕ) : Matrix n n ℂ :=
  ∑ Γ : Fin s → (Σ k : Fin (d.Q+1), (Fin k → Ins d)),
    if (∀ j, wvalid d (Γ j).2) ∧ (∑ j, wdeg d (Γ j).2) ≤ B then
      (∏ j, wcoef d 0 (Γ j).2) •
        (List.ofFn fun j => d.C * wP d (Γ j).2).reverse.prod
    else 0

lemma Φ_eq_U (s : ℕ) : ∀ B, B ≤ d.Q → Φ d s B = U d s 0 B := by
  induction s with
  | zero =>
    intro B _
    unfold Φ
    rw [Fintype.sum_unique, U]
    simp
  | succ s ih =>
    intro B hB
    rw [← seg_eq_U d s B 0 hB]
    unfold Φ H
    rw [← (Fin.consEquiv fun _ : Fin (s+1) => (Σ k : Fin (d.Q+1), (Fin k → Ins d))).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    have hv : ∀ Γ : Fin s → (Σ k : Fin (d.Q+1), (Fin k → Ins d)),
        (∀ j, wvalid d ((Fin.cons ⟨k, w⟩ Γ : Fin (s+1) → _) j).2)
          ↔ wvalid d w ∧ ∀ j, wvalid d (Γ j).2 := by
      intro Γ; rw [Fin.forall_fin_succ]; rfl
    have hdg : ∀ Γ : Fin s → (Σ k : Fin (d.Q+1), (Fin k → Ins d)),
        (∑ j, wdeg d ((Fin.cons ⟨k, w⟩ Γ : Fin (s+1) → _) j).2)
          = wdeg d w + ∑ j, wdeg d (Γ j).2 := by
      intro Γ; rw [Fin.sum_univ_succ]; rfl
    have hco : ∀ Γ : Fin s → (Σ k : Fin (d.Q+1), (Fin k → Ins d)),
        (∏ j, wcoef d 0 ((Fin.cons ⟨k, w⟩ Γ : Fin (s+1) → _) j).2)
          = wcoef d 0 w * ∏ j, wcoef d 0 (Γ j).2 := by
      intro Γ; rw [Fin.prod_univ_succ]; rfl
    have hW : ∀ Γ : Fin s → (Σ k : Fin (d.Q+1), (Fin k → Ins d)),
        (List.ofFn fun j => d.C * wP d ((Fin.cons ⟨k, w⟩ Γ : Fin (s+1) → _) j).2).reverse.prod
          = (List.ofFn fun j => d.C * wP d (Γ j).2).reverse.prod * (d.C * wP d w) := by
      intro Γ; rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]; rfl
    split
    · rename_i hc
      rw [← ih (B - wdeg d w) (by omega)]
      unfold Φ
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun Γ _ => ?_
      have hiff : ((∀ j, wvalid d ((Fin.cons ⟨k, w⟩ Γ : Fin (s+1) → _) j).2) ∧
            (∑ j, wdeg d ((Fin.cons ⟨k, w⟩ Γ : Fin (s+1) → _) j).2) ≤ B)
          ↔ ((∀ j, wvalid d (Γ j).2) ∧ (∑ j, wdeg d (Γ j).2) ≤ B - wdeg d w) := by
        rw [hv, hdg]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, by omega⟩
        · rintro ⟨h2, h3⟩; exact ⟨⟨hc.1, h2⟩, by omega⟩
      simp only [hiff]
      split
      · rw [hco, hW, smul_mul_assoc, smul_smul]
      · rw [zero_mul, smul_zero]
    · rename_i hc
      refine Finset.sum_eq_zero fun Γ _ => if_neg ?_
      rw [hv, hdg]
      rintro ⟨⟨h1, _⟩, h3⟩
      exact hc ⟨h1, by omega⟩

lemma AQ_eq_Φ : d.AQ = Φ d d.r d.Q := by
  unfold LCUData.AQ Φ
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun Γ _ => if_congr ?_ ?_ rfl
  · rfl
  · congr 1
    unfold LCUData.dpath wcoef e LCUData.bpath
    simp only [zero_add]

end OptLocalHamSim.Dev.Lem9

namespace OptLocalHamSim

open Dev.Lem9

theorem chk_lemma_9 {n : Type} [Fintype n] [DecidableEq n] (d : LCUData n) (hA : 0 < d.A)
    (hr : 1 ≤ d.r) (hQ : d.p + 1 ≤ d.Q) (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs) :
    ∑ z ∈ Finset.univ.filter (fun z : d.Label => d.deg z ≤ d.Q),
        (((2 * d.prob z : ℝ) : ℂ) * ∏ u, d.ζ z u) • d.Wz z = d.AQ := by
  have h1 : ∑ z ∈ Finset.univ.filter (fun z : d.Label => d.deg z ≤ d.Q),
        (((2 * d.prob z : ℝ) : ℂ) * ∏ u, d.ζ z u) • d.Wz z
      = (2:ℂ) • V d d.N d.r 0 d.Q := by
    unfold V
    rw [Finset.sum_filter, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    obtain ⟨hz, hD, hW⟩ := rel0 d z
    rw [hz, hD, hW]
    split
    · rw [smul_smul]
      congr 1
      have : d.prob z = ∏ i, p1 d (z i) := rfl
      rw [this]
      push_cast
      ring
    · rw [smul_zero]
  have hk : d.r + d.Q / (d.p+1) ≤ d.N := le_of_eq rfl
  rw [h1, V_eq_U d hA hr hQ hcs hωs d.N d.r 0 d.Q hk (by omega), one_sub_a_pow d hr, smul_smul,
    AQ_eq_Φ, Φ_eq_U d d.r d.Q le_rfl]
  norm_num

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_lemma_9 := @OptLocalHamSim.chk_lemma_9

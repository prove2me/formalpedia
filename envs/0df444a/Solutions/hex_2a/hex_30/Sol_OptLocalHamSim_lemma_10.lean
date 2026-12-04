-- Prove2me | solution 1 for OptLocalHamSim.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:27:33.634469+00:00
-- url     : https://prove2.me/submissions/4a2c9517-b897-4b92-8b40-a6ba5c450822

import Mathlib
import Definitions.hex_ad.hex_bb.Def_OptLocalHamSim_LCUData
import Theorems.hex_37.hex_fa.Thm_OptLocalHamSim_eq_34
import Theorems.hex_15.hex_1c.Thm_OptLocalHamSim_lemma_9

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

/-! ### Path recursion -/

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

/-! ### Paths -/

abbrev Ins : Type := Fin d.A × Fin (d.Q + 1)

def wvalid {k : ℕ} (w : Fin k → Ins d) : Prop := ∀ i, d.p ≤ ((w i).2 : ℕ)

instance {k : ℕ} (w : Fin k → Ins d) : Decidable (wvalid d w) := by unfold wvalid; infer_instance

end OptLocalHamSim.Dev.Lem9

namespace OptLocalHamSim

open Dev.Lem9

end OptLocalHamSim
end

section
set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

namespace OptLocalHamSim.Dev.Lem10

open OptLocalHamSim OptLocalHamSim.Dev.Lem9

/-! ### General facts -/

lemma summable_pi {V : Type} (f : V → ℝ) (hf0 : ∀ v, 0 ≤ f v) (hf : Summable f) (k : ℕ) :
    Summable (fun w : Fin k → V => ∏ i, f (w i)) ∧
      ∑' w : Fin k → V, ∏ i, f (w i) = (∑' v, f v) ^ k := by
  induction k with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    have h2 : Summable (fun x : V × (Fin k → V) => f x.1 * ∏ i, f (x.2 i)) :=
      Summable.mul_of_nonneg (f := f) (g := fun w : Fin k → V => ∏ i, f (w i)) hf ih.1 hf0
        (fun w => Finset.prod_nonneg fun i _ => hf0 _)
    have e : ∀ x : V × (Fin k → V),
        (∏ i, f ((Fin.consEquiv fun _ : Fin (k+1) => V) x i)) = f x.1 * ∏ i, f (x.2 i) := by
      intro x
      rw [Fin.prod_univ_succ]
      rfl
    refine ⟨?_, ?_⟩
    · exact (Equiv.summable_iff (Fin.consEquiv fun _ : Fin (k+1) => V)).1
        (h2.congr fun x => (e x).symm)
    · rw [← (Fin.consEquiv fun _ : Fin (k+1) => V).tsum_eq, tsum_congr e,
        ← Summable.tsum_mul_tsum (f := f) (g := fun w : Fin k → V => ∏ i, f (w i)) hf ih.1 h2,
        ih.2, pow_succ']

variable {n : Type} [Fintype n] [DecidableEq n]

lemma norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
  · exact le_of_eq norm_one

lemma norm_unitary_le (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have h2 : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, h1]
    exact norm_one_le
  nlinarith [norm_nonneg U]

lemma norm_list_le (l : List (Matrix n n ℂ)) (hl : ∀ M ∈ l, ‖M‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simpa using norm_one_le
  | cons a l ih =>
    rw [List.prod_cons]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_one₀ (hl a (by simp)) (norm_nonneg _) (ih fun M hM => hl M (by simp [hM]))

/-! ### Facts about the data -/

variable (d : LCUData n)

lemma ra_ge (hr : 1 ≤ d.r) : 1 / 2 ≤ (d.r : ℝ) * d.a := by
  have ha1 : d.a ≤ 1 := by
    unfold LCUData.a
    have : (0:ℝ) < (2:ℝ) ^ (-(1 / (d.r:ℝ))) := Real.rpow_pos_of_pos two_pos _
    linarith
  have h := one_add_mul_le_pow (a := -d.a) (by linarith) d.r
  rw [← sub_eq_add_neg, one_sub_a_pow d hr] at h
  linarith

lemma Z0_lt : d.Z0 < 2 := by
  unfold LCUData.Z0
  rw [Fin.sum_univ_eq_sum_range (fun J => (1/2:ℝ)^J), geom_sum_eq (by norm_num)]
  have : (0:ℝ) < (1/2)^d.B0 := by positivity
  rw [div_lt_iff_of_neg (by norm_num)]
  linarith

lemma fJ_nonneg (J : ℕ) : 0 ≤ d.fJ J := by unfold LCUData.fJ; positivity

lemma fJ_le (J : ℕ) : |d.fJ J| ≤ 1 := by
  rw [abs_of_nonneg (fJ_nonneg d J)]
  unfold LCUData.fJ
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)

lemma gam_le (b : ℕ) : |d.gam b| ≤ 1 := by
  unfold LCUData.gam
  split
  · rename_i h
    have : (1:ℝ) ≤ b := by exact_mod_cast h.1
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
    exact this
  · simp

lemma κ_nonneg (hr : 1 ≤ d.r) (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs) : 0 ≤ d.κ := by
  have := a_pos d hr
  have := Z0_pos d
  have h1 : 0 ≤ d.cs := by linarith
  have h2 : 0 ≤ d.ωs := by linarith
  unfold LCUData.κ LCUData.tω
  positivity

lemma χ_le (hr : 1 ≤ d.r) (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (hc : ∀ l, ‖d.c l‖ ≤ d.cs) (hω : ∀ l, |d.ω l| ≤ d.ωs) (l : Fin d.A) : ‖d.χ l‖ ≤ d.κ := by
  have hκ := κ_nonneg d hr hh hcs hωs
  have h1 : 0 < d.cs := by linarith
  have h2 : 0 < d.ωs := by linarith
  have e : ‖d.χ l‖ = d.κ * (‖d.c l‖ / d.cs) * (|d.ω l| / d.ωs) ^ d.p := by
    unfold LCUData.χ
    simp [abs_of_nonneg hκ, abs_of_pos h1, abs_of_pos h2]
  rw [e]
  have h3 : ‖d.c l‖ / d.cs ≤ 1 := (div_le_one h1).2 (hc l)
  have h4 : (|d.ω l| / d.ωs) ^ d.p ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one h2).2 (hω l))
  calc d.κ * (‖d.c l‖ / d.cs) * (|d.ω l| / d.ωs) ^ d.p ≤ d.κ * 1 * 1 := by gcongr
    _ = d.κ := by ring

lemma norm_zfac (hh : 0 < d.h) (l : Fin d.A) (β : ℕ) :
    ‖d.zfac l β‖ = (2 * |d.ω l| * d.h) ^ (2 ^ β) := by
  unfold LCUData.zfac
  simp [abs_of_pos hh]

/-- The basic weight of one insertion. -/
noncomputable def w0 (ξ : ℝ) : ℝ := d.cs * d.h * d.tω ^ d.p * ξ ^ (d.p+1) / d.p.factorial

lemma Aξ_eq (ξ : ℝ) : d.Aξ ξ = (d.A : ℝ) * (w0 d ξ * (1 - d.tω * ξ)⁻¹) := by
  unfold LCUData.Aξ w0
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

lemma tω_pos (hh : 0 < d.h) (hωs : 1 ≤ d.ωs) : 0 < d.tω := by
  unfold LCUData.tω
  have : 0 < d.ωs := by linarith
  positivity

lemma w0_nonneg (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ w0 d ξ := by
  have := tω_pos d hh hωs
  have : 0 ≤ d.cs := by linarith
  unfold w0
  positivity

/-! ### The finite representation -/

lemma insert_term (hA : 0 < d.A) (hr : 1 ≤ d.r) (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (hc : ∀ l, ‖d.c l‖ ≤ d.cs) (hω : ∀ l, |d.ω l| ≤ d.ωs) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (l : Fin d.A) (J : Fin d.B0) (m : ℕ) :
    p1 d (true, l, J) * ‖slot d (true, l, J) m‖ * ξ ^ (d.p + (J:ℕ) + 1)
      ≤ w0 d ξ * (d.tω * ξ) ^ (J:ℕ) := by
  have ha := a_pos d hr
  have hZ := Z0_pos d
  have hκ := κ_nonneg d hr hh hcs hωs
  have htω := tω_pos d hh hωs
  have hz : (∏ β : Fin d.m, (if (J : ℕ).testBit β then d.zfac l β else 1))
      = (2 * Complex.I * d.ω l * d.h) ^ (J : ℕ) := by
    unfold LCUData.zfac
    exact prod_bits _ _ _ J.isLt
  have hzn : ‖∏ β : Fin d.m, (if (J : ℕ).testBit β then d.zfac l β else 1)‖
      ≤ (2 * d.tω) ^ (J:ℕ) := by
    rw [hz, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have : ‖(2 * Complex.I * d.ω l * d.h : ℂ)‖ = 2 * (|d.ω l| * d.h) := by
      simp [abs_of_pos hh, mul_assoc]
    rw [this]
    unfold LCUData.tω
    gcongr
    exact hω l
  have hs : ‖slot d (true, l, J) m‖ ≤ d.κ * (2 * d.tω) ^ (J:ℕ) := by
    unfold slot
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    calc |d.fJ J| * |d.gam m| * ‖d.χ l‖ * _ ≤ 1 * 1 * d.κ * (2 * d.tω) ^ (J:ℕ) := by
          gcongr
          · exact fJ_le d _
          · exact gam_le d _
          · exact χ_le d hr hh hcs hωs hc hω l
      _ = d.κ * (2 * d.tω) ^ (J:ℕ) := by ring
  have hp : 0 ≤ p1 d (true, l, J) := by
    unfold p1
    simp only [if_true]
    positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hp)
    (pow_nonneg hξ _)) (le_of_eq ?_)
  have hA' : (d.A : ℝ) ≠ 0 := by positivity
  have h2 : (1/2:ℝ)^(J:ℕ) * (2:ℝ)^(J:ℕ) = 1 := by rw [← mul_pow]; norm_num
  have e1 : p1 d (true, l, J) * (d.κ * (2 * d.tω) ^ (J:ℕ)) * ξ ^ (d.p + (J:ℕ) + 1)
      = (d.a * d.κ / (d.A * d.Z0)) * ((1/2:ℝ)^(J:ℕ) * (2:ℝ)^(J:ℕ)) * ξ^(d.p+1)
          * (d.tω * ξ) ^ (J:ℕ) := by
    unfold p1
    simp only [if_true]
    rw [mul_pow, mul_pow, show d.p + (J:ℕ) + 1 = (d.p+1) + (J:ℕ) by omega, pow_add ξ]
    field_simp
  have e2 : d.a * d.κ / (d.A * d.Z0) = d.cs * d.h * d.tω ^ d.p / d.p.factorial := by
    unfold LCUData.κ
    have := ha.ne'
    have := hZ.ne'
    field_simp
  rw [e1, h2, e2]
  unfold w0
  ring

lemma insert_sum (hA : 0 < d.A) (hr : 1 ≤ d.r) (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (hc : ∀ l, ‖d.c l‖ ≤ d.cs) (hω : ∀ l, |d.ω l| ≤ d.ωs) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (htξ : d.tω * ξ < 1) (m : Fin d.A → Fin d.B0 → ℕ) :
    (∑ l : Fin d.A, ∑ J : Fin d.B0,
        p1 d (true, l, J) * ‖slot d (true, l, J) (m l J)‖ * ξ ^ (d.p + (J:ℕ) + 1))
      ≤ d.Aξ ξ := by
  have htω := tω_pos d hh hωs
  have h0 : 0 ≤ d.tω * ξ := mul_nonneg htω.le hξ
  have hgeo : (∑ J : Fin d.B0, (d.tω * ξ) ^ (J:ℕ)) ≤ (1 - d.tω * ξ)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun J => (d.tω * ξ)^J), ← tsum_geometric_of_lt_one h0 htξ]
    exact (summable_geometric_of_lt_one h0 htξ).sum_le_tsum _ fun i _ => pow_nonneg h0 i
  have h1 : ∀ l : Fin d.A, (∑ J : Fin d.B0,
        p1 d (true, l, J) * ‖slot d (true, l, J) (m l J)‖ * ξ ^ (d.p + (J:ℕ) + 1))
        ≤ w0 d ξ * (1 - d.tω * ξ)⁻¹ := by
    intro l
    refine le_trans (Finset.sum_le_sum fun J _ =>
      insert_term d hA hr hh hcs hωs hc hω hξ l J (m l J)) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hgeo (w0_nonneg d hh hcs hωs hξ)
  refine (Finset.sum_le_sum fun l _ => h1 l).trans (le_of_eq ?_)
  rw [Aξ_eq]
  simp

noncomputable def Mb (ξ : ℝ) (k s b : ℕ) : ℝ :=
  ∑ z : Fin k → Letter d, (∏ i, p1 d (z i)) * ‖Zr d k s b z‖ * ξ ^ Dr d k s z

lemma Mb_zero_s (hA : 0 < d.A) (ξ : ℝ) (k b : ℕ) : Mb d ξ k 0 b = 1 := by
  unfold Mb
  have : ∀ z : Fin k → Letter d, (∏ i, p1 d (z i)) * ‖Zr d k 0 b z‖ * ξ ^ Dr d k 0 z
      = ∏ i, p1 d (z i) := by
    intro z
    obtain ⟨h1, h2, _⟩ := inactive d k b z
    rw [h1, h2, norm_one, pow_zero, mul_one, mul_one]
  rw [Finset.sum_congr rfl fun z _ => this z,
    ← Fintype.prod_sum (fun (_ : Fin k) (x : Letter d) => p1 d x)]
  simp [sum_p1 d hA]

lemma p1_nonneg (hr : 1 ≤ d.r) (x : Letter d) : 0 ≤ p1 d x := by
  have ha := a_pos d hr
  have hZ := Z0_pos d
  have ha1 : 0 ≤ 1 - d.a := by
    unfold LCUData.a
    rw [sub_sub_cancel]
    exact (Real.rpow_pos_of_pos two_pos _).le
  unfold p1
  split <;> positivity

lemma Mb_le (hA : 0 < d.A) (hr : 1 ≤ d.r) (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (hc : ∀ l, ‖d.c l‖ ≤ d.cs) (hω : ∀ l, |d.ω l| ≤ d.ωs) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (htξ : d.tω * ξ < 1) (hAa : d.Aξ ξ ≤ d.a) :
    ∀ (k s b : ℕ), Mb d ξ k s b ≤ 1 := by
  intro k
  induction k with
  | zero => intro s b; simp [Mb, Zr, Dr]
  | succ k ih =>
    intro s b
    cases s with
    | zero => rw [Mb_zero_s d hA]
    | succ s =>
      have hstep : Mb d ξ (k+1) (s+1) b = ∑ x : Letter d,
          (p1 d x * ‖(if x.1 = true then slot d x (nextb d x b) else 1)‖ *
            ξ ^ (if x.1 = true then d.p + (x.2.2 : ℕ) + 1 else 0)) *
          Mb d ξ k (nexts d x (s+1)) (nextb d x b) := by
        unfold Mb
        rw [← (Fin.consEquiv fun _ : Fin (k+1) => Letter d).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Fin.consEquiv, Equiv.coe_fn_mk]
        have hP : (∏ i, p1 d ((Fin.cons x z : Fin (k+1) → Letter d) i))
            = p1 d x * ∏ i, p1 d (z i) := by
          rw [Fin.prod_univ_succ]; simp
        simp only [hP, Zr, Dr, Fin.cons_zero, Fin.tail_cons, Nat.succ_pos, true_and, norm_mul,
          pow_add]
        ring
      have h0 : ∀ (X : Bool) (l : Fin d.A) (J : Fin d.B0),
          0 ≤ p1 d (X, l, J) := fun X l J => p1_nonneg d hr _
      rw [hstep, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_prod_type]
      have ht : (∑ l : Fin d.A, ∑ J : Fin d.B0,
          (p1 d (true, l, J) * ‖(if (true, l, J).1 = true then
              slot d (true, l, J) (nextb d (true, l, J) b) else 1)‖ *
            ξ ^ (if (true, l, J).1 = true then d.p + ((true, l, J).2.2 : ℕ) + 1 else 0)) *
          Mb d ξ k (nexts d (true, l, J) (s+1)) (nextb d (true, l, J) b)) ≤ d.Aξ ξ := by
        refine le_trans (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun J _ => ?_)
          (insert_sum d hA hr hh hcs hωs hc hω hξ htξ (fun l J => nextb d (true, l, J) b))
        simp only [if_true]
        refine mul_le_of_le_one_right ?_ (ih _ _)
        exact mul_nonneg (mul_nonneg (h0 _ _ _) (norm_nonneg _)) (pow_nonneg hξ _)
      have hf : (∑ l : Fin d.A, ∑ J : Fin d.B0,
          (p1 d (false, l, J) * ‖(if (false, l, J).1 = true then
              slot d (false, l, J) (nextb d (false, l, J) b) else 1)‖ *
            ξ ^ (if (false, l, J).1 = true then d.p + ((false, l, J).2.2 : ℕ) + 1 else 0)) *
          Mb d ξ k (nexts d (false, l, J) (s+1)) (nextb d (false, l, J) b)) ≤ 1 - d.a := by
        have e : (∑ l : Fin d.A, ∑ J : Fin d.B0, p1 d (false, l, J)) = 1 - d.a := by
          simp only [p1, Bool.false_eq_true, if_false]
          exact sum_inner d hA _
        rw [← e]
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun J _ => ?_
        simp only [Bool.false_eq_true, if_false, norm_one, mul_one, pow_zero]
        exact mul_le_of_le_one_right (h0 _ _ _) (ih _ _)
      exact (add_le_add ht hf).trans (by linarith)

lemma finite_tail (hA : 0 < d.A) (hr : 1 ≤ d.r) (hQ : d.p + 1 ≤ d.Q) (hh : 0 < d.h)
    (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (hc : ∀ l, ‖d.c l‖ ≤ d.cs) (hω : ∀ l, |d.ω l| ≤ d.ωs)
    (hC : d.C ∈ Matrix.unitaryGroup n ℂ) (hP : ∀ l, d.P l ∈ Matrix.unitaryGroup n ℂ)
    {ξ : ℝ} (hξ : 1 < ξ) (htξ : d.tω * ξ < 1) (hAa : d.Aξ ξ ≤ d.a) :
    ‖d.AhatQ - d.AQ‖ ≤ 2 / ξ ^ d.Q := by
  have hξ0 : 0 < ξ := by linarith
  have e : d.AhatQ - d.AQ = ∑ z ∈ Finset.univ.filter (fun z : d.Label => ¬ d.deg z ≤ d.Q),
      (((2 * d.prob z : ℝ) : ℂ) * ∏ u, d.ζ z u) • d.Wz z := by
    rw [← OptLocalHamSim.lemma_9 d hA hr hQ hh hcs hωs, sub_eq_iff_eq_add']
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : d.Label => d.deg z ≤ d.Q) _).symm
  have hprob : ∀ z : d.Label, d.prob z = ∏ i, p1 d (z i) := fun z => rfl
  have hp0 : ∀ z : d.Label, 0 ≤ d.prob z := fun z => by
    rw [hprob]; exact Finset.prod_nonneg fun i _ => p1_nonneg d hr _
  have hW : ∀ z : d.Label, ‖d.Wz z‖ ≤ 1 := by
    intro z
    unfold LCUData.Wz
    refine norm_list_le _ fun M hM => ?_
    rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨u, rfl⟩ := hM
    unfold LCUData.G
    split
    · split
      · exact norm_unitary_le _ (hP _)
      · exact norm_unitary_le _ hC
    · exact norm_one_le
  set g : d.Label → ℝ := fun z => 2 * d.prob z * ‖∏ u, d.ζ z u‖ * ξ ^ d.deg z / ξ ^ d.Q with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    have := hp0 z
    rw [hg]; positivity
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ z ∈ Finset.univ.filter (fun z : d.Label => ¬ d.deg z ≤ d.Q),
      ‖(((2 * d.prob z : ℝ) : ℂ) * ∏ u, d.ζ z u) • d.Wz z‖ ≤ g z := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hdz : d.Q ≤ d.deg z := by omega
    have h2 : 1 ≤ ξ ^ d.deg z / ξ ^ d.Q := by
      rw [one_le_div (pow_pos hξ0 _)]
      exact pow_le_pow_right₀ hξ.le hdz
    have h3 : 0 ≤ 2 * d.prob z * ‖∏ u, d.ζ z u‖ := by
      have := hp0 z
      positivity
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two (hp0 z))]
    calc 2 * d.prob z * ‖∏ u, d.ζ z u‖ * ‖d.Wz z‖
        ≤ 2 * d.prob z * ‖∏ u, d.ζ z u‖ * 1 := mul_le_mul_of_nonneg_left (hW z) h3
      _ ≤ 2 * d.prob z * ‖∏ u, d.ζ z u‖ * (ξ ^ d.deg z / ξ ^ d.Q) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = g z := by rw [hg]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun z _ _ => hg0 z)).trans ?_
  have h4 : ∑ z, g z = 2 * Mb d ξ d.N d.r 0 / ξ ^ d.Q := by
    unfold Mb
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    obtain ⟨hz, hD, _⟩ := rel0 d z
    rw [hz, hD]
    simp only [hg, hprob]
    ring
  rw [h4]
  gcongr
  have := Mb_le d hA hr hh hcs hωs hc hω hξ0.le htξ hAa d.N d.r 0
  linarith

/-! ### The exact expansion -/

abbrev X : Type := Σ k : ℕ, (Fin k → Fin d.A) × (Fin k → ℕ)

def dx (x : X d) : ℕ := ∑ i, (d.p + x.2.2 i + 1)

noncomputable def T (x : X d) : Matrix n n ℂ := dysonTerm d.c d.ω d.P d.p d.h x

noncomputable def wt (ξ : ℝ) (v : Fin d.A × ℕ) : ℝ :=
  d.cs * (d.ωs * d.h) ^ (d.p + v.2) * d.h * ξ ^ (d.p + v.2 + 1) / ((d.p + v.2).factorial : ℝ)

lemma wt_nonneg (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (v : Fin d.A × ℕ) : 0 ≤ wt d ξ v := by
  have : 0 ≤ d.cs := by linarith
  have : 0 ≤ d.ωs := by linarith
  unfold wt
  positivity

lemma wt_le (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (v : Fin d.A × ℕ) : wt d ξ v ≤ w0 d ξ * (d.tω * ξ) ^ v.2 := by
  have htω := tω_pos d hh hωs
  have h1 : 0 ≤ d.cs := by linarith
  have e : wt d ξ v = (d.cs * d.h * d.tω ^ d.p * ξ ^ (d.p+1)) * (d.tω * ξ) ^ v.2
      / ((d.p + v.2).factorial : ℝ) := by
    unfold wt LCUData.tω
    rw [mul_pow (d.ωs * d.h) ξ, pow_add (d.ωs * d.h),
      show d.p + v.2 + 1 = (d.p+1) + v.2 by omega, pow_add ξ]
    ring
  rw [e]
  unfold w0
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)

lemma wt_sum (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (htξ : d.tω * ξ < 1) : Summable (wt d ξ) ∧ ∑' v, wt d ξ v ≤ d.Aξ ξ := by
  have htω := tω_pos d hh hωs
  have h0 : 0 ≤ d.tω * ξ := mul_nonneg htω.le hξ
  have hg : Summable (fun J : ℕ => w0 d ξ * (d.tω * ξ) ^ J) :=
    (summable_geometric_of_lt_one h0 htξ).mul_left _
  have hl : ∀ l : Fin d.A, Summable (fun J => wt d ξ (l, J)) := fun l =>
    Summable.of_nonneg_of_le (fun J => wt_nonneg d hh hcs hωs hξ _)
      (fun J => wt_le d hh hcs hωs hξ (l, J)) hg
  have hs : Summable (wt d ξ) := by
    rw [summable_prod_of_nonneg (fun v => wt_nonneg d hh hcs hωs hξ v)]
    exact ⟨hl, Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' hl, tsum_fintype, Aξ_eq]
  have : ∀ l : Fin d.A, ∑' J, wt d ξ (l, J) ≤ w0 d ξ * (1 - d.tω * ξ)⁻¹ := by
    intro l
    refine ((hl l).tsum_le_tsum (fun J => wt_le d hh hcs hωs hξ (l, J)) hg).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 htξ]
  refine (Finset.sum_le_sum fun l _ => this l).trans (le_of_eq ?_)
  simp

lemma T_bound (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (hc : ∀ l, ‖d.c l‖ ≤ d.cs) (hω : ∀ l, |d.ω l| ≤ d.ωs)
    (hP : ∀ l, d.P l ∈ Matrix.unitaryGroup n ℂ) {ξ : ℝ} (hξ : 0 ≤ ξ) (x : X d) :
    ‖T d x‖ * ξ ^ dx d x ≤ (∏ i, wt d ξ (x.2.1 i, x.2.2 i)) / (x.1.factorial : ℝ) := by
  obtain ⟨k, l, J⟩ := x
  have h1 : 0 ≤ d.cs := by linarith
  have h2 : 0 ≤ d.ωs := by linarith
  have hprod : ‖(List.ofFn fun i => d.P (l i)).reverse.prod‖ ≤ 1 := by
    refine norm_list_le _ fun M hM => ?_
    rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨u, rfl⟩ := hM
    exact norm_unitary_le _ (hP _)
  have hfac : ∀ i : Fin k,
      ‖(-Complex.I * d.c (l i) * (Complex.I * (d.ω (l i) : ℂ)) ^ (d.p + J i) *
          (d.h : ℂ) ^ (d.p + J i + 1)) /
        (((d.p + J i).factorial : ℂ) *
          ((∑ a ∈ Finset.univ.filter (fun a => a ≤ i), (d.p + J a + 1) : ℕ) : ℂ))‖
        * ξ ^ (d.p + J i + 1)
      ≤ wt d ξ (l i, J i) / ((i:ℕ) + 1 : ℝ) := by
    intro i
    set b : ℕ := ∑ a ∈ Finset.univ.filter (fun a => a ≤ i), (d.p + J a + 1) with hb
    have hbi : (i:ℕ) + 1 ≤ b := by
      have h3 : (Finset.univ.filter (fun a : Fin k => a ≤ i)).card = (i:ℕ) + 1 := by
        rw [Finset.filter_ge_eq_Iic, Fin.card_Iic]
      rw [← h3, hb, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun a _ => by omega
    have hbi' : ((i:ℕ):ℝ) + 1 ≤ (b:ℝ) := by exact_mod_cast hbi
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      norm_pow, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hh]
    unfold wt
    dsimp only
    have hnum : ‖d.c (l i)‖ * |d.ω (l i)| ^ (d.p + J i) * d.h ^ (d.p + J i + 1)
        ≤ d.cs * (d.ωs * d.h) ^ (d.p + J i) * d.h := by
      rw [mul_pow, pow_succ d.h]
      calc ‖d.c (l i)‖ * |d.ω (l i)| ^ (d.p + J i) * (d.h ^ (d.p + J i) * d.h)
          ≤ d.cs * d.ωs ^ (d.p + J i) * (d.h ^ (d.p + J i) * d.h) := by
            gcongr
            · exact hc _
            · exact hω _
        _ = _ := by ring
    rw [div_mul_eq_mul_div, div_div]
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (pow_nonneg hξ _))
      (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hbi' (by positivity)
  have hfacprod : (∏ i : Fin k, (((i:ℕ):ℝ) + 1)) = (k.factorial : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => ((i:ℝ) + 1)),
      ← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  unfold T dysonTerm dx
  dsimp only
  rw [norm_smul, ← Finset.prod_pow_eq_pow_sum, norm_prod]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) hprod)
    (Finset.prod_nonneg fun _ _ => pow_nonneg hξ _)) ?_
  rw [← Finset.prod_mul_distrib, ← hfacprod, ← Finset.prod_div_distrib]
  exact Finset.prod_le_prod
    (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hξ _)) (fun i _ => hfac i)

attribute [local irreducible] T wt in
lemma T_sum (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (hc : ∀ l, ‖d.c l‖ ≤ d.cs) (hω : ∀ l, |d.ω l| ≤ d.ωs)
    (hP : ∀ l, d.P l ∈ Matrix.unitaryGroup n ℂ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (htξ : d.tω * ξ < 1) :
    Summable (fun x => ‖T d x‖ * ξ ^ dx d x) ∧
      ∑' x, ‖T d x‖ * ξ ^ dx d x ≤ Real.exp (d.Aξ ξ) := by
  let e : (Σ k : ℕ, Fin k → Fin d.A × ℕ) ≃ X d :=
    Equiv.sigmaCongrRight fun k =>
      Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin d.A) (fun _ => ℕ)
  obtain ⟨hw, hwle⟩ := wt_sum d hh hcs hωs hξ htξ
  have hw0 := wt_nonneg d hh hcs hωs hξ
  set M := ∑' v, wt d ξ v with hM
  have hM0 : 0 ≤ M := tsum_nonneg hw0
  let g : (Σ k : ℕ, Fin k → Fin d.A × ℕ) → ℝ := fun y =>
    (∏ i, wt d ξ (y.2 i)) / (y.1.factorial : ℝ)
  have hg0 : ∀ y, 0 ≤ g y := fun y =>
    div_nonneg (Finset.prod_nonneg fun i _ => hw0 _) (Nat.cast_nonneg _)
  have hfib : ∀ k, ∑' w : Fin k → Fin d.A × ℕ, g ⟨k, w⟩ = M ^ k / (k.factorial : ℝ) := by
    intro k
    change ∑' w : Fin k → Fin d.A × ℕ, (∏ i, wt d ξ (w i)) / (k.factorial : ℝ) = _
    rw [tsum_div_const, (summable_pi (wt d ξ) hw0 hw k).2]
  have hg : Summable g := by
    rw [summable_sigma_of_nonneg hg0]
    refine ⟨fun k => ?_, ?_⟩
    · change Summable (fun w : Fin k → Fin d.A × ℕ => (∏ i, wt d ξ (w i)) / (k.factorial : ℝ))
      exact (summable_pi (wt d ξ) hw0 hw k).1.div_const _
    exact (Real.summable_pow_div_factorial M).congr fun k => (hfib k).symm
  have hgs : ∑' y, g y ≤ Real.exp (d.Aξ ξ) := by
    rw [hg.tsum_sigma, tsum_congr hfib]
    have : ∑' k : ℕ, M ^ k / (k.factorial : ℝ) = Real.exp M := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [this]
    exact Real.exp_le_exp.2 hwle
  have hle : ∀ y, ‖T d (e y)‖ * ξ ^ dx d (e y) ≤ g y := fun y =>
    T_bound d hh hcs hωs hc hω hP hξ (e y)
  have h0 : ∀ y, 0 ≤ ‖T d (e y)‖ * ξ ^ dx d (e y) := fun y =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hξ _)
  have hs := Summable.of_nonneg_of_le h0 hle hg
  refine ⟨(Equiv.summable_iff e).1 hs, ?_⟩
  rw [← e.tsum_eq]
  exact (hs.tsum_le_tsum hle hg).trans hgs

noncomputable def Gm {k : ℕ} (y : Fin k → X d) : Matrix n n ℂ :=
  (List.ofFn fun j => d.C * T d (y j)).reverse.prod

lemma Gm_cons {k : ℕ} (x : X d) (y : Fin k → X d) :
    Gm d (Fin.cons x y : Fin (k+1) → X d) = Gm d y * (d.C * T d x) := by
  unfold Gm
  rw [List.ofFn_succ]
  simp

attribute [local irreducible] T in
lemma Gm_sum (hC : d.C ∈ Matrix.unitaryGroup n ℂ) {ξ : ℝ} (hξ : 1 ≤ ξ)
    (hT : Summable (fun x => ‖T d x‖ * ξ ^ dx d x)) (E : Matrix n n ℂ) (hE : HasSum (T d) E)
    (k : ℕ) :
    (∀ y : Fin k → X d, ‖Gm d y‖ * ξ ^ (∑ j, dx d (y j)) ≤
        ∏ j, ‖T d (y j)‖ * ξ ^ dx d (y j)) ∧ HasSum (Gm d (k := k)) ((d.C * E) ^ k) := by
  have hξ0 : 0 ≤ ξ := by linarith
  have h0 : ∀ x, 0 ≤ ‖T d x‖ * ξ ^ dx d x := fun x =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hξ0 _)
  have hb : ∀ (k : ℕ) (y : Fin k → X d), ‖Gm d y‖ ≤ ∏ j, ‖T d (y j)‖ := by
    intro k
    induction k with
    | zero => intro y; simpa [Gm] using (norm_one_le (n := n))
    | succ k ih =>
      intro y
      obtain ⟨x, y', rfl⟩ : ∃ x, ∃ y' : Fin k → X d, y = Fin.cons x y' :=
        ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
      rw [Gm_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_comm]
      refine (norm_mul_le _ _).trans (mul_le_mul (ih y') ?_ (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (norm_unitary_le _ hC))
  have hw : ∀ (k : ℕ) (y : Fin k → X d), ‖Gm d y‖ * ξ ^ (∑ j, dx d (y j)) ≤
      ∏ j, ‖T d (y j)‖ * ξ ^ dx d (y j) := by
    intro k y
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_right (hb k y) (pow_nonneg hξ0 _)
  have hTn : Summable (fun x => ‖T d x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun x => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hξ)) hT
  have hGn : ∀ k : ℕ, Summable (fun y : Fin k → X d => ‖Gm d y‖) := fun k =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb k)
      (summable_pi _ (fun x => norm_nonneg (T d x)) hTn k).1
  refine ⟨hw k, ?_⟩
  induction k with
  | zero =>
    have : (d.C * E) ^ 0 = Gm d (default : Fin 0 → X d) := by simp [Gm]
    rw [this]
    exact hasSum_unique _
  | succ k ih =>
    have hCT : Summable (fun x => ‖d.C * T d x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x =>
        (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
          (norm_unitary_le _ hC))) hTn
    have hCs : HasSum (fun x => d.C * T d x) (d.C * E) := hE.mul_left _
    have hprod : Summable (fun z : (Fin k → X d) × X d => Gm d z.1 * (d.C * T d z.2)) :=
      summable_mul_of_summable_norm (f := Gm d (k := k)) (g := fun x => d.C * T d x) (hGn k) hCT
    have h2 := HasSum.mul (f := Gm d (k := k)) (g := fun x => d.C * T d x) ih hCs hprod
    rw [← pow_succ] at h2
    let e : (Fin k → X d) × X d ≃ (Fin (k+1) → X d) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ : Fin (k+1) => X d)
    refine (Equiv.hasSum_iff e).1 (h2.congr_fun fun z => ?_)
    exact Gm_cons d z.2 z.1

def toX (Γ : d.Path) (j : Fin d.r) : X d :=
  ⟨((Γ j).1 : ℕ), fun i => ((Γ j).2 i).1, fun i => (((Γ j).2 i).2 : ℕ) - d.p⟩

lemma dx_toX (Γ : d.Path) (hv : d.PathValid Γ) : ∑ j, dx d (toX d Γ j) = d.pdeg Γ := by
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  dsimp only [toX]
  rw [Nat.add_sub_cancel' (hv j i)]

lemma Gm_toX (Γ : d.Path) (hv : d.PathValid Γ) :
    Gm d (toX d Γ) = d.dpath Γ • d.Wpath Γ := by
  have key : ∀ (k : ℕ) (a : Fin k → ℂ) (M : Fin k → Matrix n n ℂ),
      (List.ofFn fun j => d.C * (a j • M j)).reverse.prod
        = (∏ j, a j) • (List.ofFn fun j => d.C * M j).reverse.prod := by
    intro k
    induction k with
    | zero => intro a M; simp
    | succ k ih =>
      intro a M
      rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.reverse_cons, List.prod_append,
        List.prod_append, ih (fun j => a j.succ) (fun j => M j.succ), Fin.prod_univ_succ,
        List.prod_singleton, List.prod_singleton, mul_smul_comm, smul_mul_smul_comm,
        mul_comm (a 0)]
  unfold Gm T dysonTerm
  rw [key]
  unfold LCUData.dpath LCUData.Wpath
  congr 1
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  have h1 : ∀ a, d.p + ((((Γ j).2 a).2 : ℕ) - d.p) = (((Γ j).2 a).2 : ℕ) := fun a =>
    Nat.add_sub_cancel' (hv j a)
  unfold LCUData.bpath
  dsimp only [toX]
  simp only [h1]
  erw [h1 i]
  rfl

lemma exact_tail (hQ : d.p + 1 ≤ d.Q) (hC : d.C ∈ Matrix.unitaryGroup n ℂ) {ξ : ℝ} (hξ : 1 < ξ)
    (hT : Summable (fun x => ‖T d x‖ * ξ ^ dx d x))
    (hTle : ∑' x, ‖T d x‖ * ξ ^ dx d x ≤ Real.exp (d.Aξ ξ))
    (E : Matrix n n ℂ) (hE : HasSum (T d) E) (hrA : d.r * d.Aξ ξ ≤ 1 / 8) :
    ‖d.AQ - (d.C * E) ^ d.r‖ ≤ Real.exp (1/8) / ξ ^ d.Q := by
  classical
  have hξ0 : 0 < ξ := by linarith
  have h0 : ∀ x, 0 ≤ ‖T d x‖ * ξ ^ dx d x := fun x =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hξ0.le _)
  obtain ⟨hw, hG⟩ := Gm_sum d hC hξ.le hT E hE d.r
  set P := Finset.univ.filter (fun Γ : d.Path => d.PathValid Γ ∧ d.pdeg Γ ≤ d.Q) with hPdef
  set s := P.image (toX d) with hs
  have hinj : Set.InjOn (toX d) P := by
    intro Γ hΓ Γ' hΓ' h
    rw [hPdef, Finset.coe_filter] at hΓ hΓ'
    have hv := hΓ.2.1
    have hv' := hΓ'.2.1
    funext j
    have hj := congrFun h j
    have key : ∀ a b : (Σ k : Fin (d.Q + 1), (Fin k → Fin d.A × Fin (d.Q + 1))),
        (∀ i, d.p ≤ ((a.2 i).2 : ℕ)) → (∀ i, d.p ≤ ((b.2 i).2 : ℕ)) →
        (⟨(a.1 : ℕ), fun i => (a.2 i).1, fun i => ((a.2 i).2 : ℕ) - d.p⟩ : X d)
          = ⟨(b.1 : ℕ), fun i => (b.2 i).1, fun i => ((b.2 i).2 : ℕ) - d.p⟩ → a = b := by
      rintro ⟨k, f⟩ ⟨k', f'⟩ hf hf' heq
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 heq
      obtain rfl : k = k' := Fin.ext h1
      have h3 := eq_of_heq h2
      obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      have : f = f' := by
        funext i
        refine Prod.ext (congrFun h4 i) (Fin.ext ?_)
        have h6 := congrFun h5 i
        have h7 := hf i
        have h8 := hf' i
        dsimp only at h6 h7 h8
        omega
      rw [this]
    exact key _ _ (hv j) (hv' j) hj
  have hsum : ∑ y ∈ s, Gm d y = d.AQ := by
    rw [hs, Finset.sum_image hinj]
    unfold LCUData.AQ
    refine Finset.sum_congr rfl fun Γ hΓ => ?_
    rw [Finset.mem_filter] at hΓ
    exact Gm_toX d Γ hΓ.2.1
  have hmem : ∀ y : Fin d.r → X d, y ∉ s → d.Q ≤ ∑ j, dx d (y j) := by
    intro y hy
    by_contra hlt
    apply hy
    have hle : ∑ j, dx d (y j) ≤ d.Q := by omega
    have hj : ∀ j, dx d (y j) ≤ d.Q := fun j =>
      (Finset.single_le_sum (f := fun j => dx d (y j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans hle
    have hk : ∀ j, (y j).1 < d.Q + 1 := by
      intro j
      have : (y j).1 ≤ dx d (y j) := by
        unfold dx
        rw [Finset.sum_add_distrib]
        simp
      have := hj j
      omega
    have hq : ∀ j (i : Fin (y j).1), d.p + (y j).2.2 i < d.Q + 1 := by
      intro j i
      have : d.p + (y j).2.2 i + 1 ≤ dx d (y j) :=
        Finset.single_le_sum (f := fun i => d.p + (y j).2.2 i + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have := hj j
      omega
    let Γ : d.Path := fun j => ⟨⟨(y j).1, hk j⟩,
      fun i => ((y j).2.1 i, ⟨d.p + (y j).2.2 i, hq j i⟩)⟩
    have hv : d.PathValid Γ := fun j i => Nat.le_add_right _ _
    have hto : toX d Γ = y := by
      funext j
      have e : (fun i => d.p + (y j).2.2 i - d.p) = (y j).2.2 := by
        funext i; omega
      change (⟨(y j).1, (y j).2.1, fun i => d.p + (y j).2.2 i - d.p⟩ : X d) = y j
      rw [e]
    rw [hs, Finset.mem_image]
    refine ⟨Γ, ?_, hto⟩
    rw [hPdef, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hv, ?_⟩
    rw [← dx_toX d Γ hv, hto]
    exact hle
  set g : (Fin d.r → X d) → ℝ := fun y => ∏ j, ‖T d (y j)‖ * ξ ^ dx d (y j) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => Finset.prod_nonneg fun _ _ => h0 _
  obtain ⟨hgs, hgt⟩ := summable_pi _ h0 hT d.r
  have hgle : ∑' y, g y ≤ Real.exp (1/8) := by
    rw [hg, hgt]
    refine (pow_le_pow_left₀ (tsum_nonneg h0) hTle _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 hrA
  have hsplit : (d.C * E) ^ d.r - d.AQ
      = ∑' y : { y // y ∉ s }, Gm d (y : Fin d.r → X d) := by
    rw [← hsum, ← hG.tsum_eq, sub_eq_iff_eq_add']
    exact (hG.summable.sum_add_tsum_subtype_compl s).symm
  have hbound : ∀ y : { y // y ∉ s }, ‖Gm d (y : Fin d.r → X d)‖ ≤ g y / ξ ^ d.Q := by
    intro y
    rw [le_div_iff₀ (pow_pos hξ0 _)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hw y.1)
    exact pow_le_pow_right₀ hξ.le (hmem y.1 y.2)
  have hsub : Summable (fun y : { y // y ∉ s } => g y / ξ ^ d.Q) :=
    (hgs.subtype _).div_const _
  have hn : Summable (fun y : { y // y ∉ s } => ‖Gm d (y : Fin d.r → X d)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsub
  rw [norm_sub_rev, hsplit]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hbound hsub).trans ?_)
  rw [tsum_div_const]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hξ0.le _)
  refine le_trans ?_ hgle
  exact Summable.tsum_subtype_le g _ hg0 hgs

end OptLocalHamSim.Dev.Lem10

namespace OptLocalHamSim

open Dev.Lem10

theorem chk_lemma_10 {n : Type} [Fintype n] [DecidableEq n] (d : LCUData n) (hA : 0 < d.A)
    (hr : 1 ≤ d.r) (hQ : d.p + 1 ≤ d.Q) (hh : 0 < d.h) (hcs : 1 ≤ d.cs) (hωs : 1 ≤ d.ωs)
    (hc : ∀ l, ‖d.c l‖ ≤ d.cs) (hω : ∀ l, |d.ω l| ≤ d.ωs)
    (hC : d.C ∈ Matrix.unitaryGroup n ℂ) (hP : ∀ l, d.P l ∈ Matrix.unitaryGroup n ℂ)
    (E : ℝ → Matrix n n ℂ) (hE : SolvesResidual d.c d.ω d.P d.p E)
    (ξ : ℝ) (hξ : 1 < ξ) (htξ : d.tω * ξ < 1) :
    (d.r * d.Aξ ξ ≤ 1 / 8 →
      ‖d.AhatQ - (d.C * E d.h) ^ d.r‖ ≤ (Real.exp (1 / 8) + 2) / ξ ^ d.Q) ∧
    (d.r * d.Aξ ξ ≤ 1 / 8 → d.tω * ξ ≤ 1 / 2 →
      (∀ J : ℕ, |d.fJ J| ≤ 1) ∧ (∀ b : ℕ, |d.gam b| ≤ 1) ∧
      (∀ l, ξ ^ (d.p + 1) * ‖d.χ l‖ < 1 / 2) ∧
      (∀ l, ∀ β < d.m, ξ ^ (2 ^ β) * ‖d.zfac l β‖ ≤ 1) ∧
      (∀ l, ‖d.χ l‖ ≤ 1) ∧ (∀ l, ∀ β < d.m, ‖d.zfac l β‖ ≤ 1)) := by
  have hξ0 : 0 < ξ := by linarith
  have ha := Dev.Lem9.a_pos d hr
  have hr' : (1:ℝ) ≤ d.r := by exact_mod_cast hr
  have hra := ra_ge d hr
  have hA4 : d.r * d.Aξ ξ ≤ 1 / 8 → d.Aξ ξ ≤ d.a / 4 := by
    intro h
    have : (d.r:ℝ) * d.Aξ ξ ≤ (d.r:ℝ) * (d.a / 4) := by
      have e : (d.r:ℝ) * (d.a / 4) = ((d.r:ℝ) * d.a) / 4 := by ring
      rw [e]; linarith
    exact le_of_mul_le_mul_left this (by linarith)
  constructor
  · intro hrA
    have hAa : d.Aξ ξ ≤ d.a := (hA4 hrA).trans (by linarith)
    have h1 := finite_tail d hA hr hQ hh hcs hωs hc hω hC hP hξ htξ hAa
    obtain ⟨hT, hTle⟩ := T_sum d hh hcs hωs hc hω hP hξ0.le htξ
    have hES : HasSum (T d) (E d.h) :=
      (OptLocalHamSim.eq_34 d.A d.c d.ω d.P d.p E hE d.h hh).2
    have h2 := exact_tail d hQ hC hξ hT hTle (E d.h) hES hrA
    refine (norm_sub_le_norm_sub_add_norm_sub _ d.AQ _).trans ?_
    rw [add_div, add_comm (Real.exp (1/8) / _)]
    exact add_le_add h1 h2
  · intro hrA htξ2
    have htω := tω_pos d hh hωs
    have hχ : ∀ l, ξ ^ (d.p + 1) * ‖d.χ l‖ < 1 / 2 := by
      intro l
      have h1 := χ_le d hr hh hcs hωs hc hω l
      have hZ := Dev.Lem9.Z0_pos d
      have hZ2 := Z0_lt d
      have h0 : 0 < 1 - d.tω * ξ := by linarith
      have h01 : 1 - d.tω * ξ ≤ 1 := by
        have := mul_nonneg htω.le hξ0.le
        linarith
      have e : ξ ^ (d.p + 1) * d.κ = (d.Aξ ξ / d.a) * (d.Z0 * (1 - d.tω * ξ)) := by
        unfold LCUData.κ LCUData.Aξ
        have := ha.ne'
        have := h0.ne'
        field_simp
      have h2 : d.Aξ ξ / d.a ≤ 1 / 4 := by
        rw [div_le_iff₀ ha]
        have := hA4 hrA
        linarith
      have h3 : d.Z0 * (1 - d.tω * ξ) < 2 := by
        have := mul_le_of_le_one_right hZ.le h01
        linarith
      have h4 : ξ ^ (d.p + 1) * ‖d.χ l‖ ≤ ξ ^ (d.p + 1) * d.κ :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hξ0.le _)
      have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hZ.le h0.le)
      rw [e] at h4
      linarith
    have hz : ∀ l, ∀ β < d.m, ξ ^ (2 ^ β) * ‖d.zfac l β‖ ≤ 1 := by
      intro l β _
      rw [norm_zfac d hh, ← mul_pow]
      have h1 : |d.ω l| * d.h ≤ d.tω := by
        unfold LCUData.tω
        exact mul_le_mul_of_nonneg_right (hω l) hh.le
      have h2 := mul_le_mul_of_nonneg_left h1 hξ0.le
      refine pow_le_one₀ (by positivity) ?_
      linarith
    refine ⟨fJ_le d, gam_le d, hχ, hz, fun l => ?_, fun l β hβ => ?_⟩
    · have h1 : ‖d.χ l‖ ≤ ξ ^ (d.p + 1) * ‖d.χ l‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hξ.le)
      linarith [hχ l]
    · exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hξ.le)).trans (hz l β hβ)

end OptLocalHamSim
end

theorem solution : type_of% @OptLocalHamSim.chk_lemma_10 := @OptLocalHamSim.chk_lemma_10

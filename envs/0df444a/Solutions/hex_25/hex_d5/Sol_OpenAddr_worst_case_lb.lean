-- Prove2me | solution 1 for OpenAddr.worst_case_lb
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T00:03:08.317965+00:00
-- url     : https://prove2.me/submissions/26d54387-50b9-496d-9957-87fabd01a579

import Mathlib
import Definitions.hex_a1.hex_cb.Def_OpenAddr
set_option autoImplicit false


open Finset

namespace OpenAddr
namespace WCLB

variable {n H : ℕ}

/-- Expectation over `k` further i.i.d. probe sequences. -/
noncomputable def ev (P : PMF (Seq n H)) : ℕ → (List (Seq n H) → ℝ) → List (Seq n H) → ℝ
  | 0, f, l => f l
  | k + 1, f, l => ∑ h, (P h).toReal * ev P k f (l ++ [h])

/-- All sequences of the list lie in the support. -/
def Supp (P : PMF (Seq n H)) (l : List (Seq n H)) : Prop := ∀ g ∈ l, P g ≠ 0

variable (P : PMF (Seq n H))

lemma p_nonneg (h : Seq n H) : 0 ≤ (P h).toReal := ENNReal.toReal_nonneg

lemma sum_p : ∑ h, (P h).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a)]
  have h1 : ∑ a, P a = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact PMF.tsum_coe P
  rw [h1]; simp

lemma ev_zero (f : List (Seq n H) → ℝ) (l : List (Seq n H)) : ev P 0 f l = f l := rfl

lemma ev_succ (k : ℕ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P (k + 1) f l = ∑ h, (P h).toReal * ev P k f (l ++ [h]) := rfl

lemma ev_const (k : ℕ) (c : ℝ) (l : List (Seq n H)) : ev P k (fun _ => c) l = c := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [ev_succ]; simp only [ih]; rw [← Finset.sum_mul, sum_p, one_mul]

lemma ev_add (k : ℕ) (f g : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P k (fun x => f x + g x) l = ev P k f l + ev P k g l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => simp only [ev_succ, ih, mul_add, Finset.sum_add_distrib]

lemma ev_smul (k : ℕ) (c : ℝ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P k (fun x => c * f x) l = c * ev P k f l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    simp only [ev_succ, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring

lemma ev_sub (k : ℕ) (f g : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P k (fun x => f x - g x) l = ev P k f l - ev P k g l := by
  have h1 := ev_add P k f (fun x => (-1) * g x) l
  rw [ev_smul] at h1
  have : (fun x => f x + -1 * g x) = (fun x => f x - g x) := by funext x; ring
  rw [this] at h1; rw [h1]; ring

lemma ev_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → List (Seq n H) → ℝ)
    (l : List (Seq n H)) :
    ev P k (fun x => ∑ i ∈ s, f i x) l = ∑ i ∈ s, ev P k (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ev_add, ih]

lemma ev_mono_supp (k : ℕ) (f g : List (Seq n H) → ℝ) (l : List (Seq n H))
    (hfg : ∀ e : List (Seq n H), e.length = k → Supp P e → f (l ++ e) ≤ g (l ++ e)) :
    ev P k f l ≤ ev P k g l := by
  induction k generalizing l with
  | zero =>
    have := hfg [] rfl (by intro g hg; simp at hg)
    simpa [ev_zero] using this
  | succ k ih =>
    rw [ev_succ, ev_succ]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hP : P h = 0
    · simp [hP]
    · refine mul_le_mul_of_nonneg_left ?_ (p_nonneg P h)
      refine ih (l ++ [h]) fun e he hs => ?_
      have := hfg (h :: e) (by simp [he]) (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hP
        · exact hs g hg)
      simpa using this

lemma ev_mono (k : ℕ) (f g : List (Seq n H) → ℝ) (l : List (Seq n H))
    (hfg : ∀ x, f x ≤ g x) : ev P k f l ≤ ev P k g l :=
  ev_mono_supp P k f g l fun _ _ _ => hfg _

lemma ev_comp (j k : ℕ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P (j + k) f l = ev P j (ev P k f) l := by
  induction j generalizing l with
  | zero => simp [ev_zero]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega, ev_succ, ev_succ]
    simp only [ih]

lemma ev_succ' (k : ℕ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ev P (k + 1) f l = ev P k (fun x => ∑ h, (P h).toReal * f (x ++ [h])) l := by
  rw [ev_comp]; rfl

lemma exists_supp (k : ℕ) (G : List (Seq n H) → ℝ) (l : List (Seq n H)) (x : ℝ)
    (hx : x ≤ ev P k G l) :
    ∃ e : List (Seq n H), e.length = k ∧ Supp P e ∧ x ≤ G (l ++ e) := by
  induction k generalizing l with
  | zero => exact ⟨[], rfl, by intro g hg; simp at hg, by simpa [ev_zero] using hx⟩
  | succ k ih =>
    rw [ev_succ] at hx
    have : ∃ h, P h ≠ 0 ∧ x ≤ ev P k G (l ++ [h]) := by
      by_contra hne
      push Not at hne
      have hex : ∃ h, P h ≠ 0 := by
        by_contra h0
        push Not at h0
        have := sum_p P
        simp [h0] at this
      obtain ⟨h0, hh0⟩ := hex
      have hlt : ∑ h, (P h).toReal * ev P k G (l ++ [h]) < ∑ h, (P h).toReal * x := by
        refine Finset.sum_lt_sum (fun h _ => ?_) ⟨h0, Finset.mem_univ _, ?_⟩
        · by_cases hP : P h = 0
          · simp [hP]
          · exact mul_le_mul_of_nonneg_left (hne h hP).le (p_nonneg P h)
        · refine mul_lt_mul_of_pos_left (hne h0 hh0) ?_
          exact ENNReal.toReal_pos hh0 (PMF.apply_ne_top P h0)
      rw [← Finset.sum_mul, sum_p, one_mul] at hlt
      linarith
    obtain ⟨h, hP, hh⟩ := this
    obtain ⟨e, he, hs, hxe⟩ := ih (l ++ [h]) hh
    refine ⟨h :: e, by simp [he], ?_, by simpa using hxe⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hP
    · exact hs g hg

/-- Sums over `Fin k`-indexed i.i.d. families are `ev`. -/
lemma sum_fin_eq_ev (k : ℕ) (f : List (Seq n H) → ℝ) (l : List (Seq n H)) :
    ∑ hs : Fin k → Seq n H, (∏ i, (P (hs i)).toReal) * f (l ++ List.ofFn hs) = ev P k f l := by
  induction k generalizing l with
  | zero => simp [ev_zero]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ => Seq n H).sum_comp, Fintype.sum_prod_type, ev_succ]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← ih (l ++ [h]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun tl _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.append_assoc, List.singleton_append]
    ring

end WCLB
end OpenAddr

open Finset
namespace OpenAddr
namespace WCLB
variable {n H : ℕ} (S : Scheme n H)

lemma occupied_concat (l : List (Seq n H)) (h : Seq n H) :
    S.occupied (l ++ [h]) = insert (S.slot l h) (S.occupied l) := by
  ext x
  simp only [Scheme.occupied, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · right
      refine ⟨i, hi, ?_⟩
      rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi]
    · left
      simp
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨l.length, by omega, by simp⟩
    · refine ⟨i, by omega, ?_⟩
      rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi]

lemma occupied_nil : S.occupied [] = ∅ := by
  simp [Scheme.occupied]

lemma occupied_mono (l e : List (Seq n H)) : S.occupied l ⊆ S.occupied (l ++ e) := by
  induction e generalizing l with
  | nil => simp
  | cons h e ih =>
    have := ih (l ++ [h])
    rw [List.append_assoc, List.singleton_append] at this
    refine Finset.Subset.trans ?_ this
    rw [occupied_concat]
    exact Finset.subset_insert _ _

lemma card_occupied (m : ℕ) (hv : S.Valid m) (l : List (Seq n H)) (hs : Supp S.P l)
    (hl : l.length ≤ m) : (S.occupied l).card = l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [occupied_nil]
  | append_singleton l h ih =>
    have hsl : Supp S.P l := fun g hg => hs g (List.mem_append_left _ hg)
    have hh : S.P h ≠ 0 := hs h (by simp)
    simp only [List.length_append, List.length_singleton] at hl ⊢
    rw [occupied_concat, Finset.card_insert_of_notMem (hv l (by omega) hsl h hh), ih hsl (by omega)]

/-- Value of a function at the last element of a list. -/
noncomputable def onLast (g : List (Seq n H) → Seq n H → ℝ) (l : List (Seq n H)) : ℝ :=
  match l.getLast? with
  | none => 0
  | some h => g l.dropLast h

lemma onLast_concat (g : List (Seq n H) → Seq n H → ℝ) (l : List (Seq n H)) (h : Seq n H) :
    onLast g (l ++ [h]) = g l h := by
  simp [onLast]

lemma expY_eq (t : ℕ) :
    S.expY t = ev S.P t (fun l => ∑ h, (S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) [] := by
  have key := sum_fin_eq_ev S.P (t + 1)
    (onLast fun l h => (((S.A l h : ℕ) : ℝ) + 1)) []
  rw [ev_succ'] at key
  simp only [onLast_concat, List.nil_append] at key
  rw [← key, Scheme.expY]
  refine Finset.sum_congr rfl fun hs _ => ?_
  congr 1
  rw [List.ofFn_succ', List.concat_eq_append, onLast_concat]
  push_cast; rfl

/-! ### The argument for a fixed bound `c` -/

variable (c : ℝ)

/-- Indicator that the key with probe sequence `h` after `pre` is fast. -/
noncomputable def fastg (pre : List (Seq n H)) (h : Seq n H) : ℝ :=
  if (((S.A pre h : ℕ) : ℝ) + 1 ≤ 2 * c) then 1 else 0

/-- The fast probes of `h`. -/
noncomputable def F (h : Seq n H) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin H => ((i : ℕ) : ℝ) + 1 ≤ 2 * c).image h

lemma card_F_le (hc : 0 ≤ c) (h : Seq n H) : ((F c h).card : ℝ) ≤ 2 * c := by
  have h1 : (F c h).card ≤ ⌊2 * c⌋₊ := by
    refine (Finset.card_image_le).trans ?_
    have : (Finset.univ.filter fun i : Fin H => ((i : ℕ) : ℝ) + 1 ≤ 2 * c).card ≤
        (Finset.range ⌊2 * c⌋₊).card := by
      refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) ?_ ?_
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_range, Set.mem_Iio]
        have : ((i : ℕ) + 1 : ℕ) ≤ ⌊2 * c⌋₊ := Nat.le_floor (by push_cast; exact hi)
        omega
      · intro i _ j _ hij
        exact Fin.ext hij
    simpa using this
  calc ((F c h).card : ℝ) ≤ (⌊2 * c⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ 2 * c := Nat.floor_le (by linarith)

lemma markov (t : ℕ) (hc : 0 < c) (hY : S.expY t ≤ c) :
    1 / 2 ≤ ev S.P t (fun l => ∑ h, (S.P h).toReal * fastg S c l h) [] := by
  rw [expY_eq] at hY
  have hpt : ∀ l : List (Seq n H),
      1 + (-(1 / (2 * c))) * (∑ h, (S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) ≤
        ∑ h, (S.P h).toReal * fastg S c l h := by
    intro l
    have : 1 + (-(1 / (2 * c))) * (∑ h, (S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) =
        ∑ h, (S.P h).toReal * (1 - (((S.A l h : ℕ) : ℝ) + 1) / (2 * c)) := by
      have e1 : ∑ h, (S.P h).toReal * (1 - (((S.A l h : ℕ) : ℝ) + 1) / (2 * c)) =
          ∑ h, (S.P h).toReal * 1 +
            ∑ h, (-(1 / (2 * c))) * ((S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        ring
      rw [e1, ← Finset.mul_sum]
      simp only [mul_one, sum_p]
    rw [this]
    refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (p_nonneg _ _)
    unfold fastg
    split_ifs with hf
    · have : 0 ≤ (((S.A l h : ℕ) : ℝ) + 1) / (2 * c) := by positivity
      linarith
    · push Not at hf
      have : 1 < (((S.A l h : ℕ) : ℝ) + 1) / (2 * c) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      linarith
  have := ev_mono S.P t _ _ [] hpt
  rw [ev_add, ev_const, ev_smul] at this
  have h2 : (1 / (2 * c)) * ev S.P t (fun l => ∑ h, (S.P h).toReal * (((S.A l h : ℕ) : ℝ) + 1)) [] ≤
      1 / 2 := by
    calc _ ≤ (1 / (2 * c)) * c := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = 1 / 2 := by field_simp
  linarith

/-- The per-scale inequality: after a support prefix `hp`, the fast insertions land in
`v ∪ t`; those in `t` are at most `|t|`, those in `v` cost probability `q`. -/
lemma core (m : ℕ) (hv : S.Valid m) (hp : List (Seq n H)) (hs : Supp S.P hp)
    (t v : Finset (Fin n)) (hcov : ∀ x, x ∉ S.occupied hp → x ∉ t → x ∈ v) (M : ℕ)
    (hM : hp.length + M ≤ m) :
    ∑ k ∈ Finset.range M, ev S.P k (fun l => ∑ h, (S.P h).toReal * fastg S c l h) hp ≤
      M * (∑ h, (S.P h).toReal * (if (F c h ∩ v).Nonempty then 1 else 0)) + t.card := by
  classical
  set q := ∑ h, (S.P h).toReal * (if (F c h ∩ v).Nonempty then (1 : ℝ) else 0) with hq
  set Φ : List (Seq n H) → ℝ := fun l => ((t ∩ S.occupied l).card : ℝ) with hΦ
  have step : ∀ k ∈ Finset.range M,
      ev S.P k (fun l => ∑ h, (S.P h).toReal * fastg S c l h) hp ≤
        q + (ev S.P (k + 1) Φ hp - ev S.P k Φ hp) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ev_succ']
    have hrhs : q + (ev S.P k (fun x => ∑ h, (S.P h).toReal * Φ (x ++ [h])) hp - ev S.P k Φ hp) =
        ev S.P k (fun x => q + (∑ h, (S.P h).toReal * Φ (x ++ [h]) - Φ x)) hp := by
      rw [ev_add, ev_const, ev_sub]
    rw [hrhs]
    refine ev_mono_supp S.P k _ _ hp fun e he hse => ?_
    set x := hp ++ e
    have hsx : Supp S.P x := by
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact hs g hg
      · exact hse g hg
    have hxl : x.length < m := by simp [x, he]; omega
    have : q + (∑ h, (S.P h).toReal * Φ (x ++ [h]) - Φ x) =
        ∑ h, (S.P h).toReal * ((if (F c h ∩ v).Nonempty then (1 : ℝ) else 0) +
          (Φ (x ++ [h]) - Φ x)) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq]
      rw [← Finset.sum_mul, sum_p, one_mul]
    rw [this]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hP : S.P h = 0
    · simp [hP]
    refine mul_le_mul_of_nonneg_left ?_ (p_nonneg _ _)
    have hnot : S.slot x h ∉ S.occupied x := hv x hxl hsx h hP
    have hnot' : S.slot x h ∉ S.occupied hp := fun hm => hnot (occupied_mono S hp e hm)
    have hΦx : Φ (x ++ [h]) - Φ x = if S.slot x h ∈ t then 1 else 0 := by
      simp only [hΦ, occupied_concat]
      split_ifs with ht
      · rw [Finset.inter_insert_of_mem ht, Finset.card_insert_of_notMem
          (fun hm => hnot (Finset.mem_inter.mp hm).2)]
        push_cast; ring
      · rw [Finset.inter_insert_of_notMem ht]; ring
    rw [hΦx]
    unfold fastg
    split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> norm_num
    exfalso
    have hxv : S.slot x h ∈ v := hcov _ hnot' h3
    apply h2
    refine ⟨S.slot x h, Finset.mem_inter.mpr ⟨?_, hxv⟩⟩
    unfold F Scheme.slot
    exact Finset.mem_image.mpr ⟨S.A x h, by simp [h1], rfl⟩
  calc _ ≤ ∑ k ∈ Finset.range M, (q + (ev S.P (k + 1) Φ hp - ev S.P k Φ hp)) :=
        Finset.sum_le_sum step
    _ = M * q + (ev S.P M Φ hp - ev S.P 0 Φ hp) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun k => ev S.P k Φ hp)]
        simp
    _ ≤ M * q + t.card := by
        have h1 : ev S.P M Φ hp ≤ t.card := by
          have := ev_mono S.P M Φ (fun _ => (t.card : ℝ)) hp fun l => by
            simp only [hΦ]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          rwa [ev_const] at this
        have h2 : 0 ≤ ev S.P 0 Φ hp := by rw [ev_zero]; positivity
        linarith

end WCLB
end OpenAddr

open Finset
namespace OpenAddr
namespace WCLB

lemma geom_bound (A : ℝ) (hA : 0 ≤ A) (j α : ℕ) (hj : j < α) :
    ∑ k ∈ Finset.Ico (j + 1) α, A * (1 / 8 : ℝ) ^ k ≤ A * (1 / 8 : ℝ) ^ j / 7 := by
  rw [← Finset.mul_sum, geom_sum_Ico' (by norm_num) (by omega)]
  have h1 : (0 : ℝ) ≤ (1 / 8) ^ α := by positivity
  have h2 : ((1 : ℝ) / 8) ^ (j + 1) = (1 / 8) ^ j * (1 / 8) := pow_succ _ _
  rw [h2, mul_div_assoc]
  have h3 : ((1 / 8 : ℝ) ^ j * (1 / 8) - (1 / 8) ^ α) / (1 - 1 / 8) ≤ (1 / 8 : ℝ) ^ j / 7 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  calc A * (((1 / 8 : ℝ) ^ j * (1 / 8) - (1 / 8) ^ α) / (1 - 1 / 8)) ≤ A * ((1 / 8 : ℝ) ^ j / 7) :=
        mul_le_mul_of_nonneg_left h3 hA
    _ = _ := by ring

lemma L_eq (a N k : ℕ) (hk : 3 * k ≤ a) :
    ((2 ^ (a - 3 * k) * N : ℕ) : ℝ) = ((2 ^ a * N : ℕ) : ℝ) * (1 / 8 : ℝ) ^ k := by
  have h : 2 ^ (a - 3 * k) * 8 ^ k = 2 ^ a := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have h' : ((2 : ℝ) ^ (a - 3 * k)) * 8 ^ k = 2 ^ a := by exact_mod_cast h
  push_cast
  rw [← h', one_div, inv_pow]
  field_simp

lemma sum_q_le {n H : ℕ} (S : Scheme n H) (c : ℝ) (hc0 : 0 ≤ c) (α : ℕ)
    (v : ℕ → Finset (Fin n)) (hdisj : ∀ j k, j < k → k < α → Disjoint (v j) (v k)) :
    ∑ j ∈ Finset.range α,
      ∑ h, (S.P h).toReal * (if (F c h ∩ v j).Nonempty then (1 : ℝ) else 0) ≤ 2 * c := by
  classical
  rw [Finset.sum_comm]
  calc ∑ h, ∑ j ∈ Finset.range α,
        (S.P h).toReal * (if (F c h ∩ v j).Nonempty then (1 : ℝ) else 0)
      ≤ ∑ h, (S.P h).toReal * (2 * c) := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (p_nonneg _ _)
        have hpd : ((Finset.range α : Finset ℕ) : Set ℕ).PairwiseDisjoint
            (fun j => F c h ∩ v j) := by
          intro j hj k hk hjk
          simp only [Finset.coe_range, Set.mem_Iio] at hj hk
          rcases lt_or_gt_of_ne hjk with hl | hl
          · exact (hdisj j k hl hk).mono Finset.inter_subset_right Finset.inter_subset_right
          · exact ((hdisj k j hl hj).mono Finset.inter_subset_right
              Finset.inter_subset_right).symm
        have e1 : ∑ j ∈ Finset.range α, (if (F c h ∩ v j).Nonempty then (1 : ℝ) else 0) ≤
            ∑ j ∈ Finset.range α, ((F c h ∩ v j).card : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hne
          · exact_mod_cast hne.card_pos
          · positivity
        have e2 : ∑ j ∈ Finset.range α, ((F c h ∩ v j).card : ℝ) ≤ (F c h).card := by
          have hsub : (Finset.range α).biUnion (fun j => F c h ∩ v j) ⊆ F c h :=
            Finset.biUnion_subset.mpr fun j _ => Finset.inter_subset_left
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_biUnion hpd] at h1
          exact_mod_cast h1
        linarith [card_F_le c hc0 h]
    _ = 2 * c := by rw [← Finset.sum_mul, sum_p, one_mul]

end WCLB

theorem worst_case_lb_main (n H a : ℕ) (S : Scheme n H) (hn : 0 < n) (ha : 1 ≤ a) (hdiv : 2 ^ a ∣ n)
    (hvalid : S.Valid (numIns n a)) (c : ℝ)
    (hc : ∀ t < numIns n a, S.expY t ≤ c) :
    (((a / 3 : ℕ) : ℝ) - 1) / 32 ≤ c := by
  classical
  open WCLB in
  obtain ⟨N, hnN⟩ := hdiv
  have h2a : 0 < 2 ^ a := by positivity
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp [hnN] at hn
    · exact h
  set m := numIns n a with hm_def
  have hdivN : n / 2 ^ a = N := by rw [hnN, Nat.mul_div_cancel_left _ h2a]
  have hNn : 2 * N ≤ n := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    rw [hnN]; nlinarith
  have hm : m = n - N := by simp [m, numIns, hdivN]
  have hm0 : 0 < m := by omega
  -- c ≥ 1
  have hc1 : 1 ≤ c := by
    have := hc 0 hm0
    rw [WCLB.expY_eq] at this
    rw [WCLB.ev_zero] at this
    have h1 : (1 : ℝ) ≤ ∑ h, (S.P h).toReal * (((S.A [] h : ℕ) : ℝ) + 1) := by
      calc (1 : ℝ) = ∑ h, (S.P h).toReal * 1 := by simp [WCLB.sum_p]
        _ ≤ _ := Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (by have := (S.A [] h : ℕ).cast_nonneg (α := ℝ); linarith)
            (WCLB.p_nonneg _ _)
    linarith
  have hc0 : 0 < c := by linarith
  set α := a / 3 with hα
  set L : ℕ → ℕ := fun j => 2 ^ (a - 3 * j) * N with hL
  set T : ℕ → ℕ := fun j => n - L j with hT
  have hLj : ∀ j, j < α → 8 * N ≤ L j ∧ L j ≤ n := by
    intro j hj
    have h3 : 3 * j + 3 ≤ a := by omega
    constructor
    · have : 8 ≤ 2 ^ (a - 3 * j) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (a - 3 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [hL]; nlinarith
    · have : 2 ^ (a - 3 * j) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [hL]; rw [hnN]; nlinarith
  set fastE : List (Seq n H) → ℝ := fun l => ∑ h, (S.P h).toReal * WCLB.fastg S c l h with hfastE
  -- choose prefixes
  have hex : ∀ j : ℕ, ∃ hp : List (Seq n H), j < α →
      hp.length = T j ∧ WCLB.Supp S.P hp ∧
        ((L j - N : ℕ) : ℝ) / 2 ≤
          ∑ k ∈ Finset.range (L j - N), WCLB.ev S.P k fastE hp := by
    intro j
    by_cases hj : j < α
    swap
    · exact ⟨[], fun h => absurd h hj⟩
    obtain ⟨h8, hLn⟩ := hLj j hj
    have hsum : ((L j - N : ℕ) : ℝ) / 2 ≤
        WCLB.ev S.P (T j) (fun x => ∑ k ∈ Finset.range (L j - N), WCLB.ev S.P k fastE x) [] := by
      rw [WCLB.ev_sum]
      simp only [← WCLB.ev_comp]
      calc ((L j - N : ℕ) : ℝ) / 2 = ∑ k ∈ Finset.range (L j - N), (1 / 2 : ℝ) := by
            simp; ring
        _ ≤ _ := Finset.sum_le_sum fun k hk => by
            rw [Finset.mem_range] at hk
            exact WCLB.markov S c (T j + k) hc0 (hc _ (by simp only [hT]; omega))
    obtain ⟨e, he, hse, hle⟩ := WCLB.exists_supp S.P _ _ [] _ hsum
    exact ⟨e, fun _ => ⟨he, hse, by simpa using hle⟩⟩
  choose hp hhp using hex
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Finset (Fin n), ∀ j, s j = Finset.univ \ S.occupied (hp j) :=
    ⟨_, fun _ => rfl⟩
  have hcard_s : ∀ j, j < α → (s j).card = L j := by
    intro j hj
    obtain ⟨h1, h2, _⟩ := hhp j hj
    obtain ⟨h8, hLn⟩ := hLj j hj
    rw [hs]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      WCLB.card_occupied S m hvalid (hp j) h2 (by rw [h1]; simp only [hT]; omega), h1]
    simp only [hT]; omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ → Finset (Fin n), ∀ j, t j = (Finset.Ico (j + 1) α).biUnion s :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → Finset (Fin n), ∀ j, v j = s j \ t j := ⟨_, fun _ => rfl⟩
  have hdisj : ∀ j k, j < k → k < α → Disjoint (v j) (v k) := by
    intro j k hjk hk
    rw [Finset.disjoint_left]
    intro x hxj hxk
    rw [hv, Finset.mem_sdiff] at hxj hxk
    apply hxj.2
    rw [ht]
    simp only [Finset.mem_biUnion, Finset.mem_Ico]
    exact ⟨k, ⟨by omega, hk⟩, hxk.1⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, ∀ j, q j =
      ∑ h, (S.P h).toReal * (if (WCLB.F c h ∩ v j).Nonempty then (1 : ℝ) else 0) :=
    ⟨_, fun _ => rfl⟩
  -- each scale contributes at least 1/16
  have hqj : ∀ j, j < α → (1 / 16 : ℝ) ≤ q j := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hhp j hj
    obtain ⟨h8, hLn⟩ := hLj j hj
    have hcore := WCLB.core S c m hvalid (hp j) h2 (t j) (v j)
      (by
        intro x hx1 hx2
        rw [hv, hs]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨hx1, hx2⟩)
      (L j - N) (by rw [h1]; simp only [hT]; omega)
    have hct : ((t j).card : ℝ) ≤ (L j : ℝ) / 7 := by
      have hc1 : (t j).card ≤ ∑ k ∈ Finset.Ico (j + 1) α, (s k).card := by
        rw [ht]; exact Finset.card_biUnion_le
      have hc2 : ∑ k ∈ Finset.Ico (j + 1) α, (s k).card = ∑ k ∈ Finset.Ico (j + 1) α, L k :=
        Finset.sum_congr rfl fun k hk => hcard_s k (Finset.mem_Ico.mp hk).2
      have hc3 : ((∑ k ∈ Finset.Ico (j + 1) α, L k : ℕ) : ℝ) ≤ (L j : ℝ) / 7 := by
        push_cast
        have := WCLB.geom_bound ((2 ^ a * N : ℕ) : ℝ) (by positivity) j α hj
        rw [show ((L j : ℕ) : ℝ) = ((2 ^ a * N : ℕ) : ℝ) * (1 / 8 : ℝ) ^ j from
          WCLB.L_eq a N j (by omega)]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) this
        exact WCLB.L_eq a N k (by have := (Finset.mem_Ico.mp hk).2; omega)
      calc ((t j).card : ℝ) ≤ ((∑ k ∈ Finset.Ico (j + 1) α, L k : ℕ) : ℝ) := by
            rw [← hc2]; exact_mod_cast hc1
        _ ≤ _ := hc3
    have hM : ((L j - N : ℕ) : ℝ) = (L j : ℝ) - N := by
      rw [Nat.cast_sub (by omega)]
    rw [hM] at h3 hcore
    have h8' : (8 : ℝ) * N ≤ L j := by exact_mod_cast h8
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hle := le_trans h3 hcore
    rw [← hq] at hle
    by_contra hlt
    push Not at hlt
    have : 0 < ((L j : ℝ) - N) * (1 / 16 - q j) := mul_pos (by linarith) (by linarith)
    nlinarith
  -- the scales are disjoint, so their probabilities sum to at most 2c
  have hsumq : ∑ j ∈ Finset.range α, q j ≤ 2 * c := by
    simp only [hq]
    exact WCLB.sum_q_le S c hc0.le α v hdisj
  have hlow : (α : ℝ) / 16 ≤ ∑ j ∈ Finset.range α, q j := by
    calc (α : ℝ) / 16 = ∑ j ∈ Finset.range α, (1 / 16 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun j hj => hqj j (Finset.mem_range.mp hj)
  have : (α : ℝ) ≤ 32 * c := by linarith
  linarith

end OpenAddr

open OpenAddr in
theorem solution (n H a : ℕ) (S : Scheme n H) (hn : 0 < n) (ha : 1 ≤ a) (hdiv : 2 ^ a ∣ n)
    (hvalid : S.Valid (numIns n a)) (c : ℝ)
    (hc : ∀ t < numIns n a, S.expY t ≤ c) :
    (((a / 3 : ℕ) : ℝ) - 1) / 32 ≤ c :=
  OpenAddr.worst_case_lb_main n H a S hn ha hdiv hvalid c hc


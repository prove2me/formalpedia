-- Prove2me | solution 1 for OpenAddr.elastic
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T02:59:23.751121+00:00
-- url     : https://prove2.me/submissions/ffbab3c4-93c3-40f7-8175-0c471f950a41

import Mathlib
import Definitions.hex_a1.hex_cb.Def_OpenAddr
set_option autoImplicit false

-- ===== Indep =====
section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fun

/-- Number of maps `w : Fin K → α` whose first `k` values lie in `s`. -/
lemma sum_prefix_in {α : Type*} [Fintype α] [DecidableEq α] (K k : ℕ) (hk : k ≤ K)
    (s : Finset α) :
    ∑ w : Fin K → α, (if ∀ j : Fin K, (j : ℕ) < k → w j ∈ s then (1 : ℝ) else 0) =
      (s.card : ℝ) ^ k * (Fintype.card α : ℝ) ^ (K - k) := by
  have h1 : ∀ w : Fin K → α, (if ∀ j : Fin K, (j : ℕ) < k → w j ∈ s then (1 : ℝ) else 0) =
      ∏ j : Fin K, (if (j : ℕ) < k then (if w j ∈ s then (1 : ℝ) else 0) else 1) := by
    intro w
    by_cases hw : ∀ j : Fin K, (j : ℕ) < k → w j ∈ s
    · rw [if_pos hw]
      refine (Finset.prod_eq_one fun j _ => ?_).symm
      split_ifs with h1 h2
      · rfl
      · exact absurd (hw j h1) h2
      · rfl
    · rw [if_neg hw]
      push Not at hw
      obtain ⟨j, hj, hjs⟩ := hw
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hjs])).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun (j : Fin K) (x : α) =>
    (if (j : ℕ) < k then (if x ∈ s then (1 : ℝ) else 0) else 1))]
  have h2 : ∀ j : Fin K, (∑ x : α, (if (j : ℕ) < k then (if x ∈ s then (1 : ℝ) else 0) else 1)) =
      if (j : ℕ) < k then (s.card : ℝ) else (Fintype.card α : ℝ) := by
    intro j
    split_ifs
    · rw [Finset.sum_boole]; simp
    · simp
  simp only [h2]
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < k then (s.card : ℝ) else (Fintype.card α : ℝ)) K]
  rw [← Finset.prod_range_mul_prod_Ico _ hk]
  rw [Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj)),
    Finset.prod_congr rfl (fun j hj => if_neg (not_lt.mpr (Finset.mem_Ico.mp hj).1))]
  simp

end Fun
end OpenAddr

end

-- ===== E1 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela

/-! ### Uniform expectation over a finite type -/

noncomputable def Ex {X : Type*} [Fintype X] (g : X → ℝ) : ℝ := (∑ x, g x) / Fintype.card X

section Ex
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma Ex_add (f g : X → ℝ) : Ex (fun x => f x + g x) = Ex f + Ex g := by
  simp [Ex, Finset.sum_add_distrib, add_div]

lemma Ex_smul (c : ℝ) (f : X → ℝ) : Ex (fun x => c * f x) = c * Ex f := by
  simp [Ex, ← Finset.mul_sum, mul_div_assoc]

lemma Ex_mono (f g : X → ℝ) (h : ∀ x, f x ≤ g x) : Ex f ≤ Ex g := by
  unfold Ex
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

lemma Ex_nonneg (f : X → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ Ex f := by
  unfold Ex; exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

lemma Ex_const [Nonempty X] (c : ℝ) : Ex (fun _ : X => c) = c := by
  unfold Ex
  have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

lemma Ex_prod (f : X → ℝ) (g : Y → ℝ) : Ex (fun p : X × Y => f p.1 * g p.2) = Ex f * Ex g := by
  unfold Ex
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  push_cast
  rw [div_mul_div_comm]

lemma Ex_equiv (e : X ≃ Y) (g : Y → ℝ) : Ex (fun x => g (e x)) = Ex g := by
  unfold Ex
  rw [Fintype.sum_equiv e (fun x => g (e x)) g (fun _ => rfl), Fintype.card_congr e]

lemma Ex_pi1 {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    [∀ i, Nonempty (β i)] (i : ι) (F : β i → ℝ) : Ex (fun ω : (∀ j, β j) => F (ω i)) = Ex F := by
  have h := Ex_equiv (Equiv.piSplitAt i β).symm (fun ω => F (ω i))
  rw [← h]
  have h2 : (fun x : β i × (∀ j : {j // j ≠ i}, β j) => F ((Equiv.piSplitAt i β).symm x i)) =
      fun p => F p.1 * (fun _ : (∀ j : {j // j ≠ i}, β j) => (1 : ℝ)) p.2 := by
    funext p; simp [Equiv.piSplitAt_symm_apply]
  rw [h2]; exact (Ex_prod F (fun _ => (1:ℝ))).trans (by rw [Ex_const, mul_one])

lemma Ex_pi2 {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    [∀ i, Nonempty (β i)] (i j : ι) (hij : j ≠ i) (F : β i → ℝ) (G : β j → ℝ) :
    Ex (fun ω : (∀ k, β k) => F (ω i) * G (ω j)) = Ex F * Ex G := by
  have h := Ex_equiv (Equiv.piSplitAt i β).symm (fun ω => F (ω i) * G (ω j))
  rw [← h]
  have h2 : (fun x : β i × (∀ k : {k // k ≠ i}, β k) =>
      F ((Equiv.piSplitAt i β).symm x i) * G ((Equiv.piSplitAt i β).symm x j)) =
      fun p => F p.1 * (fun r : (∀ k : {k // k ≠ i}, β k) => G (r ⟨j, hij⟩)) p.2 := by
    funext p; simp [Equiv.piSplitAt_symm_apply, hij]
  rw [h2]; refine (Ex_prod F (fun r : (∀ k : {k // k ≠ i}, β k) => G (r ⟨j, hij⟩))).trans ?_
  congr 1
  exact Ex_pi1 (β := fun k : {k // k ≠ i} => β k) ⟨j, hij⟩ G

end Ex

/-! ### First index satisfying a predicate -/

noncomputable def fr (p : ℕ → Prop) (B : ℕ) : ℕ :=
  if h : ∃ r, r < B ∧ p r then Nat.find h else B

lemma fr_le (p : ℕ → Prop) (B : ℕ) : fr p B ≤ B := by
  unfold fr; split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_refl _

lemma fr_spec (p : ℕ → Prop) (B : ℕ) (h : fr p B < B) : p (fr p B) := by
  unfold fr at *; split_ifs with hh
  · exact (Nat.find_spec hh).2
  · rw [dif_neg hh] at h; exact absurd h (lt_irrefl _)

lemma le_fr_iff (p : ℕ → Prop) (B k : ℕ) (hk : k ≤ B) : k ≤ fr p B ↔ ∀ r, r < k → ¬ p r := by
  unfold fr; split_ifs with h
  · constructor
    · intro hle r hr hp
      have := Nat.find_min' h ⟨by omega, hp⟩
      omega
    · intro hall
      by_contra hc
      push Not at hc
      exact hall _ hc (Nat.find_spec h).2
  · push Not at h
    constructor
    · intro _ r hr; exact h r (by omega)
    · intro _; exact hk

/-! ### Distribution of the first miss of a uniform sequence -/

section dist
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- first rank whose value is outside `T` -/
noncomputable def fm {R : ℕ} (T : Finset α) (w : Fin R → α) : ℕ :=
  fr (fun r => ∃ hr : r < R, w ⟨r, hr⟩ ∉ T) R

lemma fm_le {R : ℕ} (T : Finset α) (w : Fin R → α) : fm T w ≤ R := fr_le _ _

lemma le_fm_iff {R : ℕ} (T : Finset α) (w : Fin R → α) (k : ℕ) (hk : k ≤ R) :
    k ≤ fm T w ↔ ∀ j : Fin R, (j : ℕ) < k → w j ∈ T := by
  unfold fm; rw [le_fr_iff _ _ _ hk]
  constructor
  · intro h j hj; by_contra hc; exact h j hj ⟨j.2, hc⟩
  · rintro h r hr ⟨hrR, hn⟩; exact hn (h ⟨r, hrR⟩ hr)

lemma Ex_ge_fm {R : ℕ} (T : Finset α) (k : ℕ) (hk : k ≤ R) :
    Ex (fun w : Fin R → α => if k ≤ fm T w then (1 : ℝ) else 0) =
      ((T.card : ℝ) / Fintype.card α) ^ k := by
  have h1 : ∀ w : Fin R → α, (if k ≤ fm T w then (1 : ℝ) else 0) =
      if ∀ j : Fin R, (j : ℕ) < k → w j ∈ T then 1 else 0 := by
    intro w; rw [if_congr (le_fm_iff T w k hk) rfl rfl]
  unfold Ex
  simp only [h1]
  rw [Fun.sum_prefix_in R k hk T]
  rw [Fintype.card_fun, Fintype.card_fin]
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_pow, show R = k + (R - k) by omega, pow_add]
  simp only [show k + (R - k) - k = R - k by omega]
  push_cast
  field_simp

lemma fm_decomp (g : ℕ → ℝ) (R X : ℕ) (hX : X ≤ R) :
    g X = ∑ r ∈ range R, g r * ((if r ≤ X then (1 : ℝ) else 0) - (if r + 1 ≤ X then 1 else 0)) +
      g R * (if R ≤ X then 1 else 0) := by
  rcases Nat.lt_or_ge X R with h | h
  · rw [Finset.sum_eq_single X]
    · simp [show ¬ R ≤ X by omega]
    · intro r _ hr
      by_cases h1 : r ≤ X
      · rw [if_pos h1, if_pos (by omega)]; ring
      · rw [if_neg h1, if_neg (by omega)]; ring
    · intro hn; exact absurd (Finset.mem_range.mpr h) hn
  · have : X = R := le_antisymm hX h
    subst this
    rw [Finset.sum_eq_zero]
    · simp
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [if_pos (by omega), if_pos (by omega)]; ring

lemma Ex_fm {R : ℕ} (T : Finset α) (g : ℕ → ℝ) :
    Ex (fun w : Fin R → α => g (fm T w)) =
      ∑ r ∈ range R, g r * (((T.card : ℝ) / Fintype.card α) ^ r - ((T.card : ℝ) / Fintype.card α) ^ (r + 1)) +
        g R * ((T.card : ℝ) / Fintype.card α) ^ R := by
  have h1 : (fun w : Fin R → α => g (fm T w)) = fun w => ∑ r ∈ range R, g r *
      ((if r ≤ fm T w then (1 : ℝ) else 0) - (if r + 1 ≤ fm T w then 1 else 0)) +
      g R * (if R ≤ fm T w then 1 else 0) := by
    funext w; exact fm_decomp g R _ (fm_le T w)
  rw [h1, Ex_add, Ex_smul]
  unfold Ex
  rw [Finset.sum_comm, Finset.sum_div]
  have e2 := Ex_ge_fm (R := R) T R le_rfl
  unfold Ex at e2
  rw [e2]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 1
  simp only [Finset.sum_sub_distrib, sub_div]
  have e3 := Ex_ge_fm (R := R) T r hr.le
  have e4 := Ex_ge_fm (R := R) T (r + 1) hr
  unfold Ex at e3 e4
  rw [e3, e4]

end dist

/-! ### Moment bound for geometric-type sums -/

noncomputable def Gs (R : ℕ) (x : ℝ) : ℝ := ∑ r ∈ range R, ((r : ℝ) + 1) ^ 2 * x ^ r * (1 - x)

lemma sq_sum_id (x : ℝ) (R : ℕ) :
    (∑ r ∈ range R, ((r : ℝ) + 1) ^ 2 * x ^ r) * (1 - x) ^ 3 =
      (1 + x) - x ^ R * (((R : ℝ) + 1) ^ 2 - (2 * (R : ℝ) ^ 2 + 2 * R - 1) * x + (R : ℝ) ^ 2 * x ^ 2) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

lemma Gs_bound (R : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Gs R x * (1 - x) ^ 2 ≤ 2 := by
  have e : Gs R x * (1 - x) ^ 2 = (∑ r ∈ range R, ((r : ℝ) + 1) ^ 2 * x ^ r) * (1 - x) ^ 3 := by
    unfold Gs; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [e, sq_sum_id]
  have hP : 0 ≤ ((R : ℝ) + 1) ^ 2 - (2 * (R : ℝ) ^ 2 + 2 * R - 1) * x + (R : ℝ) ^ 2 * x ^ 2 := by
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1), mul_nonneg hR (sub_nonneg.mpr h1),
      mul_nonneg (mul_nonneg hR hR) (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1))]
  have : 0 ≤ x ^ R * (((R : ℝ) + 1) ^ 2 - (2 * (R : ℝ) ^ 2 + 2 * R - 1) * x + (R : ℝ) ^ 2 * x ^ 2) :=
    mul_nonneg (pow_nonneg h0 R) hP
  linarith

lemma Gs_nonneg (R : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Gs R x := by
  unfold Gs; exact Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 r))
    (by linarith)

/-! ### Bernoulli-type inequalities -/

lemma one_sub_pow_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : ℕ) : 1 - ρ ^ f ≤ f * (1 - ρ) := by
  have := one_add_mul_le_pow (a := -(1 - ρ)) (by linarith) f
  have e : 1 + -(1 - ρ) = ρ := by ring
  rw [e] at this; linarith

lemma pow_mul_one_add_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (f : ℕ) : ρ ^ f * (1 + f * (1 - ρ)) ≤ 1 := by
  have h2 := one_add_mul_le_pow (a := 1 - ρ) (by linarith) f
  have h3 : ρ ^ f * (1 + (1 - ρ)) ^ f ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  calc ρ ^ f * (1 + f * (1 - ρ)) ≤ ρ ^ f * (1 + (1 - ρ)) ^ f :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 f)
    _ ≤ 1 := h3

lemma one_sub_inv_pow_le (N : ℕ) (hN : 1 ≤ N) : (1 - 1 / (N : ℝ)) ^ N ≤ 1 / 2 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := pow_mul_one_add_le (1 - 1 / (N : ℝ)) (by
    rw [sub_nonneg]; exact div_le_one_of_le₀ hN' (by linarith)) (by
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith) N
  have e : (1 : ℝ) + N * (1 - (1 - 1 / N)) = 2 := by field_simp; ring
  rw [e] at h; linarith

/-! ### Cube roots -/

noncomputable def cb (x : ℝ) : ℝ := x ^ (((3 : ℕ) : ℝ)⁻¹)

lemma cb_pow3 (x : ℝ) (hx : 0 ≤ x) : cb x ^ 3 = x := Real.rpow_inv_natCast_pow hx (by norm_num)

lemma cb_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ cb x := Real.rpow_nonneg hx _

lemma cb_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : cb x ≤ cb y :=
  Real.rpow_le_rpow hx hxy (by positivity)

lemma one_le_cb (x : ℝ) (hx : 1 ≤ x) : 1 ≤ cb x := Real.one_le_rpow hx (by positivity)

lemma cb_pos (x : ℝ) (hx : 0 < x) : 0 < cb x := Real.rpow_pos_of_pos hx _

lemma cube_step (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (h : a ^ 3 - b ^ 3 = 1) :
    1 / a ^ 2 ≤ 3 * (a - b) := by
  have ha : 0 < a := by
    rcases eq_or_lt_of_le (hb.trans hab) with h0 | h0
    · rw [← h0] at hab; have : b = 0 := le_antisymm hab hb
      subst this; rw [← h0] at h; norm_num at h
    · exact h0
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hab)) (by linarith : (0:ℝ) ≤ 2 * a + b)]

lemma sum_inv_cb_sq (N : ℕ) : ∑ v ∈ Ioc 0 N, 1 / cb (v : ℝ) ^ 2 ≤ 3 * cb N := by
  induction N with
  | zero => simp [cb_nonneg]
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hs := cube_step (cb ((N + 1 : ℕ) : ℝ)) (cb (N : ℝ)) (cb_nonneg _ (by positivity))
      (cb_mono _ _ (by positivity) (by push_cast; linarith)) (by
        rw [cb_pow3 _ (by positivity), cb_pow3 _ (by positivity)]; push_cast; ring)
    linarith

end Ela
end OpenAddr

end

-- ===== Ev =====
section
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

end

-- ===== WCLB =====
section
set_option autoImplicit false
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

end

-- ===== Greedy =====
section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Fun

variable {n H : ℕ}

/-- First index of `h` whose slot is not in `occ` (`0` if there is none). -/
noncomputable def ff (occ : Finset (Fin n)) (h : Seq n (H + 1)) : Fin (H + 1) :=
  if hne : (univ.filter fun i => h i ∉ occ).Nonempty then
    (univ.filter fun i => h i ∉ occ).min' hne else 0

/-- Occupancy of the greedy scheme, by a left fold over the history. -/
noncomputable def occG (l : List (Seq n (H + 1))) : Finset (Fin n) :=
  l.foldl (fun occ h => insert (h (ff occ h)) occ) ∅

/-- The greedy scheme with probe distribution `P`. -/
noncomputable def mkScheme (P : PMF (Seq n (H + 1))) : Scheme n (H + 1) :=
  ⟨P, fun past h => ff (occG past) h⟩

lemma occG_concat (l : List (Seq n (H + 1))) (h : Seq n (H + 1)) :
    occG (l ++ [h]) = insert (h (ff (occG l) h)) (occG l) := by
  simp [occG, List.foldl_append]

lemma occupied_eq (P : PMF (Seq n (H + 1))) (l : List (Seq n (H + 1))) :
    (mkScheme P).occupied l = occG l := by
  induction l using List.reverseRecOn with
  | nil => rw [WCLB.occupied_nil]; rfl
  | append_singleton l h ih =>
    rw [WCLB.occupied_concat, ih, occG_concat]; rfl

lemma ff_spec (occ : Finset (Fin n)) (h : Seq n (H + 1)) (hx : ∃ i, h i ∉ occ) :
    h (ff occ h) ∉ occ ∧ ∀ j, j < ff occ h → h j ∈ occ := by
  have hne : (univ.filter fun i => h i ∉ occ).Nonempty := by
    obtain ⟨i, hi⟩ := hx; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  unfold ff
  rw [dif_pos hne]
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra hjn
  have := Finset.min'_le (univ.filter fun i => h i ∉ occ) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩)
  exact absurd hj (not_lt.mpr this)

lemma ff_greedy (occ : Finset (Fin n)) (h : Seq n (H + 1)) (j : Fin (H + 1))
    (hj : j < ff occ h) : h j ∈ occ := by
  by_cases hx : ∃ i, h i ∉ occ
  · exact (ff_spec occ h hx).2 j hj
  · push Not at hx; exact hx j

lemma greedy (P : PMF (Seq n (H + 1))) : (mkScheme P).Greedy := by
  intro past h i hi
  rw [occupied_eq]
  exact ff_greedy _ h i hi

lemma card_occG (l : List (Seq n (H + 1))) : (occG l).card ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [occG]
  | append_singleton l h ih =>
    rw [occG_concat]
    simp only [List.length_append, List.length_singleton]
    exact (Finset.card_insert_le _ _).trans (by omega)

lemma valid (P : PMF (Seq n (H + 1))) (m : ℕ) (hm : m ≤ n)
    (hP : ∀ h, P h ≠ 0 → ∀ x, ∃ i, h i = x) : (mkScheme P).Valid m := by
  intro past hlen _ h hh
  rw [occupied_eq]
  have hx : ∃ i, h i ∉ occG past := by
    have hcard : (occG past).card < n := (card_occG past).trans_lt (by omega)
    have : ∃ x, x ∉ occG past := by
      by_contra hc
      push Not at hc
      have : (occG past) = Finset.univ := Finset.eq_univ_of_forall hc
      rw [this, Finset.card_univ, Fintype.card_fin] at hcard
      exact lt_irrefl _ hcard
    obtain ⟨x, hx⟩ := this
    obtain ⟨i, rfl⟩ := hP h hh x
    exact ⟨i, hx⟩
  exact (ff_spec _ h hx).1

/-- The probe complexity is at most the number of indices all of whose predecessors are
occupied. -/
lemma cost_le (occ : Finset (Fin n)) (h : Seq n (H + 1)) :
    ((ff occ h : ℕ) : ℝ) + 1 ≤
      ∑ i : Fin (H + 1), (if (∀ j : Fin (H + 1), j < i → h j ∈ occ) then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  have hsub : (Finset.univ.filter fun i : Fin (H + 1) => i ≤ ff occ h) ⊆
      Finset.univ.filter fun i : Fin (H + 1) => ∀ j : Fin (H + 1), j < i → h j ∈ occ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro j hj
    exact ff_greedy occ h j (lt_of_lt_of_le hj hi)
  have hcard : (Finset.univ.filter fun i : Fin (H + 1) => i ≤ ff occ h).card = (ff occ h : ℕ) + 1 := by
    have : (Finset.univ.filter fun i : Fin (H + 1) => i ≤ ff occ h) = Finset.Iic (ff occ h) := by
      ext i; simp
    rw [this, Fin.card_Iic]
  have := Finset.card_le_card hsub
  rw [hcard] at this
  exact_mod_cast this

/-- Expectations under the pushforward of a uniform seed. -/
lemma sum_map_uniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (φ : Ω → Seq n H)
    (f : Seq n H → ℝ) :
    ∑ h, ((PMF.map φ (PMF.uniformOfFintype Ω)) h).toReal * f h =
      (∑ ω, f (φ ω)) / Fintype.card Ω := by
  classical
  have hP : ∀ h, ((PMF.map φ (PMF.uniformOfFintype Ω)) h).toReal =
      ∑ ω, if φ ω = h then (1 / (Fintype.card Ω : ℝ)) else 0 := by
    intro h
    rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _),
      ENNReal.toReal_sum (fun ω _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : φ ω = h
    · simp [hω, PMF.uniformOfFintype_apply]
    · simp [hω, Ne.symm hω]
  simp only [hP, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

end Fun
end OpenAddr

end

-- ===== E2 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela

abbrev Sl (K : ℕ) (Nz : Fin K → ℕ) (r0 : ℕ) := (Σ ℓ : Fin K, Fin (Nz ℓ)) ⊕ Fin r0
abbrev Sq (n K R : ℕ) := Seq n (K * R + n)
abbrev Om (K R : ℕ) (Nz : Fin K → ℕ) := ∀ ℓ : Fin K, Fin R → Fin (Nz ℓ)

variable {n K R r0 : ℕ} {Nz : Fin K → ℕ} (e : Sl K Nz r0 ≃ Fin n)
  (enc : Fin K × Fin R ≃ Fin (K * R)) (thr : Fin K → ℕ) (fv : Fin K → ℕ → ℕ)

/-- occupied part of level `ℓ` (as a set of level positions) -/
noncomputable def Tset (ℓ : Fin K) (occ : Finset (Fin n)) : Finset (Fin (Nz ℓ)) :=
  univ.filter fun x => e (Sum.inl ⟨ℓ, x⟩) ∈ occ

noncomputable def kk (ℓ : Fin K) (occ : Finset (Fin n)) : ℕ := (Tset e ℓ occ).card

def closed (ℓ : Fin K) (occ : Finset (Fin n)) : Prop := Nz ℓ ≤ kk e ℓ occ + thr ℓ

noncomputable def cur (occ : Finset (Fin n)) : ℕ :=
  if h : ∃ i, ∃ hi : i + 1 < K, ¬ closed e thr ⟨i, by omega⟩ occ then Nat.find h else K

def prI (ℓ : Fin K) (r : Fin R) : Fin (K * R + n) := Fin.castAdd n (enc (ℓ, r))

def enI (j : Fin n) : Fin (K * R + n) := Fin.natAdd (K * R) j

noncomputable def Xf (occ : Finset (Fin n)) (h : Sq n K R) (ℓ : Fin K) : ℕ :=
  fr (fun r => ∃ hr : r < R, h (prI enc ℓ ⟨r, hr⟩) ∉ occ) R

noncomputable def uu (ℓ : Fin K) (occ : Finset (Fin n)) : ℕ := Nz ℓ - kk e ℓ occ

variable [NeZero n]

noncomputable def fslot (occ : Finset (Fin n)) : Fin n := Classical.epsilon (fun j : Fin n => j ∉ occ)

noncomputable def sel (occ : Finset (Fin n)) (h : Sq n K R) : Fin (K * R + n) :=
  if hc : cur e thr occ + 1 < K then
    if h1 : Xf enc occ h ⟨cur e thr occ, by omega⟩ <
        fv ⟨cur e thr occ, by omega⟩ (uu e ⟨cur e thr occ, by omega⟩ occ) ∧
        Xf enc occ h ⟨cur e thr occ, by omega⟩ < R then
      prI enc ⟨cur e thr occ, by omega⟩ ⟨_, h1.2⟩
    else if h2 : Xf enc occ h ⟨cur e thr occ + 1, hc⟩ < R then
      prI enc ⟨cur e thr occ + 1, hc⟩ ⟨_, h2⟩
    else if h3 : Xf enc occ h ⟨cur e thr occ, by omega⟩ < R then
      prI enc ⟨cur e thr occ, by omega⟩ ⟨_, h3⟩
    else enI (fslot occ)
  else enI (fslot occ)

noncomputable def occS (l : List (Sq n K R)) : Finset (Fin n) :=
  l.foldl (fun occ h => insert (h (sel e enc thr fv occ h)) occ) ∅

lemma occS_concat (l : List (Sq n K R)) (h : Sq n K R) :
    occS e enc thr fv (l ++ [h]) = insert (h (sel e enc thr fv (occS e enc thr fv l) h)) (occS e enc thr fv l) := by
  simp [occS, List.foldl_append]

lemma occS_nil : occS e enc thr fv ([] : List (Sq n K R)) = ∅ := rfl

lemma card_occS (l : List (Sq n K R)) : (occS e enc thr fv l).card ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [occS_nil]
  | append_singleton l h ih =>
    rw [occS_concat]
    simp only [List.length_append, List.length_singleton]
    exact (Finset.card_insert_le _ _).trans (by omega)

lemma occS_mono (l l' : List (Sq n K R)) : occS e enc thr fv l ⊆ occS e enc thr fv (l ++ l') := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' h ih =>
    rw [← List.append_assoc, occS_concat]; exact ih.trans (Finset.subset_insert _ _)

def seq (ω : Om K R Nz) : Sq n K R :=
  Fin.append (fun k : Fin (K * R) => e (Sum.inl ⟨(enc.symm k).1, ω (enc.symm k).1 (enc.symm k).2⟩))
    (fun j : Fin n => j)

omit [NeZero n] in
lemma seq_pr (ω : Om K R Nz) (ℓ : Fin K) (r : Fin R) :
    seq e enc ω (prI enc ℓ r) = e (Sum.inl ⟨ℓ, ω ℓ r⟩) := by
  simp only [seq, prI, Fin.append_left]
  rw [Equiv.symm_apply_apply]

omit [NeZero n] in
lemma seq_en (ω : Om K R Nz) (j : Fin n) : seq e enc ω (enI j) = j := by
  simp [seq, enI]

variable [∀ ℓ, NeZero (Nz ℓ)]

noncomputable def PP : PMF (Sq n K R) :=
  PMF.map (seq e enc) (PMF.uniformOfFintype (Om K R Nz))

noncomputable def Sch : Scheme n (K * R + n) :=
  ⟨PP e enc, fun past h => sel e enc thr fv (occS e enc thr fv past) h⟩

lemma occupied_eq (l : List (Sq n K R)) : (Sch e enc thr fv).occupied l = occS e enc thr fv l := by
  induction l using List.reverseRecOn with
  | nil => rw [WCLB.occupied_nil]; rfl
  | append_singleton l h ih =>
    rw [WCLB.occupied_concat, ih, occS_concat]; rfl

lemma supp_seq (h : Sq n K R) (hh : PP e enc h ≠ 0) : ∃ ω, h = seq e enc ω := by
  unfold PP at hh
  rw [← PMF.mem_support_iff, PMF.support_map] at hh
  obtain ⟨ω, _, hω⟩ := hh
  exact ⟨ω, hω.symm⟩

lemma sel_free (occ : Finset (Fin n)) (hc : occ.card < n) (ω : Om K R Nz) :
    seq e enc ω (sel e enc thr fv occ (seq e enc ω)) ∉ occ := by
  have hfs : fslot occ ∉ occ := by
    unfold fslot
    refine Classical.epsilon_spec (p := fun j : Fin n => j ∉ occ) ?_
    by_contra hall
    push Not at hall
    have : occ = univ := Finset.eq_univ_of_forall hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hc
    exact lt_irrefl _ hc
  have hX : ∀ ℓ (hX : Xf enc occ (seq e enc ω) ℓ < R),
      seq e enc ω (prI enc ℓ ⟨_, hX⟩) ∉ occ := by
    intro ℓ hX
    obtain ⟨_, h2⟩ := fr_spec _ _ hX
    exact h2
  unfold sel
  split_ifs with h1 h2 h3 h4
  · exact hX _ _
  · exact hX _ _
  · exact hX _ _
  · rw [seq_en]; exact hfs
  · rw [seq_en]; exact hfs

lemma valid (m : ℕ) (hm : m ≤ n) : (Sch e enc thr fv).Valid m := by
  intro past hlen _ h hh
  obtain ⟨ω, rfl⟩ := supp_seq e enc _ hh
  show seq e enc ω (sel e enc thr fv (occS e enc thr fv past) (seq e enc ω)) ∉ (Sch e enc thr fv).occupied past
  rw [occupied_eq]
  exact sel_free e enc thr fv _ ((card_occS e enc thr fv past).trans_lt (by omega)) ω

end Ela
end OpenAddr

end

-- ===== E3 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela

variable {n K R r0 : ℕ} {Nz : Fin K → ℕ} (e : Sl K Nz r0 ≃ Fin n)
  (enc : Fin K × Fin R ≃ Fin (K * R)) (thr : Fin K → ℕ) (fv : Fin K → ℕ → ℕ)

lemma Xf_seq (occ : Finset (Fin n)) (ω : Om K R Nz) (ℓ : Fin K) :
    Xf enc occ (seq e enc ω) ℓ = fm (Tset e ℓ occ) (ω ℓ) := by
  unfold Xf fm
  congr 1
  funext r
  apply propext
  constructor
  · rintro ⟨hr, h⟩; refine ⟨hr, ?_⟩; rw [seq_pr] at h; simpa [Tset] using h
  · rintro ⟨hr, h⟩; refine ⟨hr, ?_⟩; rw [seq_pr]; simpa [Tset] using h

/-- the three cost pieces -/
noncomputable def ph1 (c f : ℕ) (x : ℕ) : ℝ := if x < f then 3 * ((c : ℝ) + 1) * ((x : ℝ) + 1) ^ 2 else 0
noncomputable def ph2 (c R : ℕ) (y : ℕ) : ℝ := if y < R then 3 * ((c : ℝ) + 2) * ((y : ℝ) + 1) ^ 2 else 0
noncomputable def ph3 (c R B : ℕ) (x : ℕ) : ℝ := if x < R then 3 * ((c : ℝ) + 1) * ((x : ℝ) + 1) ^ 2 else B

lemma ph_nonneg1 (c f x : ℕ) : 0 ≤ ph1 c f x := by unfold ph1; split_ifs <;> positivity
lemma ph_nonneg2 (c R y : ℕ) : 0 ≤ ph2 c R y := by unfold ph2; split_ifs <;> positivity
lemma ph_nonneg3 (c R B x : ℕ) : 0 ≤ ph3 c R B x := by unfold ph3; split_ifs <;> positivity

section lev
variable {N : ℕ} [NeZero N]

lemma rho_bounds (T : Finset (Fin N)) : 0 ≤ (T.card : ℝ) / Fintype.card (Fin N) ∧
    (T.card : ℝ) / Fintype.card (Fin N) ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card (Fin N) := by exact_mod_cast Fintype.card_pos
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hc]; exact_mod_cast (Finset.card_le_univ T)

lemma E_ph1 (T : Finset (Fin N)) (c f : ℕ) (hf : f ≤ R) :
    Ex (fun w : Fin R → Fin N => ph1 c f (fm T w)) ≤
      3 * ((c : ℝ) + 1) * (f : ℝ) ^ 2 * (1 - ((T.card : ℝ) / Fintype.card (Fin N)) ^ f) := by
  obtain ⟨h0, h1⟩ := rho_bounds T
  set ρ := (T.card : ℝ) / Fintype.card (Fin N)
  rw [Ex_fm]
  have hR : ph1 c f R = 0 := by unfold ph1; rw [if_neg (by omega)]
  rw [hR, zero_mul, add_zero]
  have hle : ∀ r ∈ range R, ph1 c f r * (ρ ^ r - ρ ^ (r + 1)) ≤
      (3 * ((c : ℝ) + 1) * (f : ℝ) ^ 2) * (if r < f then ρ ^ r - ρ ^ (r + 1) else 0) := by
    intro r _
    have hd : 0 ≤ ρ ^ r - ρ ^ (r + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg h0 r]
    unfold ph1
    split_ifs with hr
    · apply mul_le_mul_of_nonneg_right _ hd
      have : ((r : ℝ) + 1) ^ 2 ≤ (f : ℝ) ^ 2 := by
        have : (r : ℝ) + 1 ≤ f := by exact_mod_cast hr
        nlinarith
      nlinarith
    · simp
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  have : (range R).filter (fun r => r < f) = range f := by
    ext r; simp; omega
  rw [this, Finset.sum_range_sub' (fun r => ρ ^ r) f, pow_zero]

lemma E_ph2 (T : Finset (Fin N)) (c : ℕ) :
    Ex (fun w : Fin R → Fin N => ph2 c R (fm T w)) =
      3 * ((c : ℝ) + 2) * Gs R ((T.card : ℝ) / Fintype.card (Fin N)) := by
  rw [Ex_fm]
  have hR : ph2 c R R = 0 := by unfold ph2; rw [if_neg (by omega)]
  rw [hR, zero_mul, add_zero, Gs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  unfold ph2; rw [if_pos hr]; ring

lemma E_ph3 (T : Finset (Fin N)) (c B : ℕ) :
    Ex (fun w : Fin R → Fin N => ph3 c R B (fm T w)) =
      3 * ((c : ℝ) + 1) * Gs R ((T.card : ℝ) / Fintype.card (Fin N)) +
        B * ((T.card : ℝ) / Fintype.card (Fin N)) ^ R := by
  rw [Ex_fm]
  have hR : ph3 c R B R = B := by unfold ph3; rw [if_neg (by omega)]
  rw [hR, Gs, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  unfold ph3; rw [if_pos hr]; ring

end lev

variable [NeZero n]

lemma cost_pt (henc : ∀ ℓ r, ((enc (ℓ, r) : ℕ) : ℝ) + 1 ≤ 3 * ((ℓ : ℝ) + 1) * ((r : ℝ) + 1) ^ 2)
    (occ : Finset (Fin n)) (hc : cur e thr occ + 1 < K) (h : Sq n K R)
    (hf : fv ⟨cur e thr occ, by omega⟩ (uu e ⟨cur e thr occ, by omega⟩ occ) ≤ R) :
    ((sel e enc thr fv occ h : ℕ) : ℝ) + 1 ≤
      ph1 (cur e thr occ) (fv ⟨cur e thr occ, by omega⟩ (uu e ⟨cur e thr occ, by omega⟩ occ))
          (Xf enc occ h ⟨cur e thr occ, by omega⟩) +
        (if fv ⟨cur e thr occ, by omega⟩ (uu e ⟨cur e thr occ, by omega⟩ occ) ≤
            Xf enc occ h ⟨cur e thr occ, by omega⟩ then (1 : ℝ) else 0) *
          ph2 (cur e thr occ) R (Xf enc occ h ⟨cur e thr occ + 1, hc⟩) +
        (if R ≤ Xf enc occ h ⟨cur e thr occ + 1, hc⟩ then (1 : ℝ) else 0) *
          ph3 (cur e thr occ) R (K * R + n) (Xf enc occ h ⟨cur e thr occ, by omega⟩) := by
  set c := cur e thr occ with hcdef
  set f := fv ⟨c, by omega⟩ (uu e ⟨c, by omega⟩ occ) with hfdef
  set X := Xf enc occ h ⟨c, by omega⟩ with hXdef
  set Y := Xf enc occ h ⟨c + 1, hc⟩ with hYdef
  have hXR : X ≤ R := fr_le _ _
  have hYR : Y ≤ R := fr_le _ _
  have n1 := ph_nonneg1 c f X
  have n2 := ph_nonneg2 c R Y
  have n3 := ph_nonneg3 c R (K * R + n) X
  have i1 : (0 : ℝ) ≤ if f ≤ X then 1 else 0 := by split_ifs <;> norm_num
  have i2 : (0 : ℝ) ≤ if R ≤ Y then 1 else 0 := by split_ifs <;> norm_num
  have hsel : sel e enc thr fv occ h = (if h1 : X < f ∧ X < R then prI enc ⟨c, by omega⟩ ⟨_, h1.2⟩
      else if h2 : Y < R then prI enc ⟨c + 1, hc⟩ ⟨_, h2⟩
      else if h3 : X < R then prI enc ⟨c, by omega⟩ ⟨_, h3⟩
      else enI (fslot occ)) := by
    unfold sel; rw [dif_pos hc]
  rw [hsel]
  have hpr : ∀ (ℓ : Fin K) (r : Fin R), (((prI enc ℓ r : Fin (K * R + n)) : ℕ) : ℝ) + 1 ≤
      3 * ((ℓ : ℝ) + 1) * ((r : ℝ) + 1) ^ 2 := fun ℓ r => henc ℓ r
  by_cases h1 : X < f ∧ X < R
  · rw [dif_pos h1]
    have := hpr ⟨c, by omega⟩ ⟨X, h1.2⟩
    have hp : ph1 c f X = 3 * ((c : ℝ) + 1) * ((X : ℝ) + 1) ^ 2 := by unfold ph1; rw [if_pos h1.1]
    simp only [Fin.val_mk] at this
    nlinarith
  rw [dif_neg h1]
  have hfX : f ≤ X := by
    by_contra hh; push Not at hh; exact h1 ⟨hh, by omega⟩
  rw [if_pos hfX, one_mul]
  by_cases h2 : Y < R
  · rw [dif_pos h2]
    have := hpr ⟨c + 1, hc⟩ ⟨Y, h2⟩
    have hp : ph2 c R Y = 3 * ((c : ℝ) + 2) * ((Y : ℝ) + 1) ^ 2 := by unfold ph2; rw [if_pos h2]
    simp only [Fin.val_mk] at this
    push_cast at this
    have e2 : ((c : ℝ) + 1 + 1) = (c : ℝ) + 2 := by ring
    rw [e2] at this
    nlinarith
  rw [dif_neg h2]
  have hRY : R ≤ Y := by omega
  rw [if_pos hRY, one_mul]
  by_cases h3 : X < R
  · rw [dif_pos h3]
    have := hpr ⟨c, by omega⟩ ⟨X, h3⟩
    have hp : ph3 c R (K * R + n) X = 3 * ((c : ℝ) + 1) * ((X : ℝ) + 1) ^ 2 := by unfold ph3; rw [if_pos h3]
    simp only [Fin.val_mk] at this
    nlinarith
  · rw [dif_neg h3]
    have hp : ph3 c R (K * R + n) X = ((K * R + n : ℕ) : ℝ) := by unfold ph3; rw [if_neg h3]
    have : ((enI (fslot occ) : Fin (K * R + n)) : ℕ) + 1 ≤ K * R + n := (enI (fslot occ)).2
    have : (((enI (fslot occ) : Fin (K * R + n)) : ℕ) : ℝ) + 1 ≤ ((K * R + n : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith

variable [∀ ℓ, NeZero (Nz ℓ)]

noncomputable def rh (ℓ : Fin K) (occ : Finset (Fin n)) : ℝ := (kk e ℓ occ : ℝ) / Nz ℓ

lemma cost_state (henc : ∀ ℓ r, ((enc (ℓ, r) : ℕ) : ℝ) + 1 ≤ 3 * ((ℓ : ℝ) + 1) * ((r : ℝ) + 1) ^ 2)
    (occ : Finset (Fin n)) (hc : cur e thr occ + 1 < K)
    (hf : fv ⟨cur e thr occ, by omega⟩ (uu e ⟨cur e thr occ, by omega⟩ occ) ≤ R) :
    ∑ h, ((PP e enc) h).toReal * (((sel e enc thr fv occ h : ℕ) : ℝ) + 1) ≤
      3 * ((cur e thr occ : ℝ) + 1) * ((fv ⟨cur e thr occ, by omega⟩ (uu e ⟨cur e thr occ, by omega⟩ occ) : ℕ) : ℝ) ^ 2 *
          (1 - rh e ⟨cur e thr occ, by omega⟩ occ ^ (fv ⟨cur e thr occ, by omega⟩ (uu e ⟨cur e thr occ, by omega⟩ occ))) +
        rh e ⟨cur e thr occ, by omega⟩ occ ^ (fv ⟨cur e thr occ, by omega⟩ (uu e ⟨cur e thr occ, by omega⟩ occ)) *
          (3 * ((cur e thr occ : ℝ) + 2) * Gs R (rh e ⟨cur e thr occ + 1, hc⟩ occ)) +
        rh e ⟨cur e thr occ + 1, hc⟩ occ ^ R *
          (3 * ((cur e thr occ : ℝ) + 1) * Gs R (rh e ⟨cur e thr occ, by omega⟩ occ) +
            ((K * R + n : ℕ) : ℝ) * rh e ⟨cur e thr occ, by omega⟩ occ ^ R) := by
  set c := cur e thr occ with hcdef
  set ℓ : Fin K := ⟨c, by omega⟩
  set ℓ1 : Fin K := ⟨c + 1, hc⟩
  set f := fv ℓ (uu e ℓ occ)
  have hne : ℓ1 ≠ ℓ := by intro h; have := congrArg Fin.val h; simp [ℓ, ℓ1] at this
  unfold PP
  rw [Fun.sum_map_uniform]
  change Ex (fun ω : Om K R Nz => ((sel e enc thr fv occ (seq e enc ω) : ℕ) : ℝ) + 1) ≤ _
  refine (Ex_mono _ _ fun ω => cost_pt e enc thr fv henc occ hc (seq e enc ω) hf).trans ?_
  simp only [Xf_seq]
  rw [Ex_add, Ex_add]
  have hr : ∀ j : Fin K, rh e j occ = ((Tset e j occ).card : ℝ) / Fintype.card (Fin (Nz j)) := by
    intro j; simp [rh, kk]
  rw [Ex_pi1 (β := fun j => Fin R → Fin (Nz j)) ℓ (fun w => ph1 c f (fm (Tset e ℓ occ) w))]
  rw [Ex_pi2 (β := fun j => Fin R → Fin (Nz j)) ℓ ℓ1 hne
    (fun w => if f ≤ fm (Tset e ℓ occ) w then (1 : ℝ) else 0) (fun w => ph2 c R (fm (Tset e ℓ1 occ) w))]
  rw [Ex_pi2 (β := fun j => Fin R → Fin (Nz j)) ℓ1 ℓ hne.symm
    (fun w => if R ≤ fm (Tset e ℓ1 occ) w then (1 : ℝ) else 0) (fun w => ph3 c R (K * R + n) (fm (Tset e ℓ occ) w))]
  rw [Ex_ge_fm _ _ hf, Ex_ge_fm _ _ le_rfl, E_ph2, E_ph3, ← hr, ← hr]
  have := E_ph1 (R := R) (Tset e ℓ occ) c f hf
  rw [← hr] at this
  linarith

end Ela
end OpenAddr

end

-- ===== Mart =====
section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace WCLB
variable {n H : ℕ} (P : PMF (Seq n H))

/-- Supermartingale: one step of the i.i.d. process does not increase the expectation. -/
lemma ev_supermart (Z : List (Seq n H) → ℝ)
    (hZ : ∀ l, ∑ h, (P h).toReal * Z (l ++ [h]) ≤ Z l) (k : ℕ) (l : List (Seq n H)) :
    ev P k Z l ≤ Z l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [ev_succ]
    calc ∑ h, (P h).toReal * ev P k Z (l ++ [h]) ≤ ∑ h, (P h).toReal * Z (l ++ [h]) :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (ih _) (p_nonneg P h)
      _ ≤ Z l := hZ l

/-- Markov's inequality for `ev`: an event on which `Z ≥ c > 0` (with `Z ≥ 0`) has
probability at most `ev Z / c`. -/
lemma ev_markov (k : ℕ) (l : List (Seq n H)) (E : List (Seq n H) → Prop) [DecidablePred E]
    (Z : List (Seq n H) → ℝ) (c : ℝ) (hc : 0 < c) (hZ0 : ∀ x, 0 ≤ Z x)
    (hE : ∀ x, E x → c ≤ Z x) :
    ev P k (fun x => if E x then 1 else 0) l ≤ ev P k Z l / c := by
  rw [le_div_iff₀ hc, mul_comm, ← ev_smul]
  refine ev_mono P k _ _ l fun x => ?_
  split_ifs with h
  · simpa using hE x h
  · simpa using hZ0 x

end WCLB
end OpenAddr

end

-- ===== E4 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela
open WCLB

section cnt
variable {n H : ℕ}

noncomputable def cntA (p : List (Seq n H) → Seq n H → Prop) : List (Seq n H) → List (Seq n H) → ℕ
  | _, [] => 0
  | pre, h :: rest => (if p pre h then 1 else 0) + cntA p (pre ++ [h]) rest

noncomputable def cnt (p : List (Seq n H) → Seq n H → Prop) (l : List (Seq n H)) : ℕ := cntA p [] l

lemma cntA_concat (p : List (Seq n H) → Seq n H → Prop) (l : List (Seq n H)) (h : Seq n H)
    (pre : List (Seq n H)) :
    cntA p pre (l ++ [h]) = cntA p pre l + if p (pre ++ l) h then 1 else 0 := by
  induction l generalizing pre with
  | nil => simp [cntA]
  | cons g l ih =>
    simp only [List.cons_append, cntA, ih, List.append_assoc, List.nil_append, List.cons_append]
    omega

@[simp] lemma cnt_nil (p : List (Seq n H) → Seq n H → Prop) : cnt p [] = 0 := rfl

lemma cnt_concat (p : List (Seq n H) → Seq n H → Prop) (l : List (Seq n H)) (h : Seq n H) :
    cnt p (l ++ [h]) = cnt p l + if p l h then 1 else 0 := by
  simp [cnt, cntA_concat]

lemma cnt_mono_app (p : List (Seq n H) → Seq n H → Prop) (l l' : List (Seq n H)) :
    cnt p l ≤ cnt p (l ++ l') := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' h ih => rw [← List.append_assoc, cnt_concat]; omega

lemma ev_cnt (P : PMF (Seq n H)) (p : List (Seq n H) → Seq n H → Prop) (k : ℕ) (l : List (Seq n H)) :
    ev P k (fun x => (cnt p x : ℝ)) l = (cnt p l : ℝ) +
      ∑ s ∈ range k, ev P s (fun x => ∑ h, (P h).toReal * (if p x h then (1 : ℝ) else 0)) l := by
  induction k with
  | zero => simp [ev_zero]
  | succ k ih =>
    rw [ev_succ', Finset.sum_range_succ, ← add_assoc, ← ih, ← ev_add]
    congr 1
    funext x
    simp only [cnt_concat]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, sum_p, one_mul]

end cnt

variable {n K R r0 : ℕ} {Nz : Fin K → ℕ} (e : Sl K Nz r0 ≃ Fin n)
  (enc : Fin K × Fin R ≃ Fin (K * R)) (thr : Fin K → ℕ) (fv : Fin K → ℕ → ℕ)

/-! ### level counts -/

lemma kk_mono (j : Fin K) (o o' : Finset (Fin n)) (h : o ⊆ o') : kk e j o ≤ kk e j o' := by
  unfold kk Tset
  exact Finset.card_le_card fun x hx => by simp at hx ⊢; exact h hx

lemma kk_le (j : Fin K) (o : Finset (Fin n)) : kk e j o ≤ Nz j := by
  unfold kk; exact (Finset.card_le_univ _).trans (by simp)

lemma kk_insert_other (j : Fin K) (o : Finset (Fin n)) (s : Fin n)
    (hs : ∀ x : Fin (Nz j), s ≠ e (Sum.inl ⟨j, x⟩)) : kk e j (insert s o) = kk e j o := by
  unfold kk Tset
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact absurd h.symm (hs x)
    · exact h
  · exact Or.inr

lemma Tset_insert (j : Fin K) (o : Finset (Fin n)) (x0 : Fin (Nz j)) :
    Tset e j (insert (e (Sum.inl ⟨j, x0⟩)) o) = insert x0 (Tset e j o) := by
  ext x; simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · left; have := e.injective h; simp at this; exact this
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h

lemma kk_insert_lvl (j : Fin K) (o : Finset (Fin n)) (x0 : Fin (Nz j)) :
    kk e j (insert (e (Sum.inl ⟨j, x0⟩)) o) ≤ kk e j o + 1 := by
  unfold kk; rw [Tset_insert]; exact Finset.card_insert_le _ _

lemma kk_insert_new (j : Fin K) (o : Finset (Fin n)) (x0 : Fin (Nz j)) (hx : e (Sum.inl ⟨j, x0⟩) ∉ o) :
    kk e j (insert (e (Sum.inl ⟨j, x0⟩)) o) = kk e j o + 1 := by
  unfold kk; rw [Tset_insert, Finset.card_insert_of_notMem]
  simp [Tset, hx]

lemma kk_insert_le (j : Fin K) (o : Finset (Fin n)) (s : Fin n) : kk e j (insert s o) ≤ kk e j o + 1 := by
  by_cases hs : ∃ x : Fin (Nz j), s = e (Sum.inl ⟨j, x⟩)
  · obtain ⟨x, rfl⟩ := hs; exact kk_insert_lvl e j o x
  · push Not at hs; rw [kk_insert_other e j o s hs]; omega

/-! ### cur -/

lemma closed_mono (i : Fin K) (o o' : Finset (Fin n)) (h : o ⊆ o') (hc : closed e thr i o) :
    closed e thr i o' := by
  unfold closed at *; have := kk_mono e i o o' h; omega

lemma cur_spec (o : Finset (Fin n)) (hc : cur e thr o + 1 < K) : ¬ closed e thr ⟨cur e thr o, by omega⟩ o := by
  unfold cur at hc ⊢
  split_ifs with h
  · obtain ⟨_, h2⟩ := Nat.find_spec h; exact h2
  · rw [dif_neg h] at hc; omega

lemma cur_le (o : Finset (Fin n)) (i : ℕ) (hi : i + 1 < K) (hnc : ¬ closed e thr ⟨i, by omega⟩ o) :
    cur e thr o ≤ i := by
  unfold cur
  have h : ∃ i, ∃ hi : i + 1 < K, ¬ closed e thr ⟨i, by omega⟩ o := ⟨i, hi, hnc⟩
  rw [dif_pos h]
  exact Nat.find_min' h ⟨hi, hnc⟩

lemma lt_cur (o : Finset (Fin n)) (i : ℕ) (hi : i + 1 < K) (hlt : i < cur e thr o) :
    closed e thr ⟨i, by omega⟩ o := by
  by_contra h; have := cur_le e thr o i hi h; omega

lemma cur_cases (o : Finset (Fin n)) : cur e thr o + 1 < K ∨ cur e thr o = K := by
  unfold cur; split_ifs with hh
  · obtain ⟨hi, _⟩ := Nat.find_spec hh; exact Or.inl hi
  · exact Or.inr rfl

lemma cur_mono (o o' : Finset (Fin n)) (h : o ⊆ o') : cur e thr o ≤ cur e thr o' := by
  by_contra hlt
  push Not at hlt
  rcases cur_cases e thr o' with hc' | hc'
  · have hcl := lt_cur e thr o _ hc' hlt
    exact cur_spec e thr o' hc' (closed_mono e thr _ o o' h hcl)
  · rcases cur_cases e thr o with h1 | h1 <;> omega

lemma lvl_ne (j j' : Fin K) (x : Fin (Nz j)) (y : Fin (Nz j')) (h : j ≠ j') :
    e (Sum.inl ⟨j, x⟩) ≠ e (Sum.inl ⟨j', y⟩) := by
  intro hh; have := e.injective hh; simp at this; exact h this.1

variable [NeZero n]

lemma enum_of_cur (o : Finset (Fin n)) (h : Sq n K R) (hc : ¬ cur e thr o + 1 < K) :
    K * R ≤ (sel e enc thr fv o h : ℕ) := by
  unfold sel; rw [dif_neg hc]; simp [enI]

lemma slot_cases (o : Finset (Fin n)) (ω : Om K R Nz) (hc : cur e thr o + 1 < K)
    (hnE : (sel e enc thr fv o (seq e enc ω) : ℕ) < K * R) (hfR : ∀ j u, fv j u ≤ R) :
    (∃ y, seq e enc ω (sel e enc thr fv o (seq e enc ω)) = e (Sum.inl (Sigma.mk (⟨cur e thr o, Nat.lt_of_succ_lt hc⟩ : Fin K) y))) ∨
    (fv ⟨cur e thr o, by omega⟩ (uu e ⟨cur e thr o, by omega⟩ o) ≤ Xf enc o (seq e enc ω) ⟨cur e thr o, by omega⟩ ∧
      ∃ y, seq e enc ω (sel e enc thr fv o (seq e enc ω)) = e (Sum.inl (Sigma.mk (⟨cur e thr o + 1, hc⟩ : Fin K) y))) := by
  revert hnE
  unfold sel; rw [dif_pos hc]
  intro hnE
  by_cases h1 : Xf enc o (seq e enc ω) ⟨cur e thr o, by omega⟩ <
        fv ⟨cur e thr o, by omega⟩ (uu e ⟨cur e thr o, by omega⟩ o) ∧
        Xf enc o (seq e enc ω) ⟨cur e thr o, by omega⟩ < R
  · rw [dif_pos h1]; left; rw [seq_pr]; exact ⟨_, rfl⟩
  · rw [dif_neg h1] at hnE ⊢
    by_cases h2 : Xf enc o (seq e enc ω) ⟨cur e thr o + 1, hc⟩ < R
    · rw [dif_pos h2]; right
      refine ⟨?_, ?_⟩
      · by_contra hh; push Not at hh
        exact h1 ⟨hh, lt_of_lt_of_le hh (hfR _ _)⟩
      · rw [seq_pr]; exact ⟨_, rfl⟩
    · rw [dif_neg h2] at hnE ⊢
      by_cases h3 : Xf enc o (seq e enc ω) ⟨cur e thr o, by omega⟩ < R
      · rw [dif_pos h3]; left; rw [seq_pr]; exact ⟨_, rfl⟩
      · rw [dif_neg h3] at hnE; simp [enI] at hnE

/-- the key lands in the first `f` probes of the current level -/
lemma slot_first (o : Finset (Fin n)) (ω : Om K R Nz) (hc : cur e thr o + 1 < K)
    (h1 : Xf enc o (seq e enc ω) ⟨cur e thr o, by omega⟩ <
        fv ⟨cur e thr o, by omega⟩ (uu e ⟨cur e thr o, by omega⟩ o)) (hfR : ∀ j u, fv j u ≤ R) :
    ∃ y, seq e enc ω (sel e enc thr fv o (seq e enc ω)) = e (Sum.inl (Sigma.mk (⟨cur e thr o, Nat.lt_of_succ_lt hc⟩ : Fin K) y)) ∧
      e (Sum.inl (Sigma.mk (⟨cur e thr o, Nat.lt_of_succ_lt hc⟩ : Fin K) y)) ∉ o := by
  have h1' : Xf enc o (seq e enc ω) ⟨cur e thr o, by omega⟩ <
        fv ⟨cur e thr o, by omega⟩ (uu e ⟨cur e thr o, by omega⟩ o) ∧
        Xf enc o (seq e enc ω) ⟨cur e thr o, by omega⟩ < R := ⟨h1, lt_of_lt_of_le h1 (hfR _ _)⟩
  have hsel : sel e enc thr fv o (seq e enc ω) = prI enc ⟨cur e thr o, by omega⟩ ⟨_, h1'.2⟩ := by
    unfold sel; rw [dif_pos hc, dif_pos h1']
  rw [hsel, seq_pr]
  refine ⟨_, rfl, ?_⟩
  have := fr_spec _ _ h1'.2
  obtain ⟨_, hh⟩ := this
  rw [seq_pr] at hh
  exact hh

end Ela
end OpenAddr

end

-- ===== E5 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela
open WCLB

variable {n K R r0 : ℕ} {Nz : Fin K → ℕ} (e : Sl K Nz r0 ≃ Fin n)
  (enc : Fin K × Fin R ≃ Fin (K * R)) (thr : Fin K → ℕ) (fv : Fin K → ℕ → ℕ) [NeZero n]

def pE (l : List (Sq n K R)) (h : Sq n K R) : Prop :=
  K * R ≤ (sel e enc thr fv (occS e enc thr fv l) h : ℕ)

def pF (j : Fin K) (l : List (Sq n K R)) (h : Sq n K R) : Prop :=
  cur e thr (occS e enc thr fv l) = j ∧ fv j (uu e j (occS e enc thr fv l)) ≤ Xf enc (occS e enc thr fv l) h j

def Good (l : List (Sq n K R)) : Prop := ∀ g ∈ l, ∃ ω, g = seq e enc ω

lemma inv (hfR : ∀ j u, fv j u ≤ R) : ∀ l : List (Sq n K R), Good e enc l → cnt (pE e enc thr fv) l = 0 →
    (∀ j : Fin K, cur e thr (occS e enc thr fv l) + 1 < j → kk e j (occS e enc thr fv l) = 0) ∧
    (∀ i (hi : i + 1 < K), cur e thr (occS e enc thr fv l) = i →
      kk e ⟨i + 1, hi⟩ (occS e enc thr fv l) ≤ cnt (pF e enc thr fv ⟨i, by omega⟩) l) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    have h0 : ∀ j : Fin K, kk e j (occS e enc thr fv ([] : List (Sq n K R))) = 0 := by
      intro j; simp [kk, Tset, occS_nil]
    exact ⟨fun j _ => h0 j, fun i hi _ => by rw [h0]; exact Nat.zero_le _⟩
  | append_singleton l h ih =>
    intro hg hE
    have hgl : Good e enc l := fun g hgm => hg g (List.mem_append_left _ hgm)
    obtain ⟨ω, rfl⟩ := hg h (by simp)
    rw [cnt_concat] at hE
    have hE1 : cnt (pE e enc thr fv) l = 0 := by omega
    have hE2 : ¬ pE e enc thr fv l (seq e enc ω) := by intro hp; rw [if_pos hp] at hE; omega
    obtain ⟨IH1, IH2⟩ := ih hgl hE1
    set o := occS e enc thr fv l with ho
    have hc : cur e thr o + 1 < K := by
      by_contra hc; exact hE2 (enum_of_cur e enc thr fv o _ hc)
    have hnE : (sel e enc thr fv o (seq e enc ω) : ℕ) < K * R := by
      unfold pE at hE2; push Not at hE2; exact hE2
    rw [occS_concat, ← ho]
    set s := seq e enc ω (sel e enc thr fv o (seq e enc ω)) with hs
    have hmono : cur e thr o ≤ cur e thr (insert s o) := cur_mono e thr _ _ (Finset.subset_insert _ _)
    -- s lies in level c or c+1
    have hcases := slot_cases e enc thr fv o ω hc hnE hfR
    have hother : ∀ j : Fin K, (j : ℕ) ≠ cur e thr o → (j : ℕ) ≠ cur e thr o + 1 →
        kk e j (insert s o) = kk e j o := by
      intro j h1 h2
      apply kk_insert_other
      intro x hx
      rcases hcases with ⟨y, hy⟩ | ⟨_, y, hy⟩
      · rw [← hs] at hy; rw [hy] at hx
        exact lvl_ne e _ _ y x (by intro hh; apply h1; rw [← hh]) hx
      · rw [← hs] at hy; rw [hy] at hx
        exact lvl_ne e _ _ y x (by intro hh; apply h2; rw [← hh]) hx
    refine ⟨fun j hj => ?_, fun i hi hci => ?_⟩
    · rw [hother j (by omega) (by omega)]; exact IH1 j (by omega)
    · rw [cnt_concat]
      by_cases hic : i = cur e thr o
      · subst hic
        rcases hcases with ⟨y, hy⟩ | ⟨hfX, y, hy⟩
        · have : kk e ⟨cur e thr o + 1, hi⟩ (insert s o) = kk e ⟨cur e thr o + 1, hi⟩ o := by
            apply kk_insert_other
            intro x hx; rw [← hs] at hy; rw [hy] at hx
            exact lvl_ne e _ _ y x (by intro hh; have := congrArg Fin.val hh; simp at this) hx
          rw [this]; have := IH2 _ hi rfl; omega
        · have hp : pF e enc thr fv ⟨cur e thr o, by omega⟩ l (seq e enc ω) := ⟨rfl, hfX⟩
          rw [if_pos hp]
          have := kk_insert_le e ⟨cur e thr o + 1, hi⟩ o s
          have := IH2 _ hi rfl; omega
      · have hgt : cur e thr o < i := by omega
        rw [hother ⟨i + 1, hi⟩ (by simp; omega) (by simp; omega), IH1 ⟨i + 1, hi⟩ (by simp; omega)]
        exact Nat.zero_le _

lemma slot_first' (o : Finset (Fin n)) (ω : Om K R Nz) (j : Fin K) (hcj : cur e thr o = j)
    (hc : cur e thr o + 1 < K)
    (h1 : Xf enc o (seq e enc ω) j < fv j (uu e j o)) (hfR : ∀ j u, fv j u ≤ R) :
    ∃ y, seq e enc ω (sel e enc thr fv o (seq e enc ω)) = e (Sum.inl ⟨j, y⟩) ∧
      e (Sum.inl ⟨j, y⟩) ∉ o := by
  rcases j with ⟨jv, hjv⟩
  simp only at hcj
  subst hcj
  exact slot_first e enc thr fv o ω hc h1 hfR

/-! ### Exponential supermartingale for the failure counters -/

section mart
variable (θ : Fin K → ℝ) (wv : Fin K → ℕ → ℝ)

noncomputable def Mf (j : Fin K) (u : ℕ) : ℝ := ∏ v ∈ Ioc (thr j) u, (1 + wv j v)

lemma Mf_one_le (hw : ∀ j v, 0 ≤ wv j v) (j : Fin K) (u : ℕ) : 1 ≤ Mf thr wv j u :=
  Finset.one_le_prod fun v _ => by linarith [hw j v]

lemma Mf_mono (hw : ∀ j v, 0 ≤ wv j v) (j : Fin K) (u u' : ℕ) (h : u ≤ u') :
    Mf thr wv j u ≤ Mf thr wv j u' := by
  unfold Mf
  rw [← Finset.prod_sdiff (Finset.Ioc_subset_Ioc_right h (a := thr j))]
  have h1 : 1 ≤ ∏ v ∈ Ioc (thr j) u' \ Ioc (thr j) u, (1 + wv j v) :=
    Finset.one_le_prod fun v _ => by linarith [hw j v]
  have h2 : 0 ≤ ∏ v ∈ Ioc (thr j) u, (1 + wv j v) :=
    Finset.prod_nonneg fun v _ => by linarith [hw j v]
  nlinarith

lemma Mf_succ (j : Fin K) (u : ℕ) (hu : thr j ≤ u) :
    Mf thr wv j (u + 1) = Mf thr wv j u * (1 + wv j (u + 1)) := by
  unfold Mf; exact Finset.prod_Ioc_succ_top hu _

noncomputable def Zf (j : Fin K) (l : List (Sq n K R)) : ℝ :=
  (1 + θ j) ^ cnt (pF e enc thr fv j) l * Mf thr wv j (uu e j (occS e enc thr fv l))

variable [∀ ℓ, NeZero (Nz ℓ)]

lemma Zf_step (hfR : ∀ j u, fv j u ≤ R) (hw : ∀ j v, 0 ≤ wv j v) (hθ : ∀ j, 0 ≤ θ j)
    (hstep : ∀ j u, thr j < u → u ≤ Nz j →
      (1 - (((Nz j - u : ℕ) : ℝ) / Nz j) ^ fv j u) / (1 + wv j u) +
        (((Nz j - u : ℕ) : ℝ) / Nz j) ^ fv j u * (1 + θ j) ≤ 1)
    (j : Fin K) (l : List (Sq n K R)) :
    ∑ h, ((PP e enc) h).toReal * Zf e enc thr fv θ wv j (l ++ [h]) ≤ Zf e enc thr fv θ wv j l := by
  set o := occS e enc thr fv l with ho
  have hZ0 : 0 ≤ Zf e enc thr fv θ wv j l :=
    mul_nonneg (pow_nonneg (by linarith [hθ j]) _) (by linarith [Mf_one_le thr wv hw j (uu e j o)])
  unfold PP
  rw [Fun.sum_map_uniform]
  change Ex (fun ω : Om K R Nz => Zf e enc thr fv θ wv j (l ++ [seq e enc ω])) ≤ _
  have huu : ∀ ω : Om K R Nz, uu e j (occS e enc thr fv (l ++ [seq e enc ω])) ≤ uu e j o := by
    intro ω; unfold uu; rw [occS_concat, ← ho]
    have := kk_mono e j o _ (Finset.subset_insert (seq e enc ω (sel e enc thr fv o (seq e enc ω))) o)
    omega
  by_cases hj : cur e thr o = j ∧ cur e thr o + 1 < K
  · obtain ⟨hcj, hc⟩ := hj
    have hjv : (⟨cur e thr o, by omega⟩ : Fin K) = j := Fin.ext hcj
    have hnc := cur_spec e thr o hc
    rw [hjv] at hnc
    unfold closed at hnc
    have hkle := kk_le e j o
    set u := uu e j o with hu
    have hut : thr j < u := by rw [hu]; unfold uu; omega
    set f := fv j u with hf
    set ρ := (((Nz j - u : ℕ) : ℝ) / Nz j) with hρ
    have hρ' : ρ = ((Tset e j o).card : ℝ) / Fintype.card (Fin (Nz j)) := by
      rw [hρ, Fintype.card_fin]; congr 2; rw [hu]; unfold uu; unfold kk; have := kk_le e j o; unfold kk at this; omega
    have hpt : ∀ ω : Om K R Nz, Zf e enc thr fv θ wv j (l ++ [seq e enc ω]) ≤
        Zf e enc thr fv θ wv j l * (1 / (1 + wv j u) +
          (if f ≤ fm (Tset e j o) (ω j) then (1 : ℝ) else 0) * ((1 + θ j) - 1 / (1 + wv j u))) := by
      intro ω
      have hX : Xf enc o (seq e enc ω) j = fm (Tset e j o) (ω j) := Xf_seq e enc o ω j
      unfold Zf
      rw [cnt_concat]
      by_cases hfX : f ≤ fm (Tset e j o) (ω j)
      · have hp : pF e enc thr fv j l (seq e enc ω) := ⟨hcj, by rw [← ho, hX]; exact hfX⟩
        rw [if_pos hp, if_pos hfX, pow_succ]
        have h1 := Mf_mono thr wv hw j _ _ (huu ω)
        rw [← ho]
        have hp0 : 0 ≤ (1 + θ j) ^ cnt (pF e enc thr fv j) l := pow_nonneg (by linarith [hθ j]) _
        have h2 : 0 ≤ Mf thr wv j (uu e j (occS e enc thr fv (l ++ [seq e enc ω]))) := by
          linarith [Mf_one_le thr wv hw j (uu e j (occS e enc thr fv (l ++ [seq e enc ω])))]
        have : 1 / (1 + wv j u) + 1 * (1 + θ j - 1 / (1 + wv j u)) = 1 + θ j := by ring
        rw [this]
        calc (1 + θ j) ^ cnt (pF e enc thr fv j) l * (1 + θ j) *
              Mf thr wv j (uu e j (occS e enc thr fv (l ++ [seq e enc ω])))
            ≤ (1 + θ j) ^ cnt (pF e enc thr fv j) l * (1 + θ j) * Mf thr wv j u :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hp0 (by linarith [hθ j]))
          _ = _ := by ring
      · have hp : ¬ pF e enc thr fv j l (seq e enc ω) := by
          rintro ⟨_, h2⟩; rw [← ho, hX] at h2; exact hfX h2
        rw [if_neg hp, if_neg hfX, add_zero, zero_mul, add_zero]
        push Not at hfX
        have hX' : Xf enc o (seq e enc ω) ⟨cur e thr o, by omega⟩ <
            fv ⟨cur e thr o, by omega⟩ (uu e ⟨cur e thr o, by omega⟩ o) := by
          rw [hjv, hX]; exact hfX
        obtain ⟨y, hy, hyo⟩ := slot_first' e enc thr fv o ω j hcj hc (by rw [← hX] at hfX; exact hfX) hfR
        have hocc : occS e enc thr fv (l ++ [seq e enc ω]) = insert (e (Sum.inl ⟨j, y⟩)) o := by
          rw [occS_concat, ← ho, hy]
        have hu1 : uu e j (occS e enc thr fv (l ++ [seq e enc ω])) + 1 = u := by
          rw [hocc, hu]; unfold uu; rw [kk_insert_new e j o y hyo]; omega
        have hMf : Mf thr wv j (uu e j (occS e enc thr fv l)) =
            Mf thr wv j (uu e j (occS e enc thr fv (l ++ [seq e enc ω]))) *
              (1 + wv j (uu e j (occS e enc thr fv (l ++ [seq e enc ω])) + 1)) := by
          rw [← Mf_succ thr wv j _ (by omega), hu1, hu, ho]
        rw [hMf]
        have hw1 : 0 < 1 + wv j (uu e j (occS e enc thr fv (l ++ [seq e enc ω])) + 1) := by
          linarith [hw j (uu e j (occS e enc thr fv (l ++ [seq e enc ω])) + 1)]
        apply le_of_eq
        rw [← hu1]
        field_simp
    refine (Ex_mono _ _ hpt).trans ?_
    rw [Ex_smul, Ex_add, Ex_const, Ex_pi1 (β := fun j => Fin R → Fin (Nz j)) j
      (fun w => (if f ≤ fm (Tset e j o) w then (1 : ℝ) else 0) * ((1 + θ j) - 1 / (1 + wv j u)))]
    rw [show (fun w : Fin R → Fin (Nz j) => (if f ≤ fm (Tset e j o) w then (1 : ℝ) else 0) *
        ((1 + θ j) - 1 / (1 + wv j u))) = fun w => ((1 + θ j) - 1 / (1 + wv j u)) *
        (if f ≤ fm (Tset e j o) w then (1 : ℝ) else 0) by funext w; ring]
    rw [Ex_smul, Ex_ge_fm _ _ (hfR j u), ← hρ']
    have hs := hstep j u hut (by rw [hu]; unfold uu; omega)
    rw [← hf, ← hρ] at hs
    have hw0 : 0 < 1 + wv j u := by linarith [hw j u]
    have : 1 / (1 + wv j u) + (1 + θ j - 1 / (1 + wv j u)) * ρ ^ f =
        (1 - ρ ^ f) / (1 + wv j u) + ρ ^ f * (1 + θ j) := by field_simp; ring
    rw [this]
    calc Zf e enc thr fv θ wv j l * ((1 - ρ ^ f) / (1 + wv j u) + ρ ^ f * (1 + θ j))
        ≤ Zf e enc thr fv θ wv j l * 1 := mul_le_mul_of_nonneg_left hs hZ0
      _ = _ := mul_one _
  · have hpt : ∀ ω : Om K R Nz, Zf e enc thr fv θ wv j (l ++ [seq e enc ω]) ≤ Zf e enc thr fv θ wv j l := by
      intro ω
      unfold Zf
      rw [cnt_concat, if_neg]
      · rw [add_zero, ← ho]
        exact mul_le_mul_of_nonneg_left (Mf_mono thr wv hw j _ _ (huu ω))
          (pow_nonneg (by linarith [hθ j]) _)
      · rintro ⟨h1, _⟩
        apply hj
        refine ⟨h1, ?_⟩
        rcases cur_cases e thr (occS e enc thr fv l) with h2 | h2
        · exact h2
        · have := j.2; omega
    exact (Ex_mono _ _ hpt).trans (le_of_eq (Ex_const _))

end mart

end Ela
end OpenAddr

end

-- ===== E7 =====
section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Ela

lemma Gs_le_of (R : ℕ) (x d : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hd : 0 < d) (hxd : d ≤ 1 - x) :
    Gs R x ≤ 2 / d ^ 2 := by
  have hb := Gs_bound R x h0 h1
  have hg := Gs_nonneg R x h0 h1
  rw [le_div_iff₀ (by positivity)]
  have : d ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
  nlinarith

lemma Gs_one (R : ℕ) : Gs R 1 = 0 := by simp [Gs]

lemma Gs_frac (R N k : ℕ) (hN : 0 < N) (hk : k ≤ N) : Gs R ((k : ℝ) / N) ≤ 2 * (N : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases Nat.lt_or_ge k N with h | h
  · have hd : (1 : ℝ) / N ≤ 1 - (k : ℝ) / N := by
      rw [div_le_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast h
      linarith
    have := Gs_le_of R ((k : ℝ) / N) (1 / N) (by positivity)
      (by rw [div_le_one hN']; exact_mod_cast hk) (by positivity) hd
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one] at this
    linarith
  · have : k = N := le_antisymm hk h
    subst this
    rw [div_self hN'.ne', Gs_one]; positivity

lemma state_num (c f R N N1 kk kk1 : ℕ) (B M3 : ℝ) (hN : 0 < N) (hN1 : 0 < N1) (hk : kk < N)
    (hk1 : kk1 ≤ N1) (hN1N : N1 ≤ N) (hB : 0 ≤ B)
    (hf : (f : ℝ) ^ 3 * (((N - kk : ℕ) : ℝ) / N) ≤ M3)
    (ht1 : (3 / 4 : ℝ) ^ R * (6 * ((c : ℝ) + 1) * (N : ℝ) ^ 2 + B) ≤ 1)
    (ht2 : (1 - 1 / (N : ℝ)) ^ R * B ≤ 1) :
    3 * ((c : ℝ) + 1) * (f : ℝ) ^ 2 * (1 - ((kk : ℝ) / N) ^ f) +
        ((kk : ℝ) / N) ^ f * (3 * ((c : ℝ) + 2) * Gs R ((kk1 : ℝ) / N1)) +
        ((kk1 : ℝ) / N1) ^ R * (3 * ((c : ℝ) + 1) * Gs R ((kk : ℝ) / N) + B * ((kk : ℝ) / N) ^ R) ≤
      3 * M3 * ((c : ℝ) + 1) + 96 * ((c : ℝ) + 2) + 1 +
        (if 3 * N1 < 4 * kk1 then 12 * ((c : ℝ) + 2) * (N : ℝ) ^ 2 else 0) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1' : (0 : ℝ) < N1 := by exact_mod_cast hN1
  set ρ := (kk : ℝ) / N with hρ
  set ρ1 := (kk1 : ℝ) / N1 with hρ1
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1' : ρ ≤ 1 - 1 / N := by
    have : (kk : ℝ) / N + 1 / N ≤ 1 := by
      rw [← add_div, div_le_one hN']
      have : (kk : ℝ) + 1 ≤ N := by exact_mod_cast hk
      linarith
    linarith
  have hρle : ρ ≤ 1 := by have : (0 : ℝ) ≤ 1 / N := by positivity
                          linarith
  have hσ0 : 0 ≤ ρ1 := by positivity
  have hσ1 : ρ1 ≤ 1 := by rw [hρ1, div_le_one hN1']; exact_mod_cast hk1
  have hcn : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hc1 : (0 : ℝ) ≤ 3 * ((c : ℝ) + 1) := by positivity
  have hc2 : (0 : ℝ) ≤ 3 * ((c : ℝ) + 2) := by positivity
  -- term 1
  have t1 : 3 * ((c : ℝ) + 1) * (f : ℝ) ^ 2 * (1 - ρ ^ f) ≤ 3 * M3 * ((c : ℝ) + 1) := by
    have a1 := one_sub_pow_le ρ hρ0 hρle f
    have a2 : 1 - ρ = ((N - kk : ℕ) : ℝ) / N := by
      rw [hρ, Nat.cast_sub hk.le]; field_simp
    have a3 : (f : ℝ) ^ 2 * (1 - ρ ^ f) ≤ M3 := by
      calc (f : ℝ) ^ 2 * (1 - ρ ^ f) ≤ (f : ℝ) ^ 2 * (f * (1 - ρ)) :=
            mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = (f : ℝ) ^ 3 * (((N - kk : ℕ) : ℝ) / N) := by rw [a2]; ring
        _ ≤ M3 := hf
    nlinarith
  have hpf0 : 0 ≤ ρ ^ f := pow_nonneg hρ0 f
  have hpf1 : ρ ^ f ≤ 1 := pow_le_one₀ hρ0 hρle
  have hG0 := Gs_nonneg R ρ1 hσ0 hσ1
  have hGr0 := Gs_nonneg R ρ hρ0 hρle
  have hGr : Gs R ρ ≤ 2 * (N : ℝ) ^ 2 := Gs_frac R N kk hN hk.le
  have hρR : ρ ^ R ≤ (1 - 1 / (N : ℝ)) ^ R := pow_le_pow_left₀ hρ0 hρ1' R
  have hρR0 : 0 ≤ ρ ^ R := pow_nonneg hρ0 R
  have hσR0 : 0 ≤ ρ1 ^ R := pow_nonneg hσ0 R
  have hσR1 : ρ1 ^ R ≤ 1 := pow_le_one₀ hσ0 hσ1
  have hBR : B * ρ ^ R ≤ 1 := by
    calc B * ρ ^ R ≤ B * (1 - 1 / (N : ℝ)) ^ R := mul_le_mul_of_nonneg_left hρR hB
      _ = (1 - 1 / (N : ℝ)) ^ R * B := by ring
      _ ≤ 1 := ht2
  split_ifs with hbad
  · -- bad state
    have hG1 : Gs R ρ1 ≤ 2 * (N : ℝ) ^ 2 := by
      have := Gs_frac R N1 kk1 hN1 hk1
      have : (N1 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        have : (N1 : ℝ) ≤ N := by exact_mod_cast hN1N
        nlinarith
      linarith
    have t2 : ρ ^ f * (3 * ((c : ℝ) + 2) * Gs R ρ1) ≤ 6 * ((c : ℝ) + 2) * (N : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hG1 hc2
      calc ρ ^ f * (3 * ((c : ℝ) + 2) * Gs R ρ1) ≤ 1 * (3 * ((c : ℝ) + 2) * Gs R ρ1) :=
            mul_le_mul_of_nonneg_right hpf1 (mul_nonneg hc2 hG0)
        _ ≤ 6 * ((c : ℝ) + 2) * (N : ℝ) ^ 2 := by linarith
    have t3 : ρ1 ^ R * (3 * ((c : ℝ) + 1) * Gs R ρ + B * ρ ^ R) ≤ 6 * ((c : ℝ) + 1) * (N : ℝ) ^ 2 + 1 := by
      have := mul_le_mul_of_nonneg_left hGr hc1
      have h0 : 0 ≤ 3 * ((c : ℝ) + 1) * Gs R ρ + B * ρ ^ R :=
        add_nonneg (mul_nonneg hc1 hGr0) (mul_nonneg hB hρR0)
      calc ρ1 ^ R * (3 * ((c : ℝ) + 1) * Gs R ρ + B * ρ ^ R) ≤ 1 * (3 * ((c : ℝ) + 1) * Gs R ρ + B * ρ ^ R) :=
            mul_le_mul_of_nonneg_right hσR1 h0
        _ ≤ _ := by linarith
    have hM : 0 ≤ (N : ℝ) ^ 2 := by positivity
    have : 6 * ((c : ℝ) + 2) * (N : ℝ) ^ 2 + (6 * ((c : ℝ) + 1) * (N : ℝ) ^ 2 + 1) ≤
        96 * ((c : ℝ) + 2) + 1 + 12 * ((c : ℝ) + 2) * (N : ℝ) ^ 2 := by nlinarith
    linarith
  · -- good state
    push Not at hbad
    have hσ34 : ρ1 ≤ 3 / 4 := by
      rw [hρ1, div_le_iff₀ hN1']; have : (4 * kk1 : ℝ) ≤ 3 * N1 := by exact_mod_cast hbad
      linarith
    have hG1 : Gs R ρ1 ≤ 32 := by
      have := Gs_le_of R ρ1 (1 / 4) hσ0 hσ1 (by norm_num) (by linarith)
      norm_num at this; linarith
    have t2 : ρ ^ f * (3 * ((c : ℝ) + 2) * Gs R ρ1) ≤ 96 * ((c : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_left hG1 hc2
      calc ρ ^ f * (3 * ((c : ℝ) + 2) * Gs R ρ1) ≤ 1 * (3 * ((c : ℝ) + 2) * Gs R ρ1) :=
            mul_le_mul_of_nonneg_right hpf1 (mul_nonneg hc2 hG0)
        _ ≤ 96 * ((c : ℝ) + 2) := by linarith
    have hσR : ρ1 ^ R ≤ (3 / 4 : ℝ) ^ R := pow_le_pow_left₀ hσ0 hσ34 R
    have t3 : ρ1 ^ R * (3 * ((c : ℝ) + 1) * Gs R ρ + B * ρ ^ R) ≤ 1 := by
      have hin : 3 * ((c : ℝ) + 1) * Gs R ρ + B * ρ ^ R ≤ 6 * ((c : ℝ) + 1) * (N : ℝ) ^ 2 + B := by
        have : B * ρ ^ R ≤ B := mul_le_of_le_one_right hB (pow_le_one₀ hρ0 hρle)
        have := mul_le_mul_of_nonneg_left hGr hc1
        linarith
      calc ρ1 ^ R * (3 * ((c : ℝ) + 1) * Gs R ρ + B * ρ ^ R)
          ≤ (3 / 4 : ℝ) ^ R * (6 * ((c : ℝ) + 1) * (N : ℝ) ^ 2 + B) := by
            exact mul_le_mul hσR hin (add_nonneg (mul_nonneg hc1 hGr0) (mul_nonneg hB hρR0)) (by positivity)
        _ ≤ 1 := ht1
    linarith

end Ela
end OpenAddr

end

-- ===== E9 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela
open WCLB

/-- capacity used by the levels below `c` once they are closed -/
noncomputable def Sc {K : ℕ} (Nz thr : Fin K → ℕ) (c : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin K => (i : ℕ) < c), (Nz i - thr i)

lemma Sc_mono {K : ℕ} (Nz thr : Fin K → ℕ) (c c' : ℕ) (h : c ≤ c') : Sc Nz thr c ≤ Sc Nz thr c' := by
  unfold Sc
  apply Finset.sum_le_sum_of_subset
  intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

/-- number of levels `i < K - 1` whose capacity threshold is reached by time `t` -/
noncomputable def cntS {K : ℕ} (Nz thr : Fin K → ℕ) (t : ℕ) : ℕ :=
  ((range (K - 1)).filter (fun i => Sc Nz thr i ≤ t)).card

variable {n K R r0 : ℕ} {Nz : Fin K → ℕ} (e : Sl K Nz r0 ≃ Fin n)
  (enc : Fin K × Fin R ≃ Fin (K * R)) (thr : Fin K → ℕ) (fv : Fin K → ℕ → ℕ)

lemma kk_sum (occ : Finset (Fin n)) (s : Finset (Fin K)) : ∑ i ∈ s, kk e i occ ≤ occ.card := by
  unfold kk
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => e (Sum.inl ⟨p.1, p.2⟩)) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    have h2 := hp.2
    unfold Tset at h2
    rw [Finset.mem_filter] at h2
    exact h2.2
  · intro p _ q _ h
    exact Sum.inl_injective (e.injective h)

lemma cap (occ : Finset (Fin n)) (c : ℕ) (hc : c ≤ cur e thr occ) (hcK : c < K) :
    Sc Nz thr c ≤ occ.card := by
  unfold Sc
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (kk_sum e occ _)
  rw [Finset.mem_filter] at hi
  have h1 := lt_cur e thr occ i (by omega) (by omega)
  have h2 : closed e thr i occ := h1
  unfold closed at h2
  omega

lemma cur_lt (m : ℕ) (hK : 1 ≤ K) (hSm : m ≤ Sc Nz thr (K - 1)) (occ : Finset (Fin n))
    (hcard : occ.card < m) : cur e thr occ + 1 < K := by
  rcases cur_cases e thr occ with h | h
  · exact h
  · exfalso
    have := cap e thr occ (K - 1) (by omega) (by omega)
    omega

lemma cur_cntS (occ : Finset (Fin n)) (t : ℕ) (hc : cur e thr occ + 1 < K) (ht : occ.card ≤ t) :
    cur e thr occ + 1 ≤ cntS Nz thr t := by
  unfold cntS
  have : range (cur e thr occ + 1) ⊆ (range (K - 1)).filter (fun i => Sc Nz thr i ≤ t) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have h1 := Sc_mono Nz thr i (cur e thr occ) (by omega)
    have h2 := cap e thr occ (cur e thr occ) le_rfl (by omega)
    omega
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  exact this

variable [NeZero n]

lemma sel_lt (o : Finset (Fin n)) (h : Sq n K R) (hc : cur e thr o + 1 < K)
    (hX : Xf enc o h ⟨cur e thr o, by omega⟩ < R) : (sel e enc thr fv o h : ℕ) < K * R := by
  unfold sel; rw [dif_pos hc]
  by_cases h1 : Xf enc o h ⟨cur e thr o, by omega⟩ <
        fv ⟨cur e thr o, by omega⟩ (uu e ⟨cur e thr o, by omega⟩ o) ∧
        Xf enc o h ⟨cur e thr o, by omega⟩ < R
  · rw [dif_pos h1]; simp [prI]
  · rw [dif_neg h1]
    by_cases h2 : Xf enc o h ⟨cur e thr o + 1, hc⟩ < R
    · rw [dif_pos h2]; simp [prI]
    · rw [dif_neg h2, dif_pos hX]; simp [prI]

lemma sel_le (o : Finset (Fin n)) (h : Sq n K R) :
    ((sel e enc thr fv o h : ℕ) : ℝ) + 1 ≤ ((K * R + n : ℕ) : ℝ) := by
  have := (sel e enc thr fv o h).isLt
  have : (sel e enc thr fv o h : ℕ) + 1 ≤ K * R + n := this
  exact_mod_cast this

variable [∀ ℓ, NeZero (Nz ℓ)]

lemma cost_le_B (o : Finset (Fin n)) :
    ∑ h, ((PP e enc) h).toReal * (((sel e enc thr fv o h : ℕ) : ℝ) + 1) ≤ ((K * R + n : ℕ) : ℝ) := by
  calc ∑ h, ((PP e enc) h).toReal * (((sel e enc thr fv o h : ℕ) : ℝ) + 1)
      ≤ ∑ h, ((PP e enc) h).toReal * ((K * R + n : ℕ) : ℝ) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (sel_le e enc thr fv o h) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, sum_p, one_mul]

lemma enum_prob (l : List (Sq n K R)) (hc : cur e thr (occS e enc thr fv l) + 1 < K) :
    ∑ h, ((PP e enc) h).toReal * (if pE e enc thr fv l h then (1 : ℝ) else 0) ≤
      (1 - 1 / (Nz ⟨cur e thr (occS e enc thr fv l), by omega⟩ : ℝ)) ^ R := by
  set o := occS e enc thr fv l with ho
  set j : Fin K := ⟨cur e thr o, by omega⟩ with hj
  unfold PP
  rw [Fun.sum_map_uniform]
  change Ex (fun ω : Om K R Nz => if pE e enc thr fv l (seq e enc ω) then (1 : ℝ) else 0) ≤ _
  have hpt : ∀ ω : Om K R Nz, (if pE e enc thr fv l (seq e enc ω) then (1 : ℝ) else 0) ≤
      (if R ≤ fm (Tset e j o) (ω j) then (1 : ℝ) else 0) := by
    intro ω
    by_cases hp : pE e enc thr fv l (seq e enc ω)
    · rw [if_pos hp, if_pos]
      by_contra hX; push Not at hX
      have hX' : Xf enc o (seq e enc ω) j < R := by rw [Xf_seq]; exact hX
      have := sel_lt e enc thr fv o (seq e enc ω) hc hX'
      unfold pE at hp; rw [← ho] at hp; omega
    · rw [if_neg hp]; split_ifs <;> norm_num
  refine (Ex_mono _ _ hpt).trans ?_
  rw [Ex_pi1 (β := fun j => Fin R → Fin (Nz j)) j (fun w => if R ≤ fm (Tset e j o) w then (1 : ℝ) else 0),
    Ex_ge_fm _ _ le_rfl, Fintype.card_fin]
  have hnc : ¬ closed e thr j o := cur_spec e thr o hc
  unfold closed at hnc
  have hN : (0 : ℝ) < Nz j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hk : ((Tset e j o).card : ℝ) + 1 ≤ Nz j := by
    have : (Tset e j o).card + 1 ≤ Nz j := by unfold kk at hnc; omega
    exact_mod_cast this
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hN, sub_mul, one_div, inv_mul_cancel₀ hN.ne']
  linarith

end Ela
end OpenAddr

end

-- ===== E10 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela
open WCLB

variable {n K R r0 : ℕ} {Nz : Fin K → ℕ} (e : Sl K Nz r0 ≃ Fin n)
  (enc : Fin K × Fin R ≃ Fin (K * R)) (thr : Fin K → ℕ) (fv : Fin K → ℕ → ℕ) [NeZero n]
  [∀ ℓ, NeZero (Nz ℓ)]

noncomputable def Wb (M3 : ℝ) (t : ℕ) (l : List (Sq n K R)) : ℝ :=
  (3 * M3 * (cntS Nz thr t : ℝ) + 96 * ((cntS Nz thr t : ℝ) + 1) + 1) +
  ∑ j : Fin K, (if Sc Nz thr j ≤ t then 12 * ((j : ℝ) + 2) * (Nz j : ℝ) ^ 2 else 0) *
      (if Nz j ≤ 3 * cnt (pF e enc thr fv j) l then (1 : ℝ) else 0) +
  ((K * R + n : ℕ) : ℝ) * (if 1 ≤ cnt (pE e enc thr fv) l then (1 : ℝ) else 0)

lemma cost_le_Wb
    (henc : ∀ ℓ r, ((enc (ℓ, r) : ℕ) : ℝ) + 1 ≤ 3 * ((ℓ : ℝ) + 1) * ((r : ℝ) + 1) ^ 2)
    (hfR : ∀ j u, fv j u ≤ R) (M3 : ℝ) (hM3 : 0 ≤ M3)
    (hf3 : ∀ j u, 1 ≤ u → u ≤ Nz j → (fv j u : ℝ) ^ 3 * ((u : ℝ) / Nz j) ≤ M3)
    (ht1 : ∀ j : Fin K, (3 / 4 : ℝ) ^ R * (6 * ((j : ℝ) + 1) * (Nz j : ℝ) ^ 2 + ((K * R + n : ℕ) : ℝ)) ≤ 1)
    (ht2 : ∀ j : Fin K, (1 - 1 / (Nz j : ℝ)) ^ R * ((K * R + n : ℕ) : ℝ) ≤ 1)
    (hmono : ∀ c (hc : c + 1 < K), Nz ⟨c + 1, hc⟩ ≤ Nz ⟨c, by omega⟩)
    (hbad : ∀ c (hc : c + 1 < K) k, 3 * Nz ⟨c + 1, hc⟩ < 4 * k → Nz ⟨c, by omega⟩ ≤ 3 * k)
    (m : ℕ) (hK : 1 ≤ K) (hSm : m ≤ Sc Nz thr (K - 1))
    (t : ℕ) (htm : t < m) (l : List (Sq n K R)) (hlen : l.length = t) (hs : Supp (PP e enc) l) :
    ∑ h, ((PP e enc) h).toReal * (((sel e enc thr fv (occS e enc thr fv l) h : ℕ) : ℝ) + 1) ≤
      Wb e enc thr fv M3 t l := by
  set o := occS e enc thr fv l with ho
  have hcard : o.card ≤ t := hlen ▸ card_occS e enc thr fv l
  have hc : cur e thr o + 1 < K := cur_lt e thr m hK hSm o (by omega)
  have hcnt := cur_cntS e thr o t hc hcard
  have hS0 : 0 ≤ ∑ j : Fin K, (if Sc Nz thr j ≤ t then 12 * ((j : ℝ) + 2) * (Nz j : ℝ) ^ 2 else 0) *
      (if Nz j ≤ 3 * cnt (pF e enc thr fv j) l then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> norm_num)
  have hA0 : 0 ≤ 3 * M3 * (cntS Nz thr t : ℝ) + 96 * ((cntS Nz thr t : ℝ) + 1) + 1 := by positivity
  unfold Wb
  by_cases hE : 1 ≤ cnt (pE e enc thr fv) l
  · rw [if_pos hE, mul_one]
    have := cost_le_B e enc thr fv o
    linarith
  · rw [if_neg hE, mul_zero, add_zero]
    have hE0 : cnt (pE e enc thr fv) l = 0 := by omega
    have hgood : Good e enc l := fun g hg => supp_seq e enc g (hs g hg)
    obtain ⟨_, IH2⟩ := inv e enc thr fv hfR l hgood hE0
    set c := cur e thr o with hcdef
    set ℓ : Fin K := ⟨c, by omega⟩ with hℓ
    set ℓ1 : Fin K := ⟨c + 1, hc⟩ with hℓ1
    have hnc : ¬ closed e thr ℓ o := cur_spec e thr o hc
    unfold closed at hnc
    have hk1F : kk e ℓ1 o ≤ cnt (pF e enc thr fv ℓ) l := IH2 c hc rfl
    have hNpos : 0 < Nz ℓ := Nat.pos_of_ne_zero (NeZero.ne _)
    have hN1pos : 0 < Nz ℓ1 := Nat.pos_of_ne_zero (NeZero.ne _)
    have key := le_trans (cost_state e enc thr fv henc o hc (hfR _ _))
      (state_num c (fv ℓ (uu e ℓ o)) R (Nz ℓ) (Nz ℓ1) (kk e ℓ o) (kk e ℓ1 o) ((K * R + n : ℕ) : ℝ) M3
        hNpos hN1pos (by omega) (kk_le e ℓ1 o) (hmono c hc) (by positivity)
        (hf3 ℓ (uu e ℓ o) (by unfold uu; omega) (by unfold uu; omega)) (ht1 ℓ) (ht2 ℓ))
    have hc1 : (c : ℝ) + 1 ≤ cntS Nz thr t := by exact_mod_cast hcnt
    have hm1 : 3 * M3 * ((c : ℝ) + 1) ≤ 3 * M3 * (cntS Nz thr t : ℝ) :=
      mul_le_mul_of_nonneg_left hc1 (by positivity)
    have hbt : (if 3 * Nz ℓ1 < 4 * kk e ℓ1 o then 12 * ((c : ℝ) + 2) * (Nz ℓ : ℝ) ^ 2 else 0) ≤
        ∑ j : Fin K, (if Sc Nz thr j ≤ t then 12 * ((j : ℝ) + 2) * (Nz j : ℝ) ^ 2 else 0) *
          (if Nz j ≤ 3 * cnt (pF e enc thr fv j) l then (1 : ℝ) else 0) := by
      by_cases hb : 3 * Nz ℓ1 < 4 * kk e ℓ1 o
      · rw [if_pos hb]
        have hb' : 3 * Nz ℓ1 < 4 * cnt (pF e enc thr fv ℓ) l := by omega
        have hNc : Nz ℓ ≤ 3 * cnt (pF e enc thr fv ℓ) l := hbad c hc _ hb'
        have hSc : Sc Nz thr (ℓ : ℕ) ≤ t := (cap e thr o c le_rfl (by omega)).trans hcard
        have := Finset.single_le_sum (f := fun j : Fin K =>
          (if Sc Nz thr j ≤ t then 12 * ((j : ℝ) + 2) * (Nz j : ℝ) ^ 2 else 0) *
          (if Nz j ≤ 3 * cnt (pF e enc thr fv j) l then (1 : ℝ) else 0))
          (fun j _ => mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> norm_num))
          (Finset.mem_univ ℓ)
        rw [if_pos hSc, if_pos hNc, mul_one] at this
        exact this
      · rw [if_neg hb]; exact hS0
    linarith

theorem expY_le
    (henc : ∀ ℓ r, ((enc (ℓ, r) : ℕ) : ℝ) + 1 ≤ 3 * ((ℓ : ℝ) + 1) * ((r : ℝ) + 1) ^ 2)
    (hfR : ∀ j u, fv j u ≤ R) (M3 : ℝ) (hM3 : 0 ≤ M3)
    (hf3 : ∀ j u, 1 ≤ u → u ≤ Nz j → (fv j u : ℝ) ^ 3 * ((u : ℝ) / Nz j) ≤ M3)
    (ht1 : ∀ j : Fin K, (3 / 4 : ℝ) ^ R * (6 * ((j : ℝ) + 1) * (Nz j : ℝ) ^ 2 + ((K * R + n : ℕ) : ℝ)) ≤ 1)
    (ht2 : ∀ j : Fin K, (1 - 1 / (Nz j : ℝ)) ^ R * ((K * R + n : ℕ) : ℝ) ≤ 1)
    (hmono : ∀ c (hc : c + 1 < K), Nz ⟨c + 1, hc⟩ ≤ Nz ⟨c, by omega⟩)
    (hbad : ∀ c (hc : c + 1 < K) k, 3 * Nz ⟨c + 1, hc⟩ < 4 * k → Nz ⟨c, by omega⟩ ≤ 3 * k)
    (m : ℕ) (hK : 1 ≤ K) (hSm : m ≤ Sc Nz thr (K - 1))
    (θ : Fin K → ℝ) (wv : Fin K → ℕ → ℝ) (hw : ∀ j v, 0 ≤ wv j v) (hθ : ∀ j, 0 ≤ θ j)
    (hstep : ∀ j u, thr j < u → u ≤ Nz j →
      (1 - (((Nz j - u : ℕ) : ℝ) / Nz j) ^ fv j u) / (1 + wv j u) +
        (((Nz j - u : ℕ) : ℝ) / Nz j) ^ fv j u * (1 + θ j) ≤ 1)
    (δ : ℝ) (hδ : ∀ j : Fin K, (1 - 1 / (Nz j : ℝ)) ^ R ≤ δ)
    (t : ℕ) (htm : t < m) :
    (Sch e enc thr fv).expY t ≤ (3 * M3 * (cntS Nz thr t : ℝ) + 96 * ((cntS Nz thr t : ℝ) + 1) + 1) +
      ∑ j : Fin K, (if Sc Nz thr j ≤ t then 12 * ((j : ℝ) + 2) * (Nz j : ℝ) ^ 2 else 0) *
        (Mf thr wv j (Nz j) / (1 + θ j) ^ (Nz j / 3)) +
      ((K * R + n : ℕ) : ℝ) * (t * δ) := by
  rw [expY_eq]
  change ev (PP e enc) t (fun l => ∑ h, ((PP e enc) h).toReal *
    (((sel e enc thr fv (occS e enc thr fv l) h : ℕ) : ℝ) + 1)) [] ≤ _
  have h1 := ev_mono_supp (PP e enc) t (fun l => ∑ h, ((PP e enc) h).toReal *
    (((sel e enc thr fv (occS e enc thr fv l) h : ℕ) : ℝ) + 1)) (Wb e enc thr fv M3 t) [] (fun x hx hs => by
    rw [List.nil_append]
    exact cost_le_Wb e enc thr fv henc hfR M3 hM3 hf3 ht1 ht2 hmono hbad m hK hSm t htm x hx hs)
  refine h1.trans ?_
  unfold Wb
  rw [ev_add, ev_add, ev_const, ev_sum, ev_smul]
  have hB : (0 : ℝ) ≤ ((K * R + n : ℕ) : ℝ) := Nat.cast_nonneg _
  -- failure terms
  have hF : ∀ j : Fin K, ev (PP e enc) t (fun x =>
      (if Sc Nz thr j ≤ t then 12 * ((j : ℝ) + 2) * (Nz j : ℝ) ^ 2 else 0) *
        (if Nz j ≤ 3 * cnt (pF e enc thr fv j) x then (1 : ℝ) else 0)) [] ≤
      (if Sc Nz thr j ≤ t then 12 * ((j : ℝ) + 2) * (Nz j : ℝ) ^ 2 else 0) *
        (Mf thr wv j (Nz j) / (1 + θ j) ^ (Nz j / 3)) := by
    intro j
    rw [ev_smul]
    apply mul_le_mul_of_nonneg_left _ (by split_ifs <;> positivity)
    have hθ1 : 1 ≤ 1 + θ j := by linarith [hθ j]
    have hc0 : 0 < (1 + θ j) ^ (Nz j / 3) := by positivity
    refine (ev_markov (PP e enc) t [] (fun x => Nz j ≤ 3 * cnt (pF e enc thr fv j) x)
      (Zf e enc thr fv θ wv j) _ hc0 ?_ ?_).trans ?_
    · intro x
      exact mul_nonneg (pow_nonneg (by linarith) _) (by linarith [Mf_one_le thr wv hw j (uu e j (occS e enc thr fv x))])
    · intro x hx
      unfold Zf
      have h1 : (1 + θ j) ^ (Nz j / 3) ≤ (1 + θ j) ^ cnt (pF e enc thr fv j) x :=
        pow_le_pow_right₀ hθ1 (by omega)
      have h2 := Mf_one_le thr wv hw j (uu e j (occS e enc thr fv x))
      nlinarith
    · apply div_le_div_of_nonneg_right _ hc0.le
      refine (ev_supermart (PP e enc) (Zf e enc thr fv θ wv j)
        (Zf_step e enc thr fv θ wv hfR hw hθ hstep j) t []).trans (le_of_eq ?_)
      simp [Zf, uu, kk, Tset, occS_nil]
  -- enumeration term
  have hEn : ev (PP e enc) t (fun x => if 1 ≤ cnt (pE e enc thr fv) x then (1 : ℝ) else 0) [] ≤ t * δ := by
    refine (ev_mono (PP e enc) t _ (fun x => (cnt (pE e enc thr fv) x : ℝ)) [] fun x => ?_).trans ?_
    · split_ifs with h
      · exact_mod_cast h
      · exact Nat.cast_nonneg _
    rw [ev_cnt, cnt_nil, Nat.cast_zero, zero_add]
    have : ∀ s ∈ range t, ev (PP e enc) s (fun x => ∑ h, ((PP e enc) h).toReal *
        (if pE e enc thr fv x h then (1 : ℝ) else 0)) [] ≤ δ := by
      intro s hst
      rw [Finset.mem_range] at hst
      refine (ev_mono_supp (PP e enc) s _ (fun _ => δ) [] fun x hx _ => ?_).trans (le_of_eq (ev_const _ _ _ _))
      rw [List.nil_append]
      have hcard : (occS e enc thr fv x).card < m := by
        have := card_occS e enc thr fv x; omega
      have hc := cur_lt e thr m hK hSm _ hcard
      exact (enum_prob e enc thr fv x hc).trans (hδ _)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin K))) => hF j
  have := mul_le_mul_of_nonneg_left hEn hB
  linarith

end Ela
end OpenAddr

end

-- ===== E8 =====
section
set_option autoImplicit false
open Finset
namespace OpenAddr
namespace Ela

/-- probe limit at a level of size `N` with `u` free slots -/
noncomputable def fvN (N u : ℕ) : ℕ := ⌈(1024 : ℝ) * cb N / cb u⌉₊

lemma cb_natpos (u : ℕ) (hu : 1 ≤ u) : 1 ≤ cb (u : ℝ) := one_le_cb _ (by exact_mod_cast hu)

lemma cb_le_self (x : ℝ) (hx : 1 ≤ x) : cb x ≤ x := by
  have h1 := one_le_cb x hx
  have h3 := cb_pow3 x (by linarith)
  nlinarith [mul_le_mul h1 h1 (by norm_num) (by linarith)]

lemma fvN_ge (N u : ℕ) : (1024 : ℝ) * cb N / cb u ≤ fvN N u := Nat.le_ceil _

lemma fvN_le (N u : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) : (fvN N u : ℝ) ≤ 2 * ((1024 : ℝ) * cb N / cb u) := by
  have hcu := cb_natpos u hu
  have hcN : cb (u : ℝ) ≤ cb (N : ℝ) := cb_mono _ _ (by positivity) (by exact_mod_cast huN)
  have hz : 1 ≤ (1024 : ℝ) * cb N / cb u := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1024 : ℝ) * cb N / cb u by linarith)
  unfold fvN; linarith

lemma fvN_le_R (N u : ℕ) (hN : 1 ≤ N) (R : ℕ) (hR : 1025 * N ≤ R) : fvN N u ≤ R := by
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · subst h0; simp [fvN, cb]
  · have hcu := cb_natpos u h0
    have hcN := cb_le_self (N : ℝ) (by exact_mod_cast hN)
    have h1 : (1024 : ℝ) * cb N / cb u ≤ 1024 * N := by
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ cb N := cb_nonneg _ (by positivity)
      nlinarith
    have : (fvN N u : ℝ) ≤ 1024 * N + 1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1024 : ℝ) * cb N / cb u from
        div_nonneg (mul_nonneg (by norm_num) (cb_nonneg _ (by positivity))) (by linarith))
      unfold fvN; linarith
    have : (fvN N u : ℝ) ≤ R := by
      have : (1025 * N : ℝ) ≤ R := by exact_mod_cast hR
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact_mod_cast this

lemma f3_num (N u : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) :
    (fvN N u : ℝ) ^ 3 * ((u : ℝ) / N) ≤ 8 * 1024 ^ 3 := by
  have hcu := cb_natpos u hu
  have hN1 : 1 ≤ N := le_trans hu huN
  have hcN1 := cb_natpos N hN1
  have h1 := fvN_le N u hu huN
  have h0 : (0 : ℝ) ≤ fvN N u := Nat.cast_nonneg _
  have hu3 := cb_pow3 (u : ℝ) (by positivity)
  have hN3 := cb_pow3 (N : ℝ) (by positivity)
  have h2 : (fvN N u : ℝ) ^ 3 ≤ (2 * ((1024 : ℝ) * cb N / cb u)) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  calc (fvN N u : ℝ) ^ 3 * ((u : ℝ) / N) ≤ (2 * ((1024 : ℝ) * cb N / cb u)) ^ 3 * ((u : ℝ) / N) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 8 * 1024 ^ 3 := by
        rw [show (u : ℝ) / N = cb (u : ℝ) ^ 3 / cb (N : ℝ) ^ 3 by rw [hu3, hN3]]
        have : cb (u : ℝ) ≠ 0 := by linarith
        have : cb (N : ℝ) ≠ 0 := by linarith
        field_simp; ring

/-- one step of the supermartingale is a contraction -/
lemma hstep_num (N u : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) :
    (1 - (((N - u : ℕ) : ℝ) / N) ^ fvN N u) / (1 + 1 / (2 * cb (u : ℝ) ^ 2)) +
      (((N - u : ℕ) : ℝ) / N) ^ fvN N u * (1 + 1024 / (4 * cb (N : ℝ) ^ 2)) ≤ 1 := by
  have hN1 : 1 ≤ N := le_trans hu huN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hcu := cb_natpos u hu
  have hcN := cb_natpos N hN1
  have hu3 := cb_pow3 (u : ℝ) (by positivity)
  have hN3 := cb_pow3 (N : ℝ) (by positivity)
  set ρ := (((N - u : ℕ) : ℝ) / N) with hρ
  set f := fvN N u
  set w := 1 / (2 * cb (u : ℝ) ^ 2) with hw
  set θ := (1024 : ℝ) / (4 * cb (N : ℝ) ^ 2) with hθ
  have h1ρ : 1 - ρ = (u : ℝ) / N := by rw [hρ, Nat.cast_sub huN]; field_simp; ring
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    have : (0 : ℝ) ≤ (u : ℝ) / N := by positivity
    linarith
  set P := ρ ^ f with hP
  set x := (f : ℝ) * ((u : ℝ) / N) with hx
  have hPx : P * (1 + x) ≤ 1 := by
    have := pow_mul_one_add_le ρ hρ0 hρ1 f
    rw [h1ρ] at this; rw [hP, hx]; exact this
  have hP0 : 0 ≤ P := pow_nonneg hρ0 f
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 / 2 := by
    rw [hw, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hθ0 : 0 ≤ θ := by positivity
  -- x ≥ 1024 cb(u)^2 / cb(N)^2
  have hfz := fvN_ge N u
  have hxw : 1024 / (2 * cb (N : ℝ) ^ 2) ≤ w * x := by
    rw [hw, hx]
    have hfx : (1024 : ℝ) * cb N / cb u * ((u : ℝ) / N) ≤ (f : ℝ) * ((u : ℝ) / N) :=
      mul_le_mul_of_nonneg_right hfz (by positivity)
    have : (1024 : ℝ) * cb N / cb u * ((u : ℝ) / N) = 1024 * cb (u : ℝ) ^ 2 / cb (N : ℝ) ^ 2 := by
      rw [show (u : ℝ) / N = cb (u : ℝ) ^ 3 / cb (N : ℝ) ^ 3 by rw [hu3, hN3]]
      have : cb (u : ℝ) ≠ 0 := by linarith
      have : cb (N : ℝ) ≠ 0 := by linarith
      field_simp
    rw [this] at hfx
    have hpos : 0 < 1 / (2 * cb (u : ℝ) ^ 2) := by positivity
    calc 1024 / (2 * cb (N : ℝ) ^ 2) = 1 / (2 * cb (u : ℝ) ^ 2) * (1024 * cb (u : ℝ) ^ 2 / cb (N : ℝ) ^ 2) := by
          have : cb (u : ℝ) ≠ 0 := by linarith
          have : cb (N : ℝ) ≠ 0 := by linarith
          field_simp
      _ ≤ 1 / (2 * cb (u : ℝ) ^ 2) * ((f : ℝ) * ((u : ℝ) / N)) := mul_le_mul_of_nonneg_left hfx hpos.le
  have hθw : θ * (1 + w) ≤ w * x := by
    have : θ * (1 + w) ≤ θ * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) hθ0
    have : θ * (3 / 2) ≤ 1024 / (2 * cb (N : ℝ) ^ 2) := by
      rw [hθ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  -- conclude
  rw [div_add' _ _ _ (by linarith), div_le_one (by linarith)]
  have hx0 : 0 ≤ x := by positivity
  have key : P * ((1 + θ) * (1 + w) - 1) ≤ w := by
    have e1 : (1 + θ) * (1 + w) - 1 ≤ w * (1 + x) := by nlinarith
    have e2 : 0 ≤ (1 + θ) * (1 + w) - 1 := by nlinarith
    calc P * ((1 + θ) * (1 + w) - 1) ≤ P * (w * (1 + x)) := mul_le_mul_of_nonneg_left e1 hP0
      _ = w * (P * (1 + x)) := by ring
      _ ≤ w * 1 := mul_le_mul_of_nonneg_left hPx hw0.le
      _ = w := mul_one w
  nlinarith

end Ela
end OpenAddr

end

-- ===== E11 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela

lemma prod_le_exp (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∏ v ∈ s, (1 + w v) ≤ Real.exp (∑ v ∈ s, w v) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod (fun v _ => by linarith [hw v])
  intro v _; linarith [Real.add_one_le_exp (w v)]

lemma eps_num (N T : ℕ) (hN : 10 ^ 6 ≤ N) :
    (∏ v ∈ Ioc T N, (1 + 1 / (2 * cb (v : ℝ) ^ 2))) / (1 + 1024 / (4 * cb (N : ℝ) ^ 2)) ^ (N / 3) ≤
      1 / (N : ℝ) ^ 4 := by
  set y := cb (N : ℝ) with hy
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hy3 : y ^ 3 = N := cb_pow3 _ hN0
  have hy0 : 0 ≤ y := cb_nonneg _ hN0
  have hy100 : 100 ≤ y := by
    by_contra h; push Not at h
    have : y ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hy0 (by norm_num)
    have : (10 ^ 6 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  -- numerator
  have hP : ∏ v ∈ Ioc T N, (1 + 1 / (2 * cb (v : ℝ) ^ 2)) ≤ Real.exp (3 / 2 * y) := by
    refine (prod_le_exp _ (fun v => 1 / (2 * cb (v : ℝ) ^ 2)) (fun v => by positivity)).trans ?_
    apply Real.exp_le_exp.mpr
    have h1 : ∑ v ∈ Ioc T N, 1 / (2 * cb (v : ℝ) ^ 2) ≤ ∑ v ∈ Ioc 0 N, 1 / (2 * cb (v : ℝ) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv; rw [Finset.mem_Ioc] at hv ⊢; omega
      · intro v _ _; positivity
    have h2 : ∑ v ∈ Ioc 0 N, 1 / (2 * cb (v : ℝ) ^ 2) = (1 / 2) * ∑ v ∈ Ioc 0 N, 1 / cb (v : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; congr 1; funext v; field_simp
    have h3 := sum_inv_cb_sq N
    rw [← hy] at h3
    linarith
  -- denominator
  set θ : ℝ := 1024 / (4 * y ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; nlinarith
  have hlog : θ / 2 ≤ Real.log (1 + θ) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + θ by linarith)
    have h2 : θ / 2 ≤ 1 - (1 + θ)⁻¹ := by
      rw [show 1 - (1 + θ)⁻¹ = θ / (1 + θ) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith
  set k := N / 3 with hk
  have hk3 : (N : ℝ) ≤ 3 * k + 3 := by
    have : N ≤ 3 * k + 3 := by omega
    exact_mod_cast this
  have hA : Real.exp (k * (θ / 2)) ≤ (1 + θ) ^ k := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_nonneg _)
    calc Real.exp (θ / 2) ≤ Real.exp (Real.log (1 + θ)) := Real.exp_le_exp.mpr hlog
      _ = 1 + θ := Real.exp_log (by linarith)
  have hkθ : 42 * y - 43 ≤ k * (θ / 2) := by
    have e1 : (k : ℝ) * (θ / 2) = 128 * k / y ^ 2 := by rw [hθ]; field_simp; ring
    rw [e1, le_div_iff₀ (by positivity)]
    have : (y ^ 3 - 3) / 3 ≤ (k : ℝ) := by rw [hy3]; linarith
    nlinarith
  -- combine
  have hApos : 0 < (1 + θ) ^ k := by positivity
  rw [div_le_iff₀ hApos]
  have hfin : Real.exp (3 / 2 * y) * (N : ℝ) ^ 4 ≤ Real.exp (k * (θ / 2)) := by
    have hN4 : (N : ℝ) ^ 4 = y ^ 12 := by rw [← hy3]; ring
    rw [hN4]
    have hfac := Real.pow_div_factorial_le_exp (40 * y) (by positivity) 13
    have hfact : ((Nat.factorial 13 : ℕ) : ℝ) = 6227020800 := by norm_num [Nat.factorial]
    rw [hfact] at hfac
    have hy12 : y ^ 12 ≤ (40 * y) ^ 13 / 6227020800 := by
      rw [le_div_iff₀ (by norm_num), mul_pow]
      have : 0 ≤ y ^ 12 := by positivity
      have : y ^ 13 = y ^ 12 * y := by ring
      nlinarith
    have hexp : Real.exp (3 / 2 * y) * Real.exp (40 * y) ≤ Real.exp (k * (θ / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    calc Real.exp (3 / 2 * y) * y ^ 12 ≤ Real.exp (3 / 2 * y) * Real.exp (40 * y) :=
          mul_le_mul_of_nonneg_left (hy12.trans hfac) (Real.exp_nonneg _)
      _ ≤ _ := hexp
  have hN4pos : 0 < (N : ℝ) ^ 4 := by
    have h6 : (10 ^ 6 : ℝ) ≤ N := by exact_mod_cast hN
    have : (0 : ℝ) < N := by linarith
    positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hN4pos, one_mul]
  calc (∏ v ∈ Ioc T N, (1 + 1 / (2 * cb (v : ℝ) ^ 2))) * (N : ℝ) ^ 4
      ≤ Real.exp (3 / 2 * y) * (N : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hP hN4pos.le
    _ ≤ Real.exp (k * (θ / 2)) := hfin
    _ ≤ (1 + θ) ^ k := hA
    _ = _ := by rw [hθ]

end Ela
end OpenAddr

end

-- ===== E12 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela

/-- level sizes -/
def gz (n i : ℕ) : ℕ := n / 2 ^ i - n / 2 ^ (i + 1)

lemma div_succ (n i : ℕ) : n / 2 ^ (i + 1) = n / 2 ^ i / 2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

lemma tele (n c : ℕ) : ∑ i ∈ range c, gz n i + n / 2 ^ c = n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have h1 := div_succ n c
    have h2 : n / 2 ^ c / 2 ≤ n / 2 ^ c := Nat.div_le_self _ _
    unfold gz at ih ⊢
    omega

lemma gz_le (n i : ℕ) : gz n i ≤ n := by
  unfold gz; exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)

lemma big_div (n a i : ℕ) (hi : i ≤ a + 2) (hn : 2 ^ (a + 64) ≤ n) : 2 ^ 62 ≤ n / 2 ^ i := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  calc 2 ^ 62 * 2 ^ i ≤ 2 ^ 62 * 2 ^ (a + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)
    _ = 2 ^ (a + 64) := by rw [← pow_add]; ring_nf
    _ ≤ n := hn

lemma gz_ge (n a i : ℕ) (hi : i ≤ a + 2) (hn : 2 ^ (a + 64) ≤ n) : 2 ^ 61 ≤ gz n i := by
  have h := big_div n a i hi hn
  unfold gz; rw [div_succ]; omega

lemma gz_mono (n i : ℕ) : gz n (i + 1) ≤ gz n i := by
  unfold gz; rw [div_succ n (i + 1), div_succ n i]; omega

lemma gz_bad (n a i k : ℕ) (hi : i ≤ a + 2) (hn : 2 ^ (a + 64) ≤ n) (h : 3 * gz n (i + 1) < 4 * k) :
    gz n i ≤ 3 * k := by
  have hb := big_div n a i hi hn
  unfold gz at h ⊢; rw [div_succ n (i + 1), div_succ n i] at h; rw [div_succ n i]; omega

lemma gz_x (n i : ℕ) : n / 2 ^ i ≤ 2 * gz n i := by
  unfold gz; rw [div_succ]; omega

lemma n_le_gz (n a i : ℕ) (hi : i ≤ a + 2) (hn : 2 ^ (a + 64) ≤ n) : n ≤ 2 ^ (i + 2) * gz n i := by
  have hb := big_div n a i hi hn
  have h1 : n < 2 ^ i * (n / 2 ^ i + 1) := Nat.lt_mul_div_succ n (by positivity)
  have h2 : n / 2 ^ i + 1 ≤ 4 * gz n i := by unfold gz; rw [div_succ]; omega
  calc n ≤ 2 ^ i * (n / 2 ^ i + 1) := h1.le
    _ ≤ 2 ^ i * (4 * gz n i) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (i + 2) * gz n i := by rw [pow_add]; ring

lemma sum_div_le' {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp
  rw [Nat.le_div_iff_mul_le h, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _

lemma geom_div (n c : ℕ) : ∑ i ∈ range c, n / 2 ^ i + 2 * (n / 2 ^ c) ≤ 2 * n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, div_succ]
    have := Nat.mul_div_le (n / 2 ^ c) 2
    omega

lemma geom2 (c : ℕ) : ∑ i ∈ range c, 2 ^ i + 1 = 2 ^ c := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma pow4_le (n : ℕ) (hn : 64 ≤ n) : 32 * n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have h1 : 64 * (k + 1) ≤ 65 * k := by omega
      have h2 : (64 * (k + 1)) ^ 4 ≤ (65 * k) ^ 4 := Nat.pow_le_pow_left h1 4
      have h3 : 65 ^ 4 ≤ 2 * 64 ^ 4 := by norm_num
      rw [mul_pow, mul_pow] at h2
      nlinarith [Nat.zero_le (k ^ 4), Nat.zero_le ((k + 1) ^ 4)]
    omega

lemma sum_fin_filter {K : ℕ} (g : ℕ → ℕ) (c : ℕ) (hc : c ≤ K) :
    ∑ i ∈ univ.filter (fun i : Fin K => (i : ℕ) < c), g i = ∑ i ∈ range c, g i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < c then g i else 0), ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

lemma Sc_eq (n a c : ℕ) (hc : c ≤ a + 3) :
    Sc (K := a + 3) (fun i => gz n i) (fun i => gz n i / 2 ^ (a + 1)) c =
      ∑ i ∈ range c, (gz n i - gz n i / 2 ^ (a + 1)) := by
  unfold Sc
  exact sum_fin_filter (K := a + 3) (fun i => gz n i - gz n i / 2 ^ (a + 1)) c hc

lemma Sc_ge (n a c : ℕ) (hc : c ≤ a + 3) :
    n - n / 2 ^ c - n / 2 ^ (a + 1) ≤
      Sc (K := a + 3) (fun i => gz n i) (fun i => gz n i / 2 ^ (a + 1)) c := by
  rw [Sc_eq n a c hc]
  have h4 : ∑ i ∈ range c, (gz n i - gz n i / 2 ^ (a + 1)) =
      ∑ i ∈ range c, gz n i - ∑ i ∈ range c, gz n i / 2 ^ (a + 1) :=
    Finset.sum_tsub_distrib _ (fun i _ => Nat.div_le_self _ _)
  have h1 := tele n c
  have h2 := sum_div_le' (range c) (fun i => gz n i) (2 ^ (a + 1))
  have h3 : (∑ i ∈ range c, gz n i) / 2 ^ (a + 1) ≤ n / 2 ^ (a + 1) :=
    Nat.div_le_div_right (Nat.le.intro h1)
  generalize n / 2 ^ c = x at *
  generalize n / 2 ^ (a + 1) = y at *
  generalize (∑ i ∈ range c, gz n i) / 2 ^ (a + 1) = z at *
  omega

lemma Sm (n a : ℕ) :
    n - n / 2 ^ a ≤ Sc (K := a + 3) (fun i => gz n i) (fun i => gz n i / 2 ^ (a + 1)) (a + 3 - 1) := by
  have h := Sc_ge n a (a + 2) (by omega)
  rw [show a + 3 - 1 = a + 2 by omega]
  have e1 := div_succ n a
  have e2 : n / 2 ^ (a + 2) = n / 2 ^ (a + 1) / 2 := div_succ n (a + 1)
  have : n / 2 ^ a ≤ n := Nat.div_le_self _ _
  generalize n / 2 ^ (a + 2) = x at *
  generalize n / 2 ^ (a + 1) = y at *
  generalize n / 2 ^ a = z at *
  omega

lemma win (m s : ℕ) : ((range m).filter (fun t => s ≤ t)).card ≤ m - s := by
  have : (range m).filter (fun t => s ≤ t) ⊆ Ico s m := by
    intro t ht; rw [Finset.mem_filter, Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
  exact (Finset.card_le_card this).trans (by rw [Nat.card_Ico])

lemma win_gz (n a j : ℕ) (hj : j ≤ a + 2) :
    (n - n / 2 ^ a) - Sc (K := a + 3) (fun i => gz n i) (fun i => gz n i / 2 ^ (a + 1)) j ≤ 4 * gz n j := by
  rcases Nat.lt_or_ge j (a + 2) with hj' | hj'
  swap
  · have := Sm n a
    rw [show a + 3 - 1 = j by omega] at this
    omega
  have h := Sc_ge n a j (by omega)
  have h1 := gz_x n j
  have h2 : n / 2 ^ (a + 1) ≤ n / 2 ^ j := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
  have h4 : n - n / 2 ^ a ≤ n := Nat.sub_le _ _
  have h3 : n / 2 ^ j ≤ n := Nat.div_le_self _ _
  generalize n / 2 ^ j = x at *
  generalize n / 2 ^ (a + 1) = y at *
  omega

lemma lin_pow (a : ℕ) : a + 2 ≤ 2 ^ (a + 1) := by
  induction a with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

lemma cntS_sum (n a m : ℕ) (hm : m ≤ n) :
    ∑ t ∈ range m, cntS (K := a + 3) (fun i => gz n i) (fun i => gz n i / 2 ^ (a + 1)) t ≤ 3 * n := by
  unfold cntS
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hb : ∀ i ∈ range (a + 3 - 1), ∑ t ∈ range m,
      (if Sc (K := a + 3) (fun i => gz n i) (fun i => gz n i / 2 ^ (a + 1)) i ≤ t then 1 else 0) ≤
      n / 2 ^ i + n / 2 ^ (a + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← Finset.card_filter]
    refine (win m _).trans ?_
    have := Sc_ge n a i (by omega)
    have : n / 2 ^ i ≤ n := Nat.div_le_self _ _
    generalize n / 2 ^ i = x at *
    generalize n / 2 ^ (a + 1) = y at *
    omega
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h1 := geom_div n (a + 3 - 1)
  have h2 : (a + 3 - 1) * (n / 2 ^ (a + 1)) ≤ n := by
    have : a + 2 ≤ 2 ^ (a + 1) := lin_pow a
    calc (a + 3 - 1) * (n / 2 ^ (a + 1)) ≤ 2 ^ (a + 1) * (n / 2 ^ (a + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := Nat.mul_div_le n _
  omega

end Ela
end OpenAddr

end

-- ===== E6 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela

/-! ### The probe layout: rank of the key `(ℓ+1)(r+1)^2` -/

section layout
variable (K R : ℕ)

def keyL (p : Fin K × Fin R) : ℕ := (((p.1 : ℕ) + 1) * ((p.2 : ℕ) + 1) ^ 2) * K + p.1

lemma keyL_inj : Function.Injective (keyL K R) := by
  intro p q h
  unfold keyL at h
  have hp := p.1.2; have hq := q.1.2
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % K) h
    simp only [Nat.mul_add_mod_of_lt hp, Nat.mul_add_mod_of_lt hq] at this
    simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] using this
  rw [h1] at h
  have hK : 0 < K := by omega
  have h2 := Nat.eq_of_mul_eq_mul_right hK (Nat.add_right_cancel h)
  have h3 : ((p.2 : ℕ) + 1) ^ 2 = ((q.2 : ℕ) + 1) ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega) h2
  have h4 : (p.2 : ℕ) + 1 = (q.2 : ℕ) + 1 := by
    have := (Nat.pow_left_injective (n := 2) (by norm_num)) h3
    exact this
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))

noncomputable def rk (p : Fin K × Fin R) : ℕ := (univ.filter fun q => keyL K R q < keyL K R p).card

lemma rk_lt_of (p q : Fin K × Fin R) (h : keyL K R p < keyL K R q) : rk K R p < rk K R q := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
  · have : p ∈ univ.filter fun x => keyL K R x < keyL K R q := by simp [h]
    have := hsub this
    simp at this

lemma rk_inj : Function.Injective (rk K R) := by
  intro p q h
  by_contra hne
  have hk : keyL K R p ≠ keyL K R q := fun hh => hne (keyL_inj K R hh)
  rcases Nat.lt_or_gt_of_ne hk with h1 | h1
  · have := rk_lt_of K R p q h1; omega
  · have := rk_lt_of K R q p h1; omega

lemma rk_lt (p : Fin K × Fin R) : rk K R p < K * R := by
  unfold rk
  have : (univ.filter fun q => keyL K R q < keyL K R p) ⊆ univ.erase p := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]; rintro rfl; exact lt_irrefl _ hx
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at h2
  have : 0 < K * R := Nat.mul_pos (by have := p.1.2; omega) (by have := p.2.2; omega)
  omega

noncomputable def encL : Fin K × Fin R ≃ Fin (K * R) :=
  Equiv.ofBijective (fun p => ⟨rk K R p, rk_lt K R p⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h => rk_inj K R (by simpa using congrArg Fin.val h), by simp⟩)

lemma sum_inv_sq (R : ℕ) : ∑ r ∈ range R, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
  have key : ∀ R : ℕ, 1 ≤ R → ∑ r ∈ range R, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 + 1 / (R : ℝ) ≤ 2 := by
    intro R hR
    induction R with
    | zero => omega
    | succ R ih =>
      rcases Nat.eq_zero_or_pos R with h0 | h0
      · subst h0; norm_num
      · have := ih h0
        rw [Finset.sum_range_succ]
        have hR' : (0 : ℝ) < R := by exact_mod_cast h0
        have : (1 : ℝ) / ((R : ℝ) + 1) ^ 2 + 1 / ((R + 1 : ℕ) : ℝ) ≤ 1 / R := by
          push_cast
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hR']
          nlinarith
        linarith
  rcases Nat.eq_zero_or_pos R with h0 | h0
  · subst h0; simp
  · have := key R h0
    have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
    linarith

lemma card_le_w (w : ℕ) :
    ((univ.filter fun q : Fin K × Fin R => ((q.1 : ℕ) + 1) * ((q.2 : ℕ) + 1) ^ 2 ≤ w).card : ℝ) ≤ 2 * w := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  push_cast
  have h1 : ∀ r : Fin R, (∑ ℓ : Fin K, if ((ℓ : ℕ) + 1) * ((r : ℕ) + 1) ^ 2 ≤ w then (1 : ℝ) else 0) ≤
      (w : ℝ) * (1 / ((r : ℝ) + 1) ^ 2) := by
    intro r
    set s := ((r : ℕ) + 1) ^ 2 with hs
    have hs0 : 0 < s := by positivity
    rw [Finset.sum_boole]
    have hsub : ((univ.filter fun ℓ : Fin K => ((ℓ : ℕ) + 1) * s ≤ w).map Fin.valEmbedding) ⊆ range (w / s) := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply] at hx
      obtain ⟨ℓ, hℓ, rfl⟩ := hx
      rw [Finset.mem_range]
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hs0).mpr hℓ)
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_range] at this
    have h2 : ((w / s : ℕ) : ℝ) ≤ (w : ℝ) / s := Nat.cast_div_le
    have h3 : ((univ.filter fun ℓ : Fin K => ((ℓ : ℕ) + 1) * s ≤ w).card : ℝ) ≤ (w : ℝ) / s :=
      (by exact_mod_cast this : ((univ.filter fun ℓ : Fin K => ((ℓ : ℕ) + 1) * s ≤ w).card : ℝ) ≤ (w / s : ℕ)).trans h2
    rw [hs] at h3; push_cast at h3
    rw [mul_one_div]; exact h3
  refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
  rw [← Finset.mul_sum]
  have : ∑ r : Fin R, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun r => (1 : ℝ) / ((r : ℝ) + 1) ^ 2) R]
    exact sum_inv_sq R
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  nlinarith

lemma encL_bound (p : Fin K × Fin R) :
    ((encL K R p : ℕ) : ℝ) + 1 ≤ 3 * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ 2 := by
  have h1 : (encL K R p : ℕ) = rk K R p := rfl
  rw [h1]
  set w := ((p.1 : ℕ) + 1) * ((p.2 : ℕ) + 1) ^ 2 with hw
  have hsub : (univ.filter fun q => keyL K R q < keyL K R p) ⊆
      univ.filter fun q : Fin K × Fin R => ((q.1 : ℕ) + 1) * ((q.2 : ℕ) + 1) ^ 2 ≤ w := by
    intro q hq
    have hq' : keyL K R q < keyL K R p := (Finset.mem_filter.mp hq).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold keyL at hq'
    by_contra hc
    push Not at hc
    have hq1 := q.1.2
    have h5 : (w + 1) * K ≤ (((q.1 : ℕ) + 1) * ((q.2 : ℕ) + 1) ^ 2) * K := Nat.mul_le_mul_right K hc
    have hp1 := p.1.2
    rw [add_mul, one_mul] at h5
    have : w * K = ((p.1 : ℕ) + 1) * ((p.2 : ℕ) + 1) ^ 2 * K := by rw [hw]
    omega
  have h2 := card_le_w K R w
  have h3 : (rk K R p : ℝ) ≤ 2 * w := by
    unfold rk; exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ (_ : ℝ)).trans h2
  have hw1 : (1 : ℝ) ≤ w := by
    rw [hw]; push_cast
    have a1 : (0 : ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ (p.2 : ℕ) := Nat.cast_nonneg _
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  rw [hw] at h3 hw1; push_cast at h3 hw1
  nlinarith

end layout

end Ela
end OpenAddr

end

-- ===== E13 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela

lemma tailN (N n : ℕ) (hN : 1 ≤ N) (hNn : N ≤ n) : (1 - 1 / (N : ℝ)) ^ (n * n) ≤ (1 / 2) ^ n := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ 1 - 1 / (N : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hN'
  have h1 : 1 - 1 / (N : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  calc (1 - 1 / (N : ℝ)) ^ (n * n) ≤ (1 - 1 / (N : ℝ)) ^ (N * n) :=
        pow_le_pow_of_le_one h0 h1 (Nat.mul_le_mul_right _ hNn)
    _ = ((1 - 1 / (N : ℝ)) ^ N) ^ n := by rw [pow_mul]
    _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (pow_nonneg h0 _) (one_sub_inv_pow_le N hN) n

lemma tail34 (n : ℕ) (hn : 3 ≤ n) : (3 / 4 : ℝ) ^ (n * n) ≤ (1 / 2) ^ n := by
  calc (3 / 4 : ℝ) ^ (n * n) ≤ (3 / 4 : ℝ) ^ (3 * n) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right _ hn)
    _ = ((3 / 4 : ℝ) ^ 3) ^ n := by rw [pow_mul]
    _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n

lemma half_mul (X n : ℕ) (h : X ≤ 2 ^ n) : (1 / 2 : ℝ) ^ n * X ≤ 1 := by
  have h' : (X : ℝ) ≤ 2 ^ n := by exact_mod_cast h
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]; exact h'

lemma sum_pow_fin (k : ℕ) : ∑ j : Fin k, (2 : ℝ) ^ (j : ℕ) ≤ 2 ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ j)]
  have := geom2 k
  have h : ((∑ i ∈ range k, 2 ^ i : ℕ) : ℝ) + 1 = (2 : ℝ) ^ k := by exact_mod_cast this
  push_cast at h
  linarith

lemma sum_inv_gz (n a : ℕ) (hn : 2 ^ (a + 64) ≤ n) :
    ∑ j : Fin (a + 3), 1 / (gz n j : ℝ) ≤ 1 / 2 ^ 59 := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hnr : (2 : ℝ) ^ (a + 64) ≤ n := by exact_mod_cast hn
  have h1 : ∀ j : Fin (a + 3), 1 / (gz n j : ℝ) ≤ 4 * 2 ^ (j : ℕ) / n := by
    intro j
    have hg := gz_ge n a j (by omega) hn
    have hgr : (0 : ℝ) < gz n j := by
      have : 0 < gz n j := lt_of_lt_of_le (by positivity) hg
      exact_mod_cast this
    have hle := n_le_gz n a j (by omega) hn
    have hle' : (n : ℝ) ≤ 2 ^ ((j : ℕ) + 2) * gz n j := by exact_mod_cast hle
    rw [div_le_div_iff₀ hgr hn0, one_mul]
    rw [pow_add] at hle'; linarith
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have h2 := sum_pow_fin (a + 3)
  rw [div_le_div_iff₀ hn0 (by positivity), one_mul]
  calc (4 * ∑ j : Fin (a + 3), (2 : ℝ) ^ (j : ℕ)) * 2 ^ 59 ≤ 4 * 2 ^ (a + 3) * 2 ^ 59 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 2 ^ (a + 64) := by ring
    _ ≤ n := hnr

end Ela
end OpenAddr

end

-- ===== E14 =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset Classical
namespace OpenAddr
namespace Ela
open WCLB

lemma hBn_aux (n a : ℕ) (hn3 : a + 3 ≤ n) (hp4 : 32 * n ^ 4 ≤ 2 ^ n) :
    ((a + 3) * (n * n) + n) * n ≤ 2 ^ n := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ n := ⟨_, rfl⟩
  rw [← hP] at hp4 ⊢
  have h1 : (a + 3) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hn3
  have h2 : n ≤ n * (n * n) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h h)
  calc ((a + 3) * (n * n) + n) * n ≤ (2 * (n * (n * n))) * n := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * n ^ 4 := by ring
    _ ≤ P := by omega

lemma hX_aux (n a j N : ℕ) (hn3 : a + 3 ≤ n) (hj : j + 1 ≤ n) (hN : N ≤ n) (hp4 : 32 * n ^ 4 ≤ 2 ^ n) :
    6 * (j + 1) * N ^ 2 + ((a + 3) * (n * n) + n) ≤ 2 ^ n := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ n := ⟨_, rfl⟩
  rw [← hP] at hp4 ⊢
  have h1 : 6 * (j + 1) * N ^ 2 ≤ 6 * n * (n * n) := by
    have : N ^ 2 ≤ n * n := by rw [sq]; exact Nat.mul_le_mul hN hN
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) this
  have h2 : (a + 3) * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hn3
  have h3 : n * (n * n) ≤ n ^ 4 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [show n ^ 4 = n * (n * n) * n by ring]; exact Nat.le_mul_of_pos_right _ h
  have h4 : n ≤ n * (n * n) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h h)
  have h5 : 6 * n * (n * n) = 6 * (n * (n * n)) := by ring
  omega

section params
variable (n a : ℕ)

def NzP : Fin (a + 3) → ℕ := fun i => gz n i
def thrP : Fin (a + 3) → ℕ := fun i => gz n i / 2 ^ (a + 1)
noncomputable def fvP : Fin (a + 3) → ℕ → ℕ := fun j u => fvN (NzP n a j) u
noncomputable def θP : Fin (a + 3) → ℝ := fun j => 1024 / (4 * cb (NzP n a j : ℝ) ^ 2)
noncomputable def wvP : Fin (a + 3) → ℕ → ℝ := fun _ v => 1 / (2 * cb (v : ℝ) ^ 2)

variable [hF : Fact (2 ^ (a + 64) ≤ n)] [NeZero n]
include hF

lemma hn64 : a + 64 ≤ n := by
  have h2a : a + 64 < 2 ^ (a + 64) := Nat.lt_two_pow_self
  have := hF.out; omega

lemma n_big : 2 ^ 64 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hF.out

lemma NzP_ge (j : Fin (a + 3)) : 2 ^ 61 ≤ NzP n a j := gz_ge n a j (by omega) hF.out
lemma NzP_le (j : Fin (a + 3)) : NzP n a j ≤ n := gz_le n j

instance instNZ (ℓ : Fin (a + 3)) : NeZero (NzP n a ℓ) := ⟨by have := NzP_ge n a ℓ; omega⟩

lemma card_Sl : Fintype.card (Sl (a + 3) (NzP n a) (n / 2 ^ (a + 3))) = n := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  show ∑ i : Fin (a + 3), gz n i + n / 2 ^ (a + 3) = n
  rw [Fin.sum_univ_eq_sum_range (fun i => gz n i)]
  exact tele n (a + 3)

noncomputable def eP : Sl (a + 3) (NzP n a) (n / 2 ^ (a + 3)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (card_Sl n a)

noncomputable def SchP : Scheme n ((a + 3) * (n * n) + n) :=
  Sch (eP n a) (encL (a + 3) (n * n)) (thrP n a) (fvP n a)

lemma pow4P : 32 * n ^ 4 ≤ 2 ^ n := pow4_le n (by have := hn64 n a; omega)

lemma ht1P (j : Fin (a + 3)) : (3 / 4 : ℝ) ^ (n * n) *
    (6 * ((j : ℝ) + 1) * (NzP n a j : ℝ) ^ 2 + (((a + 3) * (n * n) + n : ℕ) : ℝ)) ≤ 1 := by
  have hX := hX_aux n a j (NzP n a j) (by have := hn64 n a; omega) (by have := hn64 n a; omega)
    (NzP_le n a j) (pow4P n a)
  have hcast : 6 * ((j : ℝ) + 1) * (NzP n a j : ℝ) ^ 2 + (((a + 3) * (n * n) + n : ℕ) : ℝ) =
      ((6 * ((j : ℕ) + 1) * NzP n a j ^ 2 + ((a + 3) * (n * n) + n) : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  exact (mul_le_mul_of_nonneg_right (tail34 n (by have := hn64 n a; omega)) (Nat.cast_nonneg _)).trans
    (half_mul _ n hX)

lemma hBP : (a + 3) * (n * n) + n ≤ 2 ^ n :=
  le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne n)))
    (hBn_aux n a (by have := hn64 n a; omega) (pow4P n a))

lemma ht2P (j : Fin (a + 3)) :
    (1 - 1 / (NzP n a j : ℝ)) ^ (n * n) * (((a + 3) * (n * n) + n : ℕ) : ℝ) ≤ 1 :=
  (mul_le_mul_of_nonneg_right (tailN (NzP n a j) n (by have := NzP_ge n a j; omega) (NzP_le n a j))
      (Nat.cast_nonneg _)).trans (half_mul _ n (hBP n a))

lemma hfRP (j : Fin (a + 3)) (u : ℕ) : fvP n a j u ≤ n * n :=
  fvN_le_R (NzP n a j) u (by have := NzP_ge n a j; omega) (n * n)
    (Nat.mul_le_mul (by have := n_big n a; omega) (NzP_le n a j))

lemma hstepP (j : Fin (a + 3)) (u : ℕ) (h1 : thrP n a j < u) (h2 : u ≤ NzP n a j) :
    (1 - (((NzP n a j - u : ℕ) : ℝ) / NzP n a j) ^ fvP n a j u) / (1 + wvP a j u) +
      (((NzP n a j - u : ℕ) : ℝ) / NzP n a j) ^ fvP n a j u * (1 + θP n a j) ≤ 1 :=
  hstep_num (NzP n a j) u (by omega) h2

lemma epsP (j : Fin (a + 3)) :
    Mf (thrP n a) (wvP a) j (NzP n a j) / (1 + θP n a j) ^ (NzP n a j / 3) ≤ 1 / (NzP n a j : ℝ) ^ 4 :=
  eps_num (NzP n a j) (thrP n a j) (by have := NzP_ge n a j; omega)

lemma expY_P (t : ℕ) (ht : t < numIns n a) :
    (SchP n a).expY t ≤ (3 * (8 * 1024 ^ 3) * (cntS (NzP n a) (thrP n a) t : ℝ) +
        96 * ((cntS (NzP n a) (thrP n a) t : ℝ) + 1) + 1) +
      ∑ j : Fin (a + 3), (if Sc (NzP n a) (thrP n a) j ≤ t then 12 * ((j : ℝ) + 2) * (NzP n a j : ℝ) ^ 2 else 0) *
        (Mf (thrP n a) (wvP a) j (NzP n a j) / (1 + θP n a j) ^ (NzP n a j / 3)) +
      (((a + 3) * (n * n) + n : ℕ) : ℝ) * (t * (1 / 2) ^ n) :=
  expY_le (eP n a) (encL (a + 3) (n * n)) (thrP n a) (fvP n a)
    (fun ℓ r => encL_bound (a + 3) (n * n) (ℓ, r)) (hfRP n a) (8 * 1024 ^ 3) (by positivity)
    (fun j u h1 h2 => f3_num (NzP n a j) u h1 h2) (ht1P n a) (ht2P n a) (fun c _ => gz_mono n c)
    (fun c hc k h => gz_bad n a c k (by omega) hF.out h) (numIns n a) (by omega) (Sm n a)
    (θP n a) (wvP a) (fun j v => by unfold wvP; positivity) (fun j => by unfold θP; positivity)
    (hstepP n a) ((1 / 2) ^ n)
    (fun j => tailN (NzP n a j) n (by have := NzP_ge n a j; omega) (NzP_le n a j)) t ht

lemma expY_B (t : ℕ) (ht : t < numIns n a) :
    (SchP n a).expY t ≤ (3 * (8 * 1024 ^ 3) + 96) * (cntS (NzP n a) (thrP n a) t : ℝ) + 98 +
      ∑ j : Fin (a + 3), (if Sc (NzP n a) (thrP n a) j ≤ t then 12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2 else 0) := by
  refine (expY_P n a t ht).trans ?_
  have hsum : ∑ j : Fin (a + 3), (if Sc (NzP n a) (thrP n a) j ≤ t then
      12 * ((j : ℝ) + 2) * (NzP n a j : ℝ) ^ 2 else 0) *
      (Mf (thrP n a) (wvP a) j (NzP n a j) / (1 + θP n a j) ^ (NzP n a j / 3)) ≤
      ∑ j : Fin (a + 3), (if Sc (NzP n a) (thrP n a) j ≤ t then 12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hS : Sc (NzP n a) (thrP n a) j ≤ t
    · rw [if_pos hS, if_pos hS]
      have hN : (0 : ℝ) < NzP n a j := by
        have : 0 < NzP n a j := by have := NzP_ge n a j; omega
        exact_mod_cast this
      calc 12 * ((j : ℝ) + 2) * (NzP n a j : ℝ) ^ 2 *
            (Mf (thrP n a) (wvP a) j (NzP n a j) / (1 + θP n a j) ^ (NzP n a j / 3))
          ≤ 12 * ((j : ℝ) + 2) * (NzP n a j : ℝ) ^ 2 * (1 / (NzP n a j : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left (epsP n a j) (by positivity)
        _ = 12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2 := by field_simp
    · rw [if_neg hS, if_neg hS, zero_mul]
  have hBt : (((a + 3) * (n * n) + n : ℕ) : ℝ) * ((t : ℝ) * (1 / 2) ^ n) ≤ 1 := by
    have hmn : numIns n a ≤ n := Nat.sub_le _ _
    have : ((a + 3) * (n * n) + n) * t ≤ 2 ^ n :=
      le_trans (Nat.mul_le_mul_left _ (by omega))
        (hBn_aux n a (by have := hn64 n a; omega) (pow4P n a))
    have h' := half_mul _ n this
    push_cast at h' ⊢
    linarith
  linarith

lemma term_le (j : Fin (a + 3)) :
    12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2 ≤ 12 * ((a : ℝ) + 4) * (1 / (NzP n a j : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ NzP n a j := by
    have : 1 ≤ NzP n a j := by have := NzP_ge n a j; omega
    exact_mod_cast this
  have hj : (j : ℝ) + 2 ≤ (a : ℝ) + 4 := by
    have : (j : ℕ) + 2 ≤ a + 4 := by omega
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity), mul_assoc, one_div, sq, ← mul_assoc ((NzP n a j : ℝ))⁻¹,
    inv_mul_cancel₀ (by positivity), one_mul]
  nlinarith

lemma worstP (t : ℕ) (ht : t < numIns n a) (ha : 1 ≤ a) :
    (SchP n a).expY t ≤ 2 ^ 64 * ((a : ℝ) + 1) := by
  refine (expY_B n a t ht).trans ?_
  have hc : cntS (NzP n a) (thrP n a) t ≤ a + 2 := by
    unfold cntS
    exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; omega)
  have hc' : (cntS (NzP n a) (thrP n a) t : ℝ) ≤ (a : ℝ) + 2 := by exact_mod_cast hc
  have hs : ∑ j : Fin (a + 3), (if Sc (NzP n a) (thrP n a) j ≤ t then
      12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2 else 0) ≤ 12 * ((a : ℝ) + 4) * (1 / 2 ^ 59) := by
    calc _ ≤ ∑ j : Fin (a + 3), 12 * ((a : ℝ) + 4) * (1 / (NzP n a j : ℝ)) := by
          apply Finset.sum_le_sum; intro j _
          split_ifs
          · exact term_le n a j
          · have : (0 : ℝ) < NzP n a j := by
              have : 0 < NzP n a j := by have := NzP_ge n a j; omega
              exact_mod_cast this
            positivity
      _ = 12 * ((a : ℝ) + 4) * ∑ j : Fin (a + 3), 1 / (gz n j : ℝ) := by rw [Finset.mul_sum]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_gz n a hF.out) (by positivity)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith

lemma amortP (ha : 1 ≤ a) :
    ∑ t ∈ Finset.range (numIns n a), (SchP n a).expY t ≤ 2 ^ 64 * (numIns n a : ℝ) := by
  set m := numIns n a with hm
  have hmdef : m = n - n / 2 ^ a := rfl
  refine (Finset.sum_le_sum fun t ht => expY_B n a t (Finset.mem_range.mp ht)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_comm]
  -- capacity part
  have hcs : ∑ t ∈ range m, (cntS (NzP n a) (thrP n a) t : ℝ) ≤ 3 * n := by
    have := cntS_sum n a m (by rw [hmdef]; exact Nat.sub_le _ _)
    have h' : ((∑ t ∈ range m, cntS (NzP n a) (thrP n a) t : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    exact h'
  -- failure part
  have hf : ∑ j : Fin (a + 3), ∑ t ∈ range m, (if Sc (NzP n a) (thrP n a) j ≤ t then
      12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2 else 0) ≤ 48 * ((a : ℝ) + 4) * (1 / 2 ^ 59) := by
    calc _ ≤ ∑ j : Fin (a + 3), 4 * (12 * ((a : ℝ) + 4) * (1 / (NzP n a j : ℝ))) := by
          apply Finset.sum_le_sum; intro j _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hw : ((range m).filter (fun t => Sc (NzP n a) (thrP n a) j ≤ t)).card ≤ 4 * NzP n a j :=
            (win m _).trans (win_gz n a j (by omega))
          have hw' : (((range m).filter (fun t => Sc (NzP n a) (thrP n a) j ≤ t)).card : ℝ) ≤
              4 * (NzP n a j : ℝ) := by exact_mod_cast hw
          have hN : (0 : ℝ) < NzP n a j := by
            have : 0 < NzP n a j := by have := NzP_ge n a j; omega
            exact_mod_cast this
          have ht := term_le n a j
          have h0 : 0 ≤ 12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2 := by positivity
          calc (((range m).filter (fun t => Sc (NzP n a) (thrP n a) j ≤ t)).card : ℝ) *
                (12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2)
              ≤ 4 * (NzP n a j : ℝ) * (12 * ((j : ℝ) + 2) / (NzP n a j : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hw' h0
            _ = 4 * (12 * ((j : ℝ) + 2) / (NzP n a j : ℝ)) := by field_simp
            _ ≤ 4 * (12 * ((a : ℝ) + 4) * (1 / (NzP n a j : ℝ))) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                rw [mul_one_div]
                apply div_le_div_of_nonneg_right _ hN.le
                have : (j : ℕ) + 2 ≤ a + 4 := by omega
                have : ((j : ℕ) : ℝ) + 2 ≤ (a : ℝ) + 4 := by exact_mod_cast this
                linarith
      _ = 48 * ((a : ℝ) + 4) * ∑ j : Fin (a + 3), 1 / (gz n j : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; unfold NzP; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_gz n a hF.out) (by positivity)
  -- n ≤ 2 m and a + 4 ≤ n
  have h2m : n ≤ 2 * m := by
    rw [hmdef]
    have h1 : n / 2 ^ a ≤ n / 2 := Nat.div_le_div_left (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha) (by norm_num)
    have h2 : n / 2 ^ a ≤ n := Nat.div_le_self _ _
    generalize n / 2 ^ a = x at *
    omega
  have h2m' : (n : ℝ) ≤ 2 * m := by exact_mod_cast h2m
  have han : ((a : ℝ) + 4) ≤ n := by
    have : a + 4 ≤ n := by have := hn64 n a; omega
    exact_mod_cast this
  nlinarith

end params

theorem elastic_main (n a : ℕ) (ha : 1 ≤ a) (hn : 2 ^ (a + 64) ≤ n) :
    ∃ (H : ℕ) (S : Scheme n H), S.Valid (numIns n a) ∧
      ∑ t ∈ Finset.range (numIns n a), S.expY t ≤ 2 ^ 64 * (numIns n a : ℝ) ∧
      ∀ t < numIns n a, S.expY t ≤ 2 ^ 64 * ((a : ℝ) + 1) := by
  haveI hF : Fact (2 ^ (a + 64) ≤ n) := ⟨hn⟩
  haveI : NeZero n := ⟨by have := Nat.one_le_two_pow (n := a + 64); omega⟩
  exact ⟨_, SchP n a, valid (eP n a) (encL (a + 3) (n * n)) (thrP n a) (fvP n a) _ (Nat.sub_le _ _),
    amortP n a ha, fun t ht => worstP n a t ht ha⟩

end Ela
end OpenAddr

end

open OpenAddr in
theorem solution (n a : ℕ) (ha : 1 ≤ a) (hn : 2 ^ (a + 64) ≤ n) :
    ∃ (H : ℕ) (S : Scheme n H), S.Valid (numIns n a) ∧
      ∑ t ∈ Finset.range (numIns n a), S.expY t ≤ 2 ^ 64 * (numIns n a : ℝ) ∧
      ∀ t < numIns n a, S.expY t ≤ 2 ^ 64 * ((a : ℝ) + 1) :=
  OpenAddr.Ela.elastic_main n a ha hn

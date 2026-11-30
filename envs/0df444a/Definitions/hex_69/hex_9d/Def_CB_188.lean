-- Prove2me | Definitions.hex_69.hex_9d.Def_CB_188
-- name    : CB_188
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:15:14.711845+00:00
-- url     : https://prove2.me/theorems/699d02b5-e6bd-501e-87a2-8ce0e53b4aa0
-- title:
--   Coordinating Boundaries library, part 188
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.GLOB.Seq`, `Solutions.GLOB.Walk`, `Solutions.GLOB.Alg`, `Solutions.GLOB.Job`, `Solutions.GLOB.Law`, `Solutions.GLOB.Nu`, `Solutions.GLOB.NuS`, `Solutions.GLOB.Out` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_ab.hex_19.Def_CB_60

section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Smp
theorem iS_add (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (b : ℕ) :
    ∀ a hist, idealSeq wt h (a + b) hist = idealSeq wt (fun h' => idealSeq wt h b h') a hist := by
  intro a
  induction a with
  | zero => intro hist; simp [idealSeq]
  | succ a ih =>
    intro hist
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [idealSeq, ih]
theorem iS_congr (wt wt' : List ℕ → List ℕ) (h h' : List ℕ → ℝ) :
    ∀ T hist, (∀ l : List ℕ, l.length = T → h (hist ++ l) = h' (hist ++ l)) →
      (∀ l : List ℕ, l.length < T → wt (hist ++ l) = wt' (hist ++ l)) →
      idealSeq wt h T hist = idealSeq wt' h' T hist := by
  intro T
  induction T with
  | zero => intro hist hh _; simpa [idealSeq] using hh [] rfl
  | succ T ih =>
    intro hist hh hw
    simp only [idealSeq]
    have h0 : wt hist = wt' hist := by simpa using hw [] (by simp)
    rw [h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply ih
    · intro l hl; simpa using hh (i :: l) (by simp [hl])
    · intro l hl; simpa using hw (i :: l) (by simp; omega)
theorem iS_shift (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (hist : List ℕ) :
    ∀ T l0, idealSeq wt h T (hist ++ l0) =
      idealSeq (fun l => wt (hist ++ l)) (fun l => h (hist ++ l)) T l0 := by
  intro T
  induction T with
  | zero => intro l0; rfl
  | succ T ih =>
    intro l0
    simp only [idealSeq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.append_assoc, ih]
theorem iS_shift0 (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (hist : List ℕ) (T : ℕ) :
    idealSeq wt h T hist =
      idealSeq (fun l => wt (hist ++ l)) (fun l => h (hist ++ l)) T [] := by
  simpa using iS_shift wt h hist T []
theorem iS_lin {O : Type} (s : Finset O) (wt : List ℕ → List ℕ) (c : O → ℝ) (f : O → List ℕ → ℝ) :
    ∀ T hist, idealSeq wt (fun l => ∑ o ∈ s, c o * f o l) T hist =
      ∑ o ∈ s, c o * idealSeq wt (f o) T hist := by
  intro T
  induction T with
  | zero => intro hist; rfl
  | succ T ih =>
    intro hist
    simp only [idealSeq, ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun i _ => by ring
theorem sum_getD_nat (w : List ℕ) : ∑ i ∈ Finset.range w.length, (w.getD i 0 : ℝ) = w.sum := by
  induction w with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    push_cast; ring
theorem iS_const (wt : List ℕ → List ℕ) (hW : ∀ hist, 0 < (wt hist).sum) (c : ℝ) :
    ∀ T hist, idealSeq wt (fun _ => c) T hist = c := by
  intro T
  induction T with
  | zero => intro hist; rfl
  | succ T ih =>
    intro hist
    simp only [idealSeq, ih]
    have hWr : (0 : ℝ) < (wt hist).sum := by exact_mod_cast hW hist
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_getD_nat, div_self hWr.ne', one_mul]
section Prod
variable {O : Type} [Fintype O] (D0 : ℕ) (W : ℕ → List ℕ → List ℕ) (e : ℕ → List ℕ → O)
def wtJ (hist : List ℕ) : List ℕ := W (hist.length / D0) (hist.drop (hist.length / D0 * D0))
def segJ (j : ℕ) (hist : List ℕ) : List ℕ := (hist.drop (j * D0)).take D0
noncomputable def nuJ (j : ℕ) (o : O) : ℝ :=
  idealSeq (W j) (fun s => if e j s = o then 1 else 0) D0 []
theorem segJ_zero (s l : List ℕ) (hs : s.length = D0) : segJ D0 0 (s ++ l) = s := by
  simp [segJ, ← hs]
theorem segJ_succ (s l : List ℕ) (hs : s.length = D0) (j : ℕ) :
    segJ D0 (j + 1) (s ++ l) = segJ D0 j l := by
  simp only [segJ]
  rw [show (j + 1) * D0 = D0 + j * D0 by ring, ← List.drop_drop, ← hs, List.drop_left]
theorem iS_prod (hD : 0 < D0) :
    ∀ (N t : ℕ) (hist0 : List ℕ) (Hf : (Fin N → O) → ℝ) (h : List ℕ → ℝ),
      hist0.length = t * D0 →
      (∀ l : List ℕ, l.length = N * D0 → h (hist0 ++ l) = Hf (fun j => e (t + j) (segJ D0 j l))) →
      idealSeq (wtJ D0 W) h (N * D0) hist0 =
        ∑ α : Fin N → O, (∏ j : Fin N, nuJ D0 W e (t + j) (α j)) * Hf α := by
  intro N
  induction N with
  | zero =>
    intro t hist0 Hf h _ hh
    simp only [Nat.zero_mul, idealSeq]
    have := hh [] (by simp)
    simp only [List.append_nil] at this
    rw [this, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1; funext j; exact j.elim0
  | succ N ih =>
    intro t hist0 Hf h hl hh
    rw [show (N + 1) * D0 = D0 + N * D0 by ring, iS_add]
    set Φ : O → ℝ := fun o => ∑ α' : Fin N → O,
      (∏ j : Fin N, nuJ D0 W e (t + 1 + j) (α' j)) * Hf (Fin.cons o α') with hΦ
    have hin : ∀ s : List ℕ, s.length = D0 →
        idealSeq (wtJ D0 W) h (N * D0) (hist0 ++ s) = Φ (e t s) := by
      intro s hs
      apply ih (t + 1) (hist0 ++ s) (fun α' => Hf (Fin.cons (e t s) α')) h
      · simp [hl, hs]; ring
      · intro l hl'
        rw [List.append_assoc, hh (s ++ l) (by simp [hs, hl']; ring)]
        congr 1
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [segJ_zero D0 s l hs]
        · simp only [Fin.cons_succ, Fin.val_succ]
          rw [segJ_succ D0 s l hs]
          congr 1; ring
    have h1 : idealSeq (wtJ D0 W) (fun h' => idealSeq (wtJ D0 W) h (N * D0) h') D0 hist0 =
        idealSeq (W t) (fun s => Φ (e t s)) D0 [] := by
      rw [iS_shift0]
      apply iS_congr
      · intro l hl'; simpa using hin l hl'
      · intro l hl'
        simp only [List.nil_append, wtJ, List.length_append, hl]
        have hdiv : (t * D0 + l.length) / D0 = t := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hl']; simp
        rw [hdiv, ← hl, List.drop_left]
    rw [h1]
    have h2 : (fun s => Φ (e t s)) = fun s => ∑ o ∈ (Finset.univ : Finset O),
        Φ o * (fun o s => if e t s = o then (1 : ℝ) else 0) o s := by
      funext s
      rw [Finset.sum_eq_single (e t s)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [h2, iS_lin]
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => O)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [hΦ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α' _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
      Nat.add_zero, Fin.val_succ, nuJ]
    have : ∀ j : Fin N, t + (j + 1 : ℕ) = t + 1 + j := fun j => by ring
    simp only [this]
    have hc : (Fin.consEquiv fun _ : Fin (N + 1) => O) (o, α') = Fin.cons o α' := rfl
    rw [hc]
    ring
end Prod
end CoordBoundaries.Throughput.GLOB
end
section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open M1 M2
theorem lsum_filter {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x = true then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
theorem lsum_comm {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → ℝ) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
      (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]
theorem lsum_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun x => c * f x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]
theorem lsum_congr {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]
theorem lsum_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := List.sum_map_add
theorem lsum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem sum_flatMap' {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem lsum_ite_div {α : Type*} (l : List α) (c : α → Prop) [DecidablePred c] (a : α → ℝ) (d : ℝ) :
    (l.map fun x => if c x then a x / d else 0).sum = (l.map fun x => if c x then a x else 0).sum / d := by
  induction l with
  | nil => simp
  | cons b l ih => by_cases h : c b <;> simp [h, ih, add_div]
theorem lsum_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring
theorem lsum_zero {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  rw [lsum_congr l f (fun _ => 0) h]; simp
theorem wOf_nonneg (a : WArc) : 0 ≤ wOf a := by
  unfold wOf qOf; positivity
theorem outW_eq (G : WDag) (v : ℕ) :
    outW G v = (G.map fun a => if a.1 = v then wOf a else 0).sum := by
  unfold outW; rw [lsum_filter]; simp [beq_iff_eq]
theorem inW_eq (G : WDag) (v : ℕ) :
    inW G v = (G.map fun a => if a.2.1 = v then wOf a else 0).sum := by
  unfold inW; rw [lsum_filter]; simp [beq_iff_eq]
theorem outW_nonneg (G : WDag) (v : ℕ) : 0 ≤ outW G v := by
  unfold outW; apply List.sum_nonneg; intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact wOf_nonneg a
theorem inW_nonneg (G : WDag) (v : ℕ) : 0 ≤ inW G v := by
  unfold inW; apply List.sum_nonneg; intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact wOf_nonneg a
theorem w_zero_of_out (G : WDag) (v : ℕ) (h : outW G v = 0) (a : WArc) (ha : a ∈ G) (hv : a.1 = v) :
    wOf a = 0 := by
  unfold outW at h
  have := List.single_le_sum (l := (G.filter fun a => a.1 == v).map wOf) (fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; exact wOf_nonneg b) (wOf a)
    (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp [hv]⟩, rfl⟩)
  rw [h] at this; exact le_antisymm this (wOf_nonneg a)
theorem le_top (G : WDag) (a : WArc) (ha : a ∈ G) : a.2.1 ≤ topNode G := by
  unfold topNode
  induction G with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem outW_top (G : WDag) (hG : ∀ a ∈ G, a.1 < a.2.1) : outW G (topNode G) = 0 := by
  rw [outW_eq]
  apply lsum_zero; intro a ha
  have := hG a ha; have := le_top G a ha
  rw [if_neg (by omega)]
noncomputable def wsum (G : WDag) (f v : ℕ) (F : List ℕ → ℝ) : ℝ :=
  ((walks G f v).map fun w => w.2 * F w.1).sum
theorem wsum_zero (G : WDag) (v : ℕ) (F : List ℕ → ℝ) : wsum G 0 v F = F [] := by
  simp [wsum, walks]
theorem wsum_succ (G : WDag) (f v : ℕ) (F : List ℕ → ℝ) :
    wsum G (f + 1) v F = if outW G v = 0 then F [] else
      (G.map fun e => if e.1 = v then wOf e / outW G v * wsum G f e.2.1 (fun l => F (e.2.2.1.toList ++ l))
        else 0).sum := by
  unfold wsum
  rw [walks]
  split_ifs with h
  · simp
  · rw [List.map_flatMap, sum_flatMap', lsum_filter]
    congr 1
    apply List.map_congr_left
    intro e _
    simp only [beq_iff_eq]
    split_ifs
    · simp only [List.map_map, Function.comp_def]
      rw [lsum_mul]
      congr 1; apply List.map_congr_left; intro w _; ring
    · rfl
theorem wsum_one (G : WDag) : ∀ f v, wsum G f v (fun _ => 1) = 1 := by
  intro f
  induction f with
  | zero => intro v; simp [wsum_zero]
  | succ f ih =>
    intro v
    rw [wsum_succ]
    split_ifs with h
    · rfl
    · simp only [ih, mul_one]
      rw [lsum_ite_div, ← outW_eq, div_self h]
theorem wsum_lin (G : WDag) (f v : ℕ) (c : ℝ) (g h : List ℕ → ℝ) :
    wsum G f v (fun l => c * g l + h l) = c * wsum G f v g + wsum G f v h := by
  unfold wsum
  rw [lsum_mul, ← lsum_add]
  congr 1; apply List.map_congr_left; intro w _; ring
noncomputable def bk (G : WDag) (s : ℕ) : ℕ → ℕ → (List ℕ → ℕ → ℝ) → ℝ
  | 0, u, K => if u = s then K [] 0 else 0
  | f + 1, u, K => if u = s then K [] 0 else
      (G.map fun e => if e.2.1 = u then
        wOf e / inW G u * bk G s f e.1 (fun l k => K (l ++ e.2.2.1.toList) (k + 1)) else 0).sum
section Bk
variable (G : WDag) (hG : ∀ a ∈ G, a.1 < a.2.1)
include hG
theorem bk_lt (s : ℕ) : ∀ f u K, u < s → bk G s f u K = 0 := by
  intro f
  induction f with
  | zero => intro u K h; simp [bk, show u ≠ s by omega]
  | succ f ih =>
    intro u K h
    simp only [bk, show u ≠ s by omega, if_false]
    apply lsum_zero; intro e he
    split_ifs with h1
    · rw [ih _ _ (by have := hG e he; omega), mul_zero]
    · rfl
omit hG in
theorem bk_out0 (s : ℕ) (hs : outW G s = 0) : ∀ f u K, u ≠ s → bk G s f u K = 0 := by
  intro f
  induction f with
  | zero => intro u K h; simp [bk, h]
  | succ f ih =>
    intro u K h
    simp only [bk, h, if_false]
    apply lsum_zero; intro e he
    split_ifs with h1
    · by_cases he1 : e.1 = s
      · rw [w_zero_of_out G s hs e he he1]; simp
      · rw [ih _ _ he1, mul_zero]
    · rfl
theorem bk_last (s : ℕ) : ∀ f u K, bk G s (f + 1) u K = (if u = s then K [] 0 else 0) +
    (G.map fun e => if e.1 = s then wOf e / inW G e.2.1 *
      bk G e.2.1 f u (fun l k => K (e.2.2.1.toList ++ l) (k + 1)) else 0).sum := by
  intro f
  induction f with
  | zero =>
    intro u K
    by_cases hu : u = s
    · subst hu
      simp only [bk, if_true]
      rw [lsum_zero]; · simp
      intro e he
      have := hG e he
      split_ifs <;> first | rfl | omega | simp
    · simp only [bk, hu, if_false, zero_add]
      congr 1; apply List.map_congr_left; intro e he
      by_cases h1 : e.2.1 = u <;> by_cases h2 : e.1 = s
      · subst h1; simp [h2]
      · simp [h1, h2]
      · have : ¬ u = e.2.1 := fun h => h1 h.symm
        simp [h1, h2, this]
      · simp [h1, h2]
  | succ f ih =>
    intro u K
    by_cases hu : u = s
    · subst hu
      rw [bk]; simp only [if_true]
      rw [lsum_zero]; · simp
      intro e he
      split_ifs with h1
      · rw [bk_lt G hG _ _ _ _ (by have := hG e he; omega), mul_zero]
      · rfl
    · rw [bk]; simp only [hu, if_false, zero_add]
      have hL : ∀ e ∈ G, (if e.2.1 = u then wOf e / inW G u *
          bk G s (f + 1) e.1 (fun l k => K (l ++ e.2.2.1.toList) (k + 1)) else 0) =
          (if e.2.1 = u ∧ e.1 = s then wOf e / inW G u * K e.2.2.1.toList 1 else 0) +
          (G.map fun e' => if e.2.1 = u ∧ e'.1 = s then wOf e / inW G u * (wOf e' / inW G e'.2.1 *
            bk G e'.2.1 f e.1 (fun l k => K (e'.2.2.1.toList ++ l ++ e.2.2.1.toList) (k + 1 + 1)))
            else 0).sum := by
        intro e he
        by_cases h1 : e.2.1 = u
        · simp only [h1, true_and, if_true]
          rw [ih e.1]
          rw [mul_add, lsum_mul]
          congr 1
          · by_cases h2 : e.1 = s <;> simp [h2]
          · apply congrArg List.sum; apply List.map_congr_left; intro e' _
            by_cases h2 : e'.1 = s <;> simp [h2, List.append_assoc]
        · simp only [h1, false_and, if_false, zero_add]
          symm; apply lsum_zero; intro e' _; simp
      rw [lsum_congr _ _ _ hL, lsum_add]
      have hR : ∀ e ∈ G, (if e.1 = s then wOf e / inW G e.2.1 *
          bk G e.2.1 (f + 1) u (fun l k => K (e.2.2.1.toList ++ l) (k + 1)) else 0) =
          (if e.2.1 = u ∧ e.1 = s then wOf e / inW G u * K e.2.2.1.toList 1 else 0) +
          (G.map fun e' => if e'.2.1 = u ∧ e.1 = s then wOf e' / inW G u * (wOf e / inW G e.2.1 *
            bk G e.2.1 f e'.1 (fun l k => K (e.2.2.1.toList ++ l ++ e'.2.2.1.toList) (k + 1 + 1)))
            else 0).sum := by
        intro e he
        by_cases h2 : e.1 = s
        · simp only [h2, and_true, if_true]
          by_cases h1 : e.2.1 = u
          · subst h1
            simp only [bk, if_true, List.append_nil, zero_add]
            rw [lsum_zero]; · simp
            intro e' he'
            split_ifs with h3
            · rw [bk_lt G hG _ _ _ _ (by have := hG e' he'; omega)]; simp
            · rfl
          · simp only [h1, if_false, zero_add]
            rw [bk]; simp only [Ne.symm h1, if_false]
            rw [lsum_mul]
            apply congrArg List.sum; apply List.map_congr_left; intro e' _
            by_cases h3 : e'.2.1 = u <;> simp [h3, List.append_assoc]
            ring
        · simp only [h2, and_false, if_false, zero_add]
          symm; apply lsum_zero; intro e' _; simp
      rw [lsum_congr _ _ _ hR, lsum_add, lsum_comm G G]
theorem decomp (hC : ∀ v, v ≠ 0 → v ≠ topNode G → inW G v = outW G v) (j : ℕ) :
    ∀ N s (F : List ℕ → ℝ),
    outW G s * wsum G (N + 1) s (fun l => (l.count j : ℝ) * F l) =
      (G.map fun a => if a.2.2.1 = some j then wOf a * bk G s N a.1
        (fun l1 k => wsum G (N - k) a.2.1 (fun l2 => F (l1 ++ j :: l2))) else 0).sum := by
  intro N
  induction N with
  | zero =>
    intro s F
    rw [wsum_succ]
    by_cases h0 : outW G s = 0
    · rw [if_pos h0, h0, zero_mul]
      symm; apply lsum_zero; intro a ha
      split_ifs with h1
      · simp only [bk]
        split_ifs with h2
        · rw [w_zero_of_out G s h0 a ha h2, zero_mul]
        · rw [mul_zero]
      · rfl
    · rw [if_neg h0, lsum_mul]
      apply congrArg List.sum; apply List.map_congr_left; intro a ha
      simp only [bk, wsum_zero, List.append_nil, Nat.zero_sub]
      by_cases h1 : a.1 = s <;> by_cases h2 : a.2.2.1 = some j
      · simp only [h1, h2, if_true, Option.toList_some, List.nil_append]
        simp; field_simp
      · simp only [h1, h2, if_true, if_false]
        have : (a.2.2.1.toList.count j : ℝ) = 0 := by
          rcases h3 : a.2.2.1 with _ | x
          · simp
          · rw [h3] at h2
            have : x ≠ j := fun h => h2 (by rw [h])
            simp [List.count_cons, this]
        rw [this]; ring
      · simp [h1, h2]
      · simp [h1, h2]
  | succ N ih =>
    intro s F
    rw [wsum_succ]
    by_cases h0 : outW G s = 0
    · rw [if_pos h0, h0, zero_mul]
      symm; apply lsum_zero; intro a ha
      split_ifs with h1
      · by_cases h2 : a.1 = s
        · rw [w_zero_of_out G s h0 a ha h2, zero_mul]
        · rw [bk_out0 G s h0 _ _ _ h2, mul_zero]
      · rfl
    rw [if_neg h0, lsum_mul]
    have hL : ∀ e ∈ G, outW G s * (if e.1 = s then wOf e / outW G s *
        wsum G (N + 1) e.2.1 (fun l => ((e.2.2.1.toList ++ l).count j : ℝ) * F (e.2.2.1.toList ++ l))
        else 0) =
        (if e.1 = s ∧ e.2.2.1 = some j then wOf e * wsum G (N + 1) e.2.1 (fun l => F (j :: l)) else 0) +
        (G.map fun a => if e.1 = s ∧ a.2.2.1 = some j then wOf e / inW G e.2.1 * (wOf a *
          bk G e.2.1 N a.1 (fun l1 k => wsum G (N - k) a.2.1
            (fun l2 => F (e.2.2.1.toList ++ (l1 ++ j :: l2))))) else 0).sum := by
      intro e he
      by_cases h1 : e.1 = s
      · simp only [h1, true_and, if_true]
        have hsplit : (fun l => ((e.2.2.1.toList ++ l).count j : ℝ) * F (e.2.2.1.toList ++ l)) =
            fun l => (e.2.2.1.toList.count j : ℝ) * F (e.2.2.1.toList ++ l) +
              (l.count j : ℝ) * F (e.2.2.1.toList ++ l) := by
          funext l; rw [List.count_append]; push_cast; ring
        rw [hsplit, wsum_lin]
        have hne : e.2.1 ≠ 0 := by have := hG e he; omega
        have h2 : wOf e * wsum G (N + 1) e.2.1 (fun l => (l.count j : ℝ) * F (e.2.2.1.toList ++ l)) =
            (G.map fun a => if a.2.2.1 = some j then wOf e / inW G e.2.1 * (wOf a *
              bk G e.2.1 N a.1 (fun l1 k => wsum G (N - k) a.2.1
                (fun l2 => F (e.2.2.1.toList ++ (l1 ++ j :: l2))))) else 0).sum := by
          by_cases htop : e.2.1 = topNode G
          · rw [lsum_zero]
            · rw [htop, wsum_succ, if_pos (outW_top G hG)]; simp
            · intro a ha
              split_ifs
              · rw [htop, bk_lt G hG _ _ _ _ (by have := hG a ha; have := le_top G a ha; omega)]
                simp
              · rfl
          · have hc := hC e.2.1 hne htop
            by_cases hz : outW G e.2.1 = 0
            · rw [lsum_zero]
              · rw [wsum_succ, if_pos hz]; simp
              · intro a _; split_ifs
                · rw [hc, hz]; simp
                · rfl
            · have := ih e.2.1 (fun l => F (e.2.2.1.toList ++ l))
              rw [show wOf e * wsum G (N + 1) e.2.1 (fun l => (l.count j : ℝ) * F (e.2.2.1.toList ++ l))
                = wOf e / outW G e.2.1 * (outW G e.2.1 *
                  wsum G (N + 1) e.2.1 (fun l => (l.count j : ℝ) * F (e.2.2.1.toList ++ l))) by
                field_simp]
              rw [this, lsum_mul, hc]
              apply congrArg List.sum; apply List.map_congr_left; intro a _
              split_ifs <;> simp
        have hc0 : ∀ X : ℝ, outW G s * (wOf e / outW G s * X) = wOf e * X := by
          intro X; field_simp
        rw [hc0, mul_add, h2]
        congr 1
        by_cases h3 : e.2.2.1 = some j
        · simp [h3]
        · have : (e.2.2.1.toList.count j : ℝ) = 0 := by
            rcases h4 : e.2.2.1 with _ | x
            · simp
            · rw [h4] at h3
              have : x ≠ j := fun h => h3 (by rw [h])
              simp [List.count_cons, this]
          simp [h3, this]
      · simp [h1]
    have hRR : ∀ a ∈ G, (if a.2.2.1 = some j then wOf a * bk G s (N + 1) a.1
        (fun l1 k => wsum G (N + 1 - k) a.2.1 (fun l2 => F (l1 ++ j :: l2))) else 0) =
        (if a.1 = s ∧ a.2.2.1 = some j then wOf a * wsum G (N + 1) a.2.1 (fun l => F (j :: l)) else 0) +
        (G.map fun e => if e.1 = s ∧ a.2.2.1 = some j then wOf e / inW G e.2.1 * (wOf a *
          bk G e.2.1 N a.1 (fun l1 k => wsum G (N - k) a.2.1
            (fun l2 => F (e.2.2.1.toList ++ (l1 ++ j :: l2))))) else 0).sum := by
      intro a _
      by_cases h2 : a.2.2.1 = some j
      · simp only [h2, and_true, if_true]
        rw [bk_last G hG, mul_add, lsum_mul]
        congr 1
        · by_cases h1 : a.1 = s <;> simp [h1]
        · apply congrArg List.sum; apply List.map_congr_left; intro e _
          by_cases h1 : e.1 = s
          · simp only [h1, if_true]
            have : (fun l k => wsum G (N + 1 - (k + 1)) a.2.1
                (fun l2 => F (e.2.2.1.toList ++ l ++ j :: l2))) =
                fun l1 k => wsum G (N - k) a.2.1 (fun l2 => F (e.2.2.1.toList ++ (l1 ++ j :: l2))) := by
              funext l k; rw [Nat.add_sub_add_right]; simp [List.append_assoc]
            rw [this]; ring
          · simp [h1]
      · simp only [h2, and_false, if_false, zero_add]
        symm; apply lsum_zero; intro e _; simp
    rw [lsum_congr _ _ _ hL, lsum_add, lsum_congr _ _ _ hRR, lsum_add, lsum_comm G G]
end Bk
noncomputable def bkS (G : WDag) : ℕ → ℕ → (List ℕ → ℕ → ℝ) → ℝ → ℝ
  | 0, u, K, c => if u = 0 then K [] 0 else c
  | f + 1, u, K, c => if u = 0 then K [] 0 else if inW G u = 0 then c else
      (G.map fun e => if e.2.1 = u then
        wOf e / inW G u * bkS G f e.1 (fun l k => K (l ++ e.2.2.1.toList) (k + 1)) c else 0).sum
theorem lsum_ite_mul {α : Type*} (l : List α) (c : α → Prop) [DecidablePred c] (a b : α → ℝ) :
    (l.map fun x => if c x then a x * b x else 0).sum =
      (l.map fun x => (if c x then a x else 0) * b x).sum := by
  congr 1; apply List.map_congr_left; intro x _; split_ifs <;> simp
theorem inW_sum_div (G : WDag) (u : ℕ) (h : inW G u ≠ 0) :
    (G.map fun e => if e.2.1 = u then wOf e / inW G u else 0).sum = 1 := by
  rw [lsum_ite_div, ← inW_eq, div_self h]
theorem bkS_split (G : WDag) : ∀ f u K c,
    bkS G f u K c = bk G 0 f u K + c * bkS G f u (fun _ _ => 0) 1 := by
  intro f
  induction f with
  | zero => intro u K c; by_cases hu : u = 0 <;> simp [bkS, bk, hu]
  | succ f ih =>
    intro u K c
    by_cases hu : u = 0
    · simp [bkS, bk, hu]
    by_cases hz : inW G u = 0
    · simp only [bkS, bk, hu, hz, if_false, if_true, mul_one, div_zero, zero_mul]
      simp
    · simp only [bkS, bk, hu, hz, if_false]
      rw [lsum_mul, ← lsum_add]
      congr 1; apply List.map_congr_left; intro e _
      split_ifs
      · rw [ih]; ring
      · simp
theorem bkS_one (G : WDag) : ∀ f u, bkS G f u (fun _ _ => 1) 1 = 1 := by
  intro f
  induction f with
  | zero => intro u; by_cases hu : u = 0 <;> simp [bkS, hu]
  | succ f ih =>
    intro u
    by_cases hu : u = 0
    · simp [bkS, hu]
    by_cases hz : inW G u = 0
    · simp [bkS, hu, hz]
    · simp only [bkS, hu, hz, if_false]
      have : ∀ e ∈ G, (if e.2.1 = u then wOf e / inW G u *
          bkS G f e.1 (fun l k => (fun _ _ => (1 : ℝ)) (l ++ e.2.2.1.toList) (k + 1)) 1 else 0) =
          (if e.2.1 = u then wOf e / inW G u else 0) := by
        intro e _; split_ifs
        · simp only [ih, mul_one]
        · rfl
      rw [lsum_congr _ _ _ this, inW_sum_div G u hz]
theorem bkS_nonneg (G : WDag) : ∀ f u (K : List ℕ → ℕ → ℝ) c, (∀ l k, 0 ≤ K l k) → 0 ≤ c →
    0 ≤ bkS G f u K c := by
  intro f
  induction f with
  | zero => intro u K c hK hc; unfold bkS; split_ifs <;> simp [hK, hc]
  | succ f ih =>
    intro u K c hK hc
    unfold bkS
    split_ifs
    · exact hK _ _
    · exact hc
    · apply List.sum_nonneg; intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · exact mul_nonneg (div_nonneg (wOf_nonneg e) (inW_nonneg G u)) (ih _ _ _ (fun _ _ => hK _ _) hc)
      · rfl
theorem walks_nonneg (G : WDag) : ∀ f v, ∀ w ∈ walks G f v, 0 ≤ w.2 := by
  intro f
  induction f with
  | zero => intro v w hw; simp [walks] at hw; rw [hw]; norm_num
  | succ f ih =>
    intro v w hw
    rw [walks] at hw
    split_ifs at hw
    · simp at hw; rw [hw]; norm_num
    · obtain ⟨a, _, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
      exact mul_nonneg (div_nonneg (wOf_nonneg a) (outW_nonneg G v)) (ih _ _ hw')
theorem labW_eq (G : WDag) (j : ℕ) :
    labW G j = (G.map fun a => if a.2.2.1 = some j then wOf a else 0).sum := by
  unfold labW; rw [lsum_filter]; simp [beq_iff_eq]
theorem cnt_ind (G : WDag) (hG : ∀ a ∈ G, a.1 < a.2.1) (hC : ∀ v, v ≠ 0 → v ≠ topNode G → inW G v = outW G v)
    (j N : ℕ) (hpos : 0 < outW G 0)
    (hmarg : wsum G (N + 1) 0 (fun l => if j ∈ l then 1 else 0) = labW G j / outW G 0) :
    (∀ F : List ℕ → ℝ, wsum G (N + 1) 0 (fun l => (l.count j : ℝ) * F l) =
        wsum G (N + 1) 0 (fun l => (if j ∈ l then 1 else 0) * F l)) ∧
      ∀ a ∈ G, a.2.2.1 = some j → wOf a * bkS G N a.1 (fun _ _ => 0) 1 = 0 := by
  have hD := decomp G hG hC j N 0 (fun _ => 1)
  simp only [mul_one, wsum_one] at hD
  have hbk : ∀ u, bk G 0 N u (fun _ _ => 1) = 1 - bkS G N u (fun _ _ => 0) 1 := by
    intro u; have := bkS_split G N u (fun _ _ => 1) 1; rw [bkS_one] at this; linarith
  set P := walks G (N + 1) 0
  have hcnt : ∀ w ∈ P, (if j ∈ w.1 then (1 : ℝ) else 0) ≤ (w.1.count j : ℝ) := by
    intro w _; split_ifs with h
    · exact_mod_cast List.count_pos_iff.2 h
    · positivity
  have hE1 : outW G 0 * wsum G (N + 1) 0 (fun l => (l.count j : ℝ)) =
      labW G j - (G.map fun a => if a.2.2.1 = some j then
        wOf a * bkS G N a.1 (fun _ _ => 0) 1 else 0).sum := by
    rw [hD, labW_eq, ← lsum_sub]
    apply lsum_congr; intro a _
    split_ifs
    · rw [hbk]; ring
    · simp
  have hfail_nn : 0 ≤ (G.map fun a => if a.2.2.1 = some j then
      wOf a * bkS G N a.1 (fun _ _ => 0) 1 else 0).sum := by
    apply List.sum_nonneg; intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact mul_nonneg (wOf_nonneg a) (bkS_nonneg G _ _ _ _ (fun _ _ => le_refl 0) zero_le_one)
    · rfl
  have hdiff_nn : ∀ w ∈ P, 0 ≤ w.2 * ((w.1.count j : ℝ) - if j ∈ w.1 then 1 else 0) :=
    fun w hw => mul_nonneg (walks_nonneg G _ _ w hw) (sub_nonneg.2 (hcnt w hw))
  have hsum_diff : (P.map fun w => w.2 * ((w.1.count j : ℝ) - if j ∈ w.1 then 1 else 0)).sum =
      wsum G (N + 1) 0 (fun l => (l.count j : ℝ)) - wsum G (N + 1) 0 (fun l => if j ∈ l then 1 else 0) := by
    unfold wsum; rw [← lsum_sub]; congr 1; apply List.map_congr_left; intro w _; ring
  have hle : wsum G (N + 1) 0 (fun l => (l.count j : ℝ)) ≤
      wsum G (N + 1) 0 (fun l => if j ∈ l then 1 else 0) := by
    rw [hmarg, le_div_iff₀ hpos, mul_comm, hE1]; linarith
  have hzero : (P.map fun w => w.2 * ((w.1.count j : ℝ) - if j ∈ w.1 then 1 else 0)).sum = 0 := by
    apply le_antisymm
    · rw [hsum_diff]; linarith
    · exact List.sum_nonneg (fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx; exact hdiff_nn w hw)
  have hpt : ∀ w ∈ P, w.2 * ((w.1.count j : ℝ) - if j ∈ w.1 then 1 else 0) = 0 := by
    intro w hw
    have := List.single_le_sum (l := P.map fun w => w.2 * ((w.1.count j : ℝ) - if j ∈ w.1 then 1 else 0))
      (fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx; exact hdiff_nn w hw) _
      (List.mem_map.2 ⟨w, hw, rfl⟩)
    rw [hzero] at this; exact le_antisymm this (hdiff_nn w hw)
  refine ⟨fun F => ?_, fun a ha haj => ?_⟩
  · unfold wsum
    rw [← sub_eq_zero, ← lsum_sub]
    apply lsum_zero; intro w hw
    have := hpt w hw
    calc w.2 * ((w.1.count j : ℝ) * F w.1) - w.2 * ((if j ∈ w.1 then 1 else 0) * F w.1)
        = (w.2 * ((w.1.count j : ℝ) - if j ∈ w.1 then 1 else 0)) * F w.1 := by ring
      _ = 0 := by rw [this, zero_mul]
  · 
    have hf0 : (G.map fun a => if a.2.2.1 = some j then
        wOf a * bkS G N a.1 (fun _ _ => 0) 1 else 0).sum = 0 := by
      apply le_antisymm _ hfail_nn
      have h1 : wsum G (N + 1) 0 (fun l => if j ∈ l then 1 else 0) ≤
          wsum G (N + 1) 0 (fun l => (l.count j : ℝ)) := by
        rw [← sub_nonneg, ← hsum_diff]
        exact List.sum_nonneg (fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx; exact hdiff_nn w hw)
      rw [hmarg, div_le_iff₀ hpos, mul_comm (wsum _ _ _ _), hE1] at h1
      linarith
    have := List.single_le_sum (l := G.map fun a => if a.2.2.1 = some j then
        wOf a * bkS G N a.1 (fun _ _ => 0) 1 else 0)
      (fun x hx => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
        split_ifs
        · exact mul_nonneg (wOf_nonneg b) (bkS_nonneg G _ _ _ _ (fun _ _ => le_refl 0) zero_le_one)
        · rfl) _ (List.mem_map.2 ⟨a, ha, rfl⟩)
    rw [hf0, if_pos haj] at this
    exact le_antisymm this (mul_nonneg (wOf_nonneg a) (bkS_nonneg G _ _ _ _ (fun _ _ => le_refl 0) zero_le_one))
end CoordBoundaries.Throughput.GLOB
end
section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
abbrev IArc := ℕ × ℕ × Option ℕ × ℕ
def dProd (d : OutL) : ℕ :=
  (d.2.2.1.flatMap fun bl => bl.flatMap fun st => st.2.2.map fun a => max a.2.2.2.2 1).prod
def iw (D : ℕ) (a : WArc) : ℕ := if a.2.2.2.2 = 0 then 0 else a.2.2.2.1 * (D / a.2.2.2.2)
def iarc (D : ℕ) (a : WArc) : IArc := (a.1, a.2.1, a.2.2.1, iw D a)
def massPos (m : ℕ × ℕ) : Bool := decide (0 < m.1 ∧ 0 < m.2)
def idags (d : OutL) : List (List (Bool × List IArc)) :=
  d.2.2.1.map fun bl => bl.map fun st => (massPos st.2.1, st.2.2.map (iarc (dProd d)))
def loL (pl : PartL) (B : ℕ) : ℕ := pl.1.getD B 0
def hiL (pl : PartL) (B : ℕ) : ℕ := pl.1.getD (B + 1) 0
def blL (pl : PartL) (L : LInst) (j : ℕ) : ℕ :=
  ((List.range pl.2.length).filter fun k => decide (hiL pl k ≤ (job L j).2.1)).length
def brL (pl : PartL) (L : LInst) (j : ℕ) : ℕ :=
  ((List.range pl.2.length).filter fun k => decide (hiL pl k < (job L j).2.2)).length
def globL (pl : PartL) (L : LInst) (j : ℕ) : Bool := !(blL pl L j == brL pl L j)
abbrev Pre := ℕ × ℕ × List Bool × List (List (Bool × List IArc))
def mkPre (pl : PartL) (d : OutL) (L : LInst) (q : ℕ) : Pre :=
  (q * dProd d, q - 2, (List.range L.2.length).map (globL pl L), idags d)
def dagI (pre : Pre) (B si : ℕ) : List IArc := ((pre.2.2.2.getD B []).getD si (false, [])).2
def candsI (pre : Pre) (j : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  if pre.2.2.1.getD j false then
    (List.range pre.2.2.2.length).flatMap fun B =>
      (List.range (pre.2.2.2.getD B []).length).flatMap fun si =>
        if ((pre.2.2.2.getD B []).getD si (false, [])).1 then
          (((pre.2.2.2.getD B []).getD si (false, [])).2.filter fun a => a.2.2.1 == some j).map
            fun a => (B, si, a.1, a.2.1, pre.2.1 * a.2.2.2)
        else []
  else []
def inI (G : List IArc) (u : ℕ) : List IArc := G.filter fun a => a.2.1 == u
def outI (G : List IArc) (v : ℕ) : List IArc := G.filter fun a => a.1 == v
def wsI (l : List IArc) : List ℕ := l.map fun a => a.2.2.2
abbrev St := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ
def mkS (ph B si nd ah : ℕ) (lb : List ℕ) (ct : ℕ) : St := (ph, B, si, nd, ah, lb, ct)
def s0 : St := mkS 0 0 0 0 0 [] 0
def settleB (pre : Pre) (j : ℕ) (s : St) : St :=
  if s.1 = 1 then
    if s.2.2.2.1 = 0 then mkS 2 s.2.1 s.2.2.1 s.2.2.2.2.1 0 (s.2.2.2.2.2.1 ++ [j]) s.2.2.2.2.2.2
    else if (dagI pre s.2.1 s.2.2.1).length - 1 ≤ s.2.2.2.2.2.2 ∨
        (wsI (inI (dagI pre s.2.1 s.2.2.1) s.2.2.2.1)).sum = 0 then
      mkS 4 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2
    else s
  else s
def settleF (pre : Pre) (s : St) : St :=
  if s.1 = 2 ∧ ((dagI pre s.2.1 s.2.2.1).length - 1 ≤ s.2.2.2.2.2.2 ∨
      (wsI (outI (dagI pre s.2.1 s.2.2.1) s.2.2.2.1)).sum = 0) then
    mkS 3 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2
  else s
def settle (pre : Pre) (j : ℕ) (s : St) : St := settleF pre (settleB pre j s)
def nz (w : List ℕ) : List ℕ := if w.sum = 0 then [1] else w
def w0 (pre : Pre) (j : ℕ) : List ℕ :=
  (pre.1 - ((candsI pre j).map fun c => c.2.2.2.2).sum) :: (candsI pre j).map fun c => c.2.2.2.2
def wtsS (pre : Pre) (j : ℕ) (s : St) : List ℕ :=
  if s.1 = 0 then nz (w0 pre j)
  else if s.1 = 1 then nz (wsI (inI (dagI pre s.2.1 s.2.2.1) s.2.2.2.1))
  else if s.1 = 2 then nz (wsI (outI (dagI pre s.2.1 s.2.2.1) s.2.2.2.1))
  else [1]
def dArc : IArc := (0, 0, none, 0)
def stepS (pre : Pre) (j : ℕ) (s : St) (i : ℕ) : St :=
  if s.1 = 0 then
    (if i = 0 then mkS 4 0 0 0 0 [] 0 else
      let c := (candsI pre j).getD (i - 1) (0, 0, 0, 0, 0)
      settle pre j (mkS 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 [] 0))
  else if s.1 = 1 then
    let e := (inI (dagI pre s.2.1 s.2.2.1) s.2.2.2.1).getD i dArc
    settle pre j (mkS 1 s.2.1 s.2.2.1 e.1 s.2.2.2.2.1 (e.2.2.1.toList ++ s.2.2.2.2.2.1) (s.2.2.2.2.2.2 + 1))
  else if s.1 = 2 then
    let e := (outI (dagI pre s.2.1 s.2.2.1) s.2.2.2.1).getD i dArc
    settle pre j (mkS 2 s.2.1 s.2.2.1 e.2.1 s.2.2.2.2.1 (s.2.2.2.2.2.1 ++ e.2.2.1.toList) (s.2.2.2.2.2.2 + 1))
  else s
def foldJ (pre : Pre) (j : ℕ) (seg : List ℕ) : St := seg.foldl (stepS pre j) s0
def Wj (pre : Pre) (j : ℕ) (seg : List ℕ) : List ℕ := wtsS pre j (foldJ pre j seg)
def canon (n : ℕ) (l : List ℕ) : List ℕ := ((l.filter fun x => decide (x < n)).dedup).insertionSort (· ≤ ·)
def extS (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (L : LInst) (fuel j : ℕ) (s : St) :
    Option (ℕ × ℕ) :=
  if s.1 = 3 ∧ s.2.1 < pl.2.length then
    match (wit (fuel, loL pl s.2.1, hiL pl s.2.1, canon L.2.length s.2.2.2.2.2.1, L)).find?
        (fun t => t.1 = j) with
    | none => none
    | some t => if t.2.1 < L.1 then some (s.2.1, t.2.1) else none
  else none
def shortL (pl : PartL) (L : LInst) (q j B : ℕ) : Bool :=
  decide ((job L j).1 * q ^ 4 ≤ min (hiL pl B) (job L j).2.2 - max (loL pl B) (job L j).2.1)
def asgdL (pl : PartL) (L : LInst) (q : ℕ) (cd : List (Option (ℕ × ℕ))) (B i : ℕ) : List ℕ :=
  (List.range L.2.length).filter fun k => cd.getD k none == some (B, i) && shortL pl L q k B
def sumP (L : LInst) (J : List ℕ) : ℕ := (J.map fun k => (job L k).1).sum
def testsL (pl : PartL) (L : LInst) (J : List ℕ) (B j : ℕ) : Bool :=
  decide (sumP L J ≤ hiL pl B - loL pl B) &&
  (!(decide (loL pl B < (job L j).2.2) && decide ((job L j).2.2 < hiL pl B)) ||
    decide (sumP L (J.filter fun k => decide ((job L k).2.2 ≤ (job L j).2.2)) ≤ (job L j).2.2 - loL pl B)) &&
  (!(decide (loL pl B < (job L j).2.1) && decide ((job L j).2.1 < hiL pl B)) ||
    decide (sumP L (J.filter fun k => decide ((job L j).2.1 ≤ (job L k).2.1)) ≤ hiL pl B - (job L j).2.1))
def survL (pl : PartL) (L : LInst) (q : ℕ) (cd : List (Option (ℕ × ℕ))) (B i : ℕ) : List ℕ :=
  (asgdL pl L q cd B i).filter (testsL pl L (asgdL pl L q cd B i) B)
def startL (pl : PartL) (L : LInst) (J : List ℕ) (B j : ℕ) : ℕ :=
  let G1 := J.filter fun k => decide (loL pl B < (job L k).2.2) && decide ((job L k).2.2 < hiL pl B)
  let G3 := J.filter fun k => decide (loL pl B < (job L k).2.1) && decide ((job L k).2.1 < hiL pl B)
  let G2 := J.filter fun k => !(G1.contains k) && !(G3.contains k)
  if G1.contains j then
    loL pl B + sumP L (G1.filter fun k => decide ((job L k).2.2 < (job L j).2.2) ||
      (decide ((job L k).2.2 = (job L j).2.2) && decide (k < j)))
  else if G3.contains j then
    hiL pl B - sumP L (G3.filter fun k => decide ((job L j).2.1 < (job L k).2.1) ||
      (decide ((job L k).2.1 = (job L j).2.1) && decide (j ≤ k)))
  else loL pl B + sumP L G1 + sumP L (G2.filter fun k => decide (k < j))
def outS (pl : PartL) (L : LInst) (q : ℕ) (cd : List (Option (ℕ × ℕ))) : LSched :=
  (List.range L.2.length).filterMap fun j =>
    match cd.getD j none with
    | none => none
    | some (B, i) => if (survL pl L q cd B i).contains j then
        some (j, i, startL pl L (survL pl L q cd B i) B j) else none
def D0 (d : OutL) : ℕ := szOut d + 1
def codesH (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (d : OutL) (L : LInst)
    (q fuel : ℕ) (hist : List ℕ) : List (Option (ℕ × ℕ)) :=
  (List.range L.2.length).map fun j =>
    extS wit pl L fuel j (foldJ (mkPre pl d L q) j (segJ (D0 d) j hist))
def glAlg (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched)
    (x : (PartL × OutL) × LInst × (ℕ × ℕ × ℕ) × List Bool) : LSched :=
  outS x.1.1 x.2.1 x.2.2.1.1 (codesH wit x.1.1 x.1.2 x.2.1 x.2.2.1.1 x.2.2.1.2.1
    (runSeq (wtJ (D0 x.1.2) (Wj (mkPre x.1.1 x.1.2 x.2.1 x.2.2.1.1))) x.2.2.1.2.2
      (x.2.1.2.length * D0 x.1.2) [] x.2.2.2))
end CoordBoundaries.Throughput.GLOB
end
section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
noncomputable def Ev (wts : St → List ℕ) (step : St → ℕ → St) (g : St → ℝ) : ℕ → St → ℝ
  | 0, s => g s
  | f + 1, s => ∑ i ∈ Finset.range (wts s).length,
      ((wts s).getD i 0 : ℝ) / ((wts s).sum : ℝ) * Ev wts step g f (step s i)
theorem iS_fold (wts : St → List ℕ) (step : St → ℕ → St) (g : St → ℝ) (s00 : St) :
    ∀ T hist, idealSeq (fun l => wts (l.foldl step s00)) (fun l => g (l.foldl step s00)) T hist =
      Ev wts step g T (hist.foldl step s00) := by
  intro T
  induction T with
  | zero => intro hist; rfl
  | succ T ih =>
    intro hist
    simp only [idealSeq, Ev, ih, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem idx_sum {α : Type*} (l : List α) (w : α → ℕ) (S : ℝ) (φ : α → ℝ) (d : α) :
    ∑ i ∈ Finset.range l.length, (((l.map w).getD i 0 : ℕ) : ℝ) / S * φ (l.getD i d) =
      (l.map fun x => (w x : ℝ) / S * φ x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    ring
theorem Ev_const_state (wts : St → List ℕ) (step : St → ℕ → St) (g : St → ℝ) (s : St)
    (hw : wts s = [1]) (hs : step s 0 = s) : ∀ f, Ev wts step g f s = g s := by
  intro f
  induction f with
  | zero => rfl
  | succ f ih => simp [Ev, hw, hs, ih]
def stOf (d : OutL) (B si : ℕ) : StL := (d.2.2.1.getD B []).getD si ([], (0, 0), [])
section Mach
variable (pl : PartL) (d : OutL) (L : LInst) (q : ℕ)
theorem getD_mem {α : Type*} (l : List α) (i : ℕ) (x : α) : l.getD i x ∈ l ∨ l.getD i x = x := by
  by_cases h : i < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; rw [List.getD_eq_default _ _ (by omega)]
theorem dagI_eq (B si : ℕ) : dagI (mkPre pl d L q) B si = (stOf d B si).2.2.map (iarc (dProd d)) := by
  unfold dagI mkPre idags stOf
  simp only
  have h1 : (d.2.2.1.map fun bl => bl.map fun st => (massPos st.2.1, st.2.2.map (iarc (dProd d)))).getD B [] =
      (d.2.2.1.getD B []).map fun st => (massPos st.2.1, st.2.2.map (iarc (dProd d))) := by
    rw [show ([] : List (Bool × List IArc)) = ([] : List StL).map
      (fun st => (massPos st.2.1, st.2.2.map (iarc (dProd d)))) from rfl, List.getD_map]
  rw [h1]
  have h2 : ((d.2.2.1.getD B []).map fun st => (massPos st.2.1, st.2.2.map (iarc (dProd d)))).getD si
      (false, []) = (fun st : StL => (massPos st.2.1, st.2.2.map (iarc (dProd d))))
        ((d.2.2.1.getD B []).getD si ([], (0, 0), [])) := by
    rw [show ((false, []) : Bool × List IArc) = (fun st : StL => (massPos st.2.1, st.2.2.map (iarc (dProd d))))
      ([], (0, 0), []) from rfl, List.getD_map]
  rw [h2]
theorem mem_arc (B si : ℕ) (a : WArc) (ha : a ∈ (stOf d B si).2.2) :
    ∃ bl ∈ d.2.2.1, ∃ st ∈ bl, a ∈ st.2.2 := by
  unfold stOf at ha
  rcases getD_mem d.2.2.1 B [] with h1 | h1
  · rcases getD_mem (d.2.2.1.getD B []) si ([], (0, 0), []) with h2 | h2
    · exact ⟨_, h1, _, h2, ha⟩
    · rw [h2] at ha; simp at ha
  · rw [h1] at ha; simp at ha
theorem dProd_pos : 0 < dProd d := by
  unfold dProd
  apply List.prod_pos
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, _, _, _, a, _, rfl⟩ := hx
  exact lt_max_of_lt_right one_pos
theorem iw_real (B si : ℕ) (a : WArc) (ha : a ∈ (stOf d B si).2.2) :
    (iw (dProd d) a : ℝ) = dProd d * wOf a := by
  unfold iw wOf qOf
  by_cases h0 : a.2.2.2.2 = 0
  · simp [h0]
  · rw [if_neg h0]
    obtain ⟨bl, hbl, st, hst, ha'⟩ := mem_arc d B si a ha
    have hdvd : a.2.2.2.2 ∣ dProd d := by
      have : max a.2.2.2.2 1 ∣ dProd d := by
        unfold dProd
        apply List.dvd_prod
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨bl, hbl, st, hst, a, ha', rfl⟩
      rwa [max_eq_left (by omega)] at this
    rw [Nat.cast_mul, Nat.cast_div hdvd (by exact_mod_cast h0)]
    field_simp
theorem wsI_filter_real (B si : ℕ) (p : WArc → Bool) :
    (((wsI (((stOf d B si).2.2.filter p).map (iarc (dProd d)))).sum : ℕ) : ℝ) =
      dProd d * (((stOf d B si).2.2.filter p).map wOf).sum := by
  unfold wsI
  rw [List.map_map, Nat.cast_list_sum, List.map_map, lsum_mul]
  apply congrArg List.sum; apply List.map_congr_left; intro a ha
  exact iw_real d B si a (List.mem_of_mem_filter ha)
theorem outI_eq (G : WDag) (D v : ℕ) : outI (G.map (iarc D)) v = (G.filter fun a => a.1 == v).map (iarc D) := by
  unfold outI; rw [List.filter_map]; rfl
theorem inI_eq (G : WDag) (D u : ℕ) : inI (G.map (iarc D)) u = (G.filter fun a => a.2.1 == u).map (iarc D) := by
  unfold inI; rw [List.filter_map]; rfl
theorem outsum_real (B si v : ℕ) :
    (((wsI (outI (dagI (mkPre pl d L q) B si) v)).sum : ℕ) : ℝ) = dProd d * outW (stOf d B si).2.2 v := by
  rw [dagI_eq, outI_eq, wsI_filter_real]; rfl
theorem insum_real (B si u : ℕ) :
    (((wsI (inI (dagI (mkPre pl d L q) B si) u)).sum : ℕ) : ℝ) = dProd d * inW (stOf d B si).2.2 u := by
  rw [dagI_eq, inI_eq, wsI_filter_real]; rfl
theorem wts_done (j : ℕ) (s : St) (h : 3 ≤ s.1) : wtsS (mkPre pl d L q) j s = [1] := by
  unfold wtsS; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem step_done (j : ℕ) (s : St) (h : 3 ≤ s.1) (i : ℕ) : stepS (mkPre pl d L q) j s i = s := by
  unfold stepS; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem Ev_done (j : ℕ) (g : St → ℝ) (s : St) (h : 3 ≤ s.1) (f : ℕ) :
    Ev (wtsS (mkPre pl d L q) j) (stepS (mkPre pl d L q) j) g f s = g s :=
  Ev_const_state _ _ _ _ (wts_done pl d L q j s h) (step_done pl d L q j s h 0) f
theorem settleF_two (B si v ah : ℕ) (lb : List ℕ) (ct : ℕ) :
    settleF (mkPre pl d L q) (mkS 2 B si v ah lb ct) =
      if (stOf d B si).2.2.length - 1 ≤ ct ∨ outW (stOf d B si).2.2 v = 0 then mkS 3 B si v ah lb ct
      else mkS 2 B si v ah lb ct := by
  have hs : ((wsI (outI (dagI (mkPre pl d L q) B si) v)).sum = 0) ↔ outW (stOf d B si).2.2 v = 0 := by
    have h := outsum_real pl d L q B si v
    have hD : (0 : ℝ) < dProd d := by exact_mod_cast dProd_pos d
    constructor
    · intro h0
      have h' : (dProd d : ℝ) * outW (stOf d B si).2.2 v = 0 := by rw [← h, h0]; simp
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd h hD.ne'
      · exact h
    · intro h0; rw [h0, mul_zero] at h; exact_mod_cast h
  have hl : (dagI (mkPre pl d L q) B si).length = (stOf d B si).2.2.length := by rw [dagI_eq]; simp
  unfold settleF
  simp only [mkS, hl, hs, true_and]
theorem settleB_ne1 (pre : Pre) (j : ℕ) (s : St) (h : s.1 ≠ 1) : settleB pre j s = s := by
  unfold settleB; rw [if_neg h]
theorem Ev_fwd (j B si : ℕ) (g : St → ℝ) (gD : List ℕ → ℝ)
    (hg3 : ∀ si' nd ah lb ct, g (mkS 3 B si' nd ah lb ct) = gD lb) :
    ∀ r ct v ah lb f, ct + r = (stOf d B si).2.2.length - 1 → r ≤ f →
      Ev (wtsS (mkPre pl d L q) j) (stepS (mkPre pl d L q) j) g f
        (settleF (mkPre pl d L q) (mkS 2 B si v ah lb ct)) =
        wsum (stOf d B si).2.2 r v (fun l => gD (lb ++ l)) := by
  intro r
  induction r with
  | zero =>
    intro ct v ah lb f hN hf
    rw [settleF_two, if_pos (Or.inl (by omega)), Ev_done pl d L q j g _ (by simp [mkS]), hg3,
      wsum_zero, List.append_nil]
  | succ r ih =>
    intro ct v ah lb f hN hf
    by_cases hz : outW (stOf d B si).2.2 v = 0
    · rw [settleF_two, if_pos (Or.inr hz), Ev_done pl d L q j g _ (by simp [mkS]), hg3,
        wsum_succ, if_pos hz, List.append_nil]
    rw [settleF_two, if_neg (by push Not; exact ⟨by omega, hz⟩)]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    set G := (stOf d B si).2.2 with hG
    set l := outI (dagI (mkPre pl d L q) B si) v with hl
    have hD : (0 : ℝ) < dProd d := by exact_mod_cast dProd_pos d
    have hsum : (((wsI l).sum : ℕ) : ℝ) = dProd d * outW G v := outsum_real pl d L q B si v
    have hne : (wsI l).sum ≠ 0 := by
      intro h0
      have h' : (dProd d : ℝ) * outW G v = 0 := by rw [← hsum, h0]; simp
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd h hD.ne'
      · exact hz h
    have hw : wtsS (mkPre pl d L q) j (mkS 2 B si v ah lb ct) = l.map fun a => a.2.2.2 := by
      dsimp only [wtsS, nz, mkS]
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl, if_neg hne]; rfl
    have hst : ∀ i, stepS (mkPre pl d L q) j (mkS 2 B si v ah lb ct) i =
        settleF (mkPre pl d L q) (mkS 2 B si (l.getD i dArc).2.1 ah (lb ++ (l.getD i dArc).2.2.1.toList) (ct + 1)) := by
      intro i
      dsimp only [stepS, settle, mkS]
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl, settleB_ne1 _ _ _ (by simp)]
    rw [Ev, hw]
    simp only [hst]
    have hih : ∀ x : IArc, Ev (wtsS (mkPre pl d L q) j) (stepS (mkPre pl d L q) j) g f'
        (settleF (mkPre pl d L q) (mkS 2 B si x.2.1 ah (lb ++ x.2.2.1.toList) (ct + 1))) =
        wsum G r x.2.1 (fun l' => gD (lb ++ x.2.2.1.toList ++ l')) :=
      fun x => ih (ct + 1) x.2.1 ah _ f' (by omega) (by omega)
    simp only [hih]
    have hsum' : (((l.map fun a => a.2.2.2).sum : ℕ) : ℝ) = dProd d * outW G v := hsum
    rw [show (l.map fun a => a.2.2.2).length = l.length by simp]
    rw [idx_sum l (fun a => a.2.2.2) _ (fun x => wsum G r x.2.1 (fun l' => gD (lb ++ x.2.2.1.toList ++ l'))) dArc]
    rw [hsum', hl, dagI_eq, outI_eq, List.map_map, lsum_filter, wsum_succ, if_neg hz]
    apply congrArg List.sum; apply List.map_congr_left; intro a ha
    simp only [beq_iff_eq, Function.comp_def, iarc]
    split_ifs
    · rw [iw_real d B si a ha]
      simp only [List.append_assoc]
      field_simp
    · rfl
theorem settleF_ne2 (pre : Pre) (s : St) (h : s.1 ≠ 2) : settleF pre s = s := by
  unfold settleF; rw [if_neg (by tauto)]
theorem settleB_one (j B si u ah : ℕ) (lb : List ℕ) (ct : ℕ) :
    settleB (mkPre pl d L q) j (mkS 1 B si u ah lb ct) =
      if u = 0 then mkS 2 B si ah 0 (lb ++ [j]) ct
      else if (stOf d B si).2.2.length - 1 ≤ ct ∨ inW (stOf d B si).2.2 u = 0 then mkS 4 B si u ah lb ct
      else mkS 1 B si u ah lb ct := by
  have hs : ((wsI (inI (dagI (mkPre pl d L q) B si) u)).sum = 0) ↔ inW (stOf d B si).2.2 u = 0 := by
    have h := insum_real pl d L q B si u
    have hD : (0 : ℝ) < dProd d := by exact_mod_cast dProd_pos d
    constructor
    · intro h0
      have h' : (dProd d : ℝ) * inW (stOf d B si).2.2 u = 0 := by rw [← h, h0]; simp
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd h hD.ne'
      · exact h
    · intro h0; rw [h0, mul_zero] at h; exact_mod_cast h
  have hl : (dagI (mkPre pl d L q) B si).length = (stOf d B si).2.2.length := by rw [dagI_eq]; simp
  unfold settleB
  simp only [mkS, hl, hs, if_true]
theorem Ev_bk (j B si : ℕ) (g : St → ℝ) (gD : List ℕ → ℝ) (gF : ℝ)
    (hg3 : ∀ si' nd ah lb ct, g (mkS 3 B si' nd ah lb ct) = gD lb)
    (hg4 : ∀ B' si' nd ah lb ct, g (mkS 4 B' si' nd ah lb ct) = gF) :
    ∀ r ct u ah lb f, ct + r = (stOf d B si).2.2.length - 1 → r ≤ f →
      Ev (wtsS (mkPre pl d L q) j) (stepS (mkPre pl d L q) j) g f
        (settle (mkPre pl d L q) j (mkS 1 B si u ah lb ct)) =
        bkS (stOf d B si).2.2 r u (fun l k => wsum (stOf d B si).2.2 (r - k) ah
          (fun l2 => gD (l ++ lb ++ j :: l2))) gF := by
  have hzero : ∀ r ct ah lb f, ct + r = (stOf d B si).2.2.length - 1 → r ≤ f →
      Ev (wtsS (mkPre pl d L q) j) (stepS (mkPre pl d L q) j) g f
        (settle (mkPre pl d L q) j (mkS 1 B si 0 ah lb ct)) =
        bkS (stOf d B si).2.2 r 0 (fun l k => wsum (stOf d B si).2.2 (r - k) ah
          (fun l2 => gD (l ++ lb ++ j :: l2))) gF := by
    intro r ct ah lb f hN hf
    unfold settle
    rw [settleB_one, if_pos rfl, Ev_fwd pl d L q j B si g gD hg3 r ct ah 0 _ f hN hf]
    have : bkS (stOf d B si).2.2 r 0 (fun l k => wsum (stOf d B si).2.2 (r - k) ah
        (fun l2 => gD (l ++ lb ++ j :: l2))) gF =
        wsum (stOf d B si).2.2 (r - 0) ah (fun l2 => gD ([] ++ lb ++ j :: l2)) := by
      cases r <;> simp [bkS]
    rw [this]; simp
  intro r
  induction r with
  | zero =>
    intro ct u ah lb f hN hf
    by_cases hu : u = 0
    · subst hu; exact hzero 0 ct ah lb f hN hf
    unfold settle
    rw [settleB_one, if_neg hu, if_pos (Or.inl (by omega)), settleF_ne2 _ _ (by simp [mkS]),
      Ev_done pl d L q j g _ (by simp [mkS]), hg4]
    simp [bkS, hu]
  | succ r ih =>
    intro ct u ah lb f hN hf
    by_cases hu : u = 0
    · subst hu; exact hzero (r + 1) ct ah lb f hN hf
    by_cases hz : inW (stOf d B si).2.2 u = 0
    · unfold settle
      rw [settleB_one, if_neg hu, if_pos (Or.inr hz), settleF_ne2 _ _ (by simp [mkS]),
        Ev_done pl d L q j g _ (by simp [mkS]), hg4]
      simp [bkS, hu, hz]
    unfold settle
    rw [settleB_one, if_neg hu, if_neg (by push Not; exact ⟨by omega, hz⟩), settleF_ne2 _ _ (by simp [mkS])]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    set G := (stOf d B si).2.2 with hG
    set l := inI (dagI (mkPre pl d L q) B si) u with hl
    have hD : (0 : ℝ) < dProd d := by exact_mod_cast dProd_pos d
    have hsum : (((wsI l).sum : ℕ) : ℝ) = dProd d * inW G u := insum_real pl d L q B si u
    have hne : (wsI l).sum ≠ 0 := by
      intro h0
      have h' : (dProd d : ℝ) * inW G u = 0 := by rw [← hsum, h0]; simp
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd h hD.ne'
      · exact hz h
    have hw : wtsS (mkPre pl d L q) j (mkS 1 B si u ah lb ct) = l.map fun a => a.2.2.2 := by
      dsimp only [wtsS, nz, mkS]
      rw [if_neg (by decide), if_pos rfl, if_neg hne]; rfl
    have hst : ∀ i, stepS (mkPre pl d L q) j (mkS 1 B si u ah lb ct) i =
        settle (mkPre pl d L q) j (mkS 1 B si (l.getD i dArc).1 ah ((l.getD i dArc).2.2.1.toList ++ lb) (ct + 1)) := by
      intro i
      dsimp only [stepS, mkS]
      rw [if_neg (by decide), if_pos rfl]
    rw [Ev, hw]
    simp only [hst]
    have hih : ∀ x : IArc, Ev (wtsS (mkPre pl d L q) j) (stepS (mkPre pl d L q) j) g f'
        (settle (mkPre pl d L q) j (mkS 1 B si x.1 ah (x.2.2.1.toList ++ lb) (ct + 1))) =
        bkS G r x.1 (fun l' k => wsum G (r - k) ah (fun l2 => gD (l' ++ (x.2.2.1.toList ++ lb) ++ j :: l2))) gF :=
      fun x => ih (ct + 1) x.1 ah _ f' (by omega) (by omega)
    simp only [hih]
    have hsum' : (((l.map fun a => a.2.2.2).sum : ℕ) : ℝ) = dProd d * inW G u := hsum
    rw [show (l.map fun a => a.2.2.2).length = l.length by simp]
    rw [idx_sum l (fun a => a.2.2.2) _ (fun x => bkS G r x.1 (fun l' k => wsum G (r - k) ah
      (fun l2 => gD (l' ++ (x.2.2.1.toList ++ lb) ++ j :: l2))) gF) dArc]
    rw [hsum', hl, dagI_eq, inI_eq, List.map_map, lsum_filter]
    rw [bkS, if_neg hu, if_neg hz]
    apply congrArg List.sum; apply List.map_congr_left; intro a ha
    simp only [beq_iff_eq, Function.comp_def, iarc]
    split_ifs
    · rw [iw_real d B si a ha]
      have hK : (fun l' k => wsum G (r + 1 - (k + 1)) ah
          (fun l2 => gD (l' ++ a.2.2.1.toList ++ lb ++ j :: l2))) =
          (fun l' k => wsum G (r - k) ah (fun l2 => gD (l' ++ (a.2.2.1.toList ++ lb) ++ j :: l2))) := by
        funext l' k; rw [Nat.add_sub_add_right]; simp only [List.append_assoc]
      rw [hK]
      field_simp
    · rfl
theorem stOf_len_le (B si : ℕ) : (stOf d B si).2.2.length ≤ szOut d := by
  unfold stOf szOut
  rcases getD_mem d.2.2.1 B [] with h1 | h1
  · rcases getD_mem (d.2.2.1.getD B []) si ([], (0, 0), []) with h2 | h2
    · have hA : (d.2.2.1.getD B [] |>.getD si ([], (0, 0), [])).2.2.length + 1 ≤
          ((d.2.2.1.getD B []).map fun st => st.2.2.length + 1).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨_, h2, rfl⟩)
      have hB : ((d.2.2.1.getD B []).map fun st => st.2.2.length + 1).sum ≤
          (d.2.2.1.map fun bl => (bl.map fun st => st.2.2.length + 1).sum).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨_, h1, rfl⟩)
      omega
    · rw [h2]; simp
  · rw [h1]; simp
abbrev Cand := ℕ × ℕ × ℕ × ℕ × ℕ
theorem w0_sum (j : ℕ) (hle : ((candsI (mkPre pl d L q) j).map fun c => c.2.2.2.2).sum ≤ q * dProd d) :
    (w0 (mkPre pl d L q) j).sum = q * dProd d := by
  unfold w0 mkPre; simp only [List.sum_cons]; unfold mkPre at hle; omega
theorem Ev_choose (j : ℕ) (g : St → ℝ) (gD : ℕ → List ℕ → ℝ) (gF : ℝ)
    (hg3 : ∀ B si nd ah lb ct, g (mkS 3 B si nd ah lb ct) = gD B lb)
    (hg4 : ∀ B si nd ah lb ct, g (mkS 4 B si nd ah lb ct) = gF)
    (hQ : 0 < q * dProd d)
    (hle : ((candsI (mkPre pl d L q) j).map fun c => c.2.2.2.2).sum ≤ q * dProd d) :
    Ev (wtsS (mkPre pl d L q) j) (stepS (mkPre pl d L q) j) g (D0 d) s0 =
      ((q * dProd d - ((candsI (mkPre pl d L q) j).map fun c => c.2.2.2.2).sum : ℕ) : ℝ) /
          (q * dProd d : ℕ) * gF +
        ((candsI (mkPre pl d L q) j).map fun c => (c.2.2.2.2 : ℝ) / (q * dProd d : ℕ) *
          bkS (stOf d c.1 c.2.1).2.2 ((stOf d c.1 c.2.1).2.2.length - 1) c.2.2.1
            (fun l k => wsum (stOf d c.1 c.2.1).2.2 ((stOf d c.1 c.2.1).2.2.length - 1 - k) c.2.2.2.1
              (fun l2 => gD c.1 (l ++ j :: l2))) gF).sum := by
  set cs := candsI (mkPre pl d L q) j with hcs
  have hws : (w0 (mkPre pl d L q) j).sum = q * dProd d := w0_sum pl d L q j hle
  have hw : wtsS (mkPre pl d L q) j s0 = w0 (mkPre pl d L q) j := by
    dsimp only [wtsS, s0, mkS, nz]; rw [if_pos rfl, if_neg (by omega)]
  unfold D0
  rw [Ev, hw, hws]
  have hlen : (w0 (mkPre pl d L q) j).length = cs.length + 1 := by unfold w0; simp [hcs]
  rw [hlen, Finset.sum_range_succ']
  have h0 : stepS (mkPre pl d L q) j s0 0 = mkS 4 0 0 0 0 [] 0 := by
    dsimp only [stepS, s0, mkS]; rw [if_pos rfl, if_pos rfl]
  have hr : ∀ r, stepS (mkPre pl d L q) j s0 (r + 1) =
      settle (mkPre pl d L q) j (mkS 1 (cs.getD r (0, 0, 0, 0, 0)).1 (cs.getD r (0, 0, 0, 0, 0)).2.1
        (cs.getD r (0, 0, 0, 0, 0)).2.2.1 (cs.getD r (0, 0, 0, 0, 0)).2.2.2.1 [] 0) := by
    intro r; dsimp only [stepS, s0, mkS]; rw [if_pos rfl, if_neg (by omega)]; rfl
  simp only [hr, h0]
  rw [Ev_done pl d L q j g _ (by simp [mkS]), hg4]
  have hbk : ∀ c : Cand, Ev (wtsS (mkPre pl d L q) j) (stepS (mkPre pl d L q) j) g (szOut d)
      (settle (mkPre pl d L q) j (mkS 1 c.1 c.2.1 c.2.2.1 c.2.2.2.1 [] 0)) =
      bkS (stOf d c.1 c.2.1).2.2 ((stOf d c.1 c.2.1).2.2.length - 1) c.2.2.1
        (fun l k => wsum (stOf d c.1 c.2.1).2.2 ((stOf d c.1 c.2.1).2.2.length - 1 - k) c.2.2.2.1
          (fun l2 => gD c.1 (l ++ j :: l2))) gF := by
    intro c
    have := Ev_bk pl d L q j c.1 c.2.1 g (gD c.1) gF (fun si nd ah lb ct => hg3 c.1 si nd ah lb ct) hg4
      ((stOf d c.1 c.2.1).2.2.length - 1) 0 c.2.2.1 c.2.2.2.1 [] (szOut d) (by omega)
      (by have := stOf_len_le d c.1 c.2.1; omega)
    simpa using this
  simp only [hbk]
  have hg0 : ((w0 (mkPre pl d L q) j).getD 0 0 : ℕ) = q * dProd d - (cs.map fun c => c.2.2.2.2).sum := by
    unfold w0; simp [hcs, mkPre]
  have hgs : ∀ r, (w0 (mkPre pl d L q) j).getD (r + 1) 0 = (cs.map fun c => c.2.2.2.2).getD r 0 := by
    intro r; unfold w0; simp [hcs]
  simp only [hgs, hg0]
  rw [idx_sum cs (fun c => c.2.2.2.2) _ (fun c : Cand => bkS (stOf d c.1 c.2.1).2.2
    ((stOf d c.1 c.2.1).2.2.length - 1) c.2.2.1
      (fun l k => wsum (stOf d c.1 c.2.1).2.2 ((stOf d c.1 c.2.1).2.2.length - 1 - k) c.2.2.2.1
        (fun l2 => gD c.1 (l ++ j :: l2))) gF) (0, 0, 0, 0, 0)]
  ring
theorem idags_getB (B : ℕ) : (idags d).getD B [] =
    (d.2.2.1.getD B []).map fun st => (massPos st.2.1, st.2.2.map (iarc (dProd d))) := by
  unfold idags
  rw [show ([] : List (Bool × List IArc)) = ([] : List StL).map
    (fun st => (massPos st.2.1, st.2.2.map (iarc (dProd d)))) from rfl, List.getD_map]
theorem idags_get (B si : ℕ) : ((idags d).getD B []).getD si (false, []) =
    (massPos (stOf d B si).2.1, (stOf d B si).2.2.map (iarc (dProd d))) := by
  rw [idags_getB]
  rw [show ((false, []) : Bool × List IArc) = (fun st : StL => (massPos st.2.1, st.2.2.map (iarc (dProd d))))
      ([], (0, 0), []) from rfl, List.getD_map]
  rfl
theorem cands_sum (j : ℕ) (Φ : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ((candsI (mkPre pl d L q) j).map fun c => (c.2.2.2.2 : ℝ) * Φ c.1 c.2.1 c.2.2.1 c.2.2.2.1).sum =
      if ((List.range L.2.length).map (globL pl L)).getD j false = true then
        ((List.range d.2.2.1.length).map fun B =>
          ((List.range (d.2.2.1.getD B []).length).map fun si =>
            if massPos (stOf d B si).2.1 = true then
              ((stOf d B si).2.2.map fun a => if a.2.2.1 = some j then
                (((q - 2) * iw (dProd d) a : ℕ) : ℝ) * Φ B si a.1 a.2.1 else 0).sum
            else 0).sum).sum
      else 0 := by
  have hp1 : (mkPre pl d L q).2.2.1 = (List.range L.2.length).map (globL pl L) := rfl
  have hp2 : (mkPre pl d L q).2.1 = q - 2 := rfl
  have hp3 : (mkPre pl d L q).2.2.2 = idags d := rfl
  unfold candsI
  rw [hp1, hp2, hp3]
  by_cases hg : ((List.range L.2.length).map (globL pl L)).getD j false = true
  · rw [if_pos hg, if_pos hg, lsum_flatMap]
    have hlen : (idags d).length = d.2.2.1.length := by unfold idags; simp
    rw [hlen]
    apply congrArg List.sum; apply List.map_congr_left; intro B _
    rw [lsum_flatMap]
    have hlen2 : ((idags d).getD B []).length = (d.2.2.1.getD B []).length := by rw [idags_getB]; simp
    rw [hlen2]
    apply congrArg List.sum; apply List.map_congr_left; intro si _
    rw [idags_get]
    simp only
    split_ifs with hm
    · rw [List.map_map, List.filter_map, List.map_map, lsum_filter]
      apply congrArg List.sum; apply List.map_congr_left; intro a _
      simp [iarc, Function.comp_def]
    · simp
  · rw [if_neg hg, if_neg hg]; simp
end Mach
end CoordBoundaries.Throughput.GLOB
end
section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
theorem mem_jobsF {n : ℕ} (l : List ℕ) (j : Fin n) : j ∈ jobsF n l ↔ (j : ℕ) ∈ l := by
  unfold jobsF
  simp only [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hx'⟩
    split_ifs at hx' with h
    · cases hx'; exact hx
  · intro h; exact ⟨j, h, by simp⟩
theorem pw_lt_of {l : List ℕ} (h1 : l.Pairwise (· ≤ ·)) (h2 : l.Nodup) : l.Pairwise (· < ·) :=
  (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2
theorem canon_eq (n : ℕ) (l : List ℕ) : canon n l = jl (jobsF n l) := by
  unfold canon jl
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact pw_lt_of (List.pairwise_insertionSort _ _)
      ((List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _))
  · have h1 := Finset.pairwise_sort (jobsF n l) (· ≤ ·)
    have h2 := Finset.sort_nodup (jobsF n l) (· ≤ ·)
    have h3 : (Finset.sort (jobsF n l) (· ≤ ·)).Pairwise (· < ·) :=
      (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2
    exact h3.map _ (fun a b h => h)
  · intro x
    simp only [List.mem_insertionSort, List.mem_dedup, List.mem_filter, List.mem_map,
      Finset.mem_sort, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, (mem_jobsF l ⟨x, h2⟩).2 h1, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨(mem_jobsF l y).1 hy, y.2⟩
theorem range_getD_sum {α : Type*} (l : List α) (x : α) (f : α → ℝ) :
    ((List.range l.length).map fun i => f (l.getD i x)).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.sum_cons]
theorem lsum_finset_comm {α β : Type*} (l : List α) (s : Finset β) (f : α → β → ℝ) :
    (l.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (l.map fun a => f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]
theorem wsum_group (G : WDag) (n : ℕ) (φ : Finset (Fin n) → ℝ) :
    wsum G G.length 0 (fun l => φ (jobsF n l)) = ∑ C, walkLaw n G C * φ C := by
  unfold wsum walkLaw
  have : ∀ w : List ℕ × ℝ, w.2 * φ (jobsF n w.1) =
      ∑ C, (if jobsF n w.1 = C then w.2 else 0) * φ C := by
    intro w
    rw [Finset.sum_eq_single (jobsF n w.1)]
    · simp
    · intro C _ hC; simp [Ne.symm hC]
    · simp
  rw [lsum_congr _ _ _ (fun w _ => this w), lsum_finset_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [lsum_filter, ← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro w _
  by_cases h : jobsF n w.1 = C <;> simp [h]
theorem qOf_nonneg (m : ℕ × ℕ) : 0 ≤ qOf m := by unfold qOf; positivity
theorem massPos_iff (m : ℕ × ℕ) : massPos m = true ↔ 0 < qOf m := by
  unfold massPos qOf
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; positivity
  · intro h
    by_contra hc
    push Not at hc
    by_cases h1 : m.1 = 0
    · rw [h1] at h; simp at h
    · have : m.2 = 0 := by omega
      rw [this] at h; simp at h
section State
variable {I : Instance} {P : Partition I.T} {K : ℕ} {d : OutL} (hB : BlkOK I P K d)
include hB
theorem st_facts (B : Fin P.len) (st : StL) (hst : st ∈ d.2.2.1.getD B []) :
    FlowOK st.2.2 ∧ qOf st.2.1 = outW st.2.2 0 ∧
      (0 < qOf st.2.1 → ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
        walkLaw I.n st.2.2 C = labW st.2.2 j / qOf st.2.1) := by
  obtain ⟨h1, h2, h3, h4⟩ := (hB.2.2.2.2 B).2.2.2 st hst
  exact ⟨h1, h2, fun hp => (h4 hp).2⟩
theorem st_marg (B : Fin P.len) (st : StL) (hst : st ∈ d.2.2.1.getD B []) (hp : 0 < qOf st.2.1)
    (j : Fin I.n) : wsum st.2.2 st.2.2.length 0 (fun l => if (j : ℕ) ∈ l then 1 else 0) =
      labW st.2.2 j / outW st.2.2 0 := by
  obtain ⟨_, hq, hm⟩ := st_facts hB B st hst
  have := wsum_group st.2.2 I.n (fun C => if j ∈ C then 1 else 0)
  simp only [mem_jobsF] at this
  rw [this, ← hq, ← hm hp j, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  split_ifs <;> simp
theorem st_term (B : Fin P.len) (st : StL) (hst : st ∈ d.2.2.1.getD B []) (j : Fin I.n)
    (φ : Finset (Fin I.n) → ℝ) :
    (if massPos st.2.1 = true then (st.2.2.map fun a => if a.2.2.1 = some (j : ℕ) then
      wOf a * bk st.2.2 0 (st.2.2.length - 1) a.1 (fun l k => wsum st.2.2 (st.2.2.length - 1 - k) a.2.1
        (fun l2 => φ (jobsF I.n (l ++ (j : ℕ) :: l2)))) else 0).sum else 0) =
      qOf st.2.1 * ∑ C, walkLaw I.n st.2.2 C * (if j ∈ C then φ C else 0) := by
  split_ifs with hm
  · have hp := (massPos_iff _).1 hm
    obtain ⟨⟨hG, hC⟩, hq, _⟩ := st_facts hB B st hst
    have hpos : 0 < outW st.2.2 0 := hq ▸ hp
    have hne : st.2.2 ≠ [] := by intro h; rw [h] at hpos; simp [outW] at hpos
    have hN : st.2.2.length - 1 + 1 = st.2.2.length := by
      have := List.length_pos_of_ne_nil hne; omega
    have hmarg := st_marg hB B st hst hp j
    rw [← hN] at hmarg
    have hD := decomp st.2.2 hG hC (j : ℕ) (st.2.2.length - 1) 0 (fun l => φ (jobsF I.n l))
    rw [← hD, (cnt_ind st.2.2 hG hC (j : ℕ) _ hpos hmarg).1, hN, ← hq]
    congr 1
    have := wsum_group st.2.2 I.n (fun C => if j ∈ C then φ C else 0)
    rw [← this]
    unfold wsum
    apply congrArg List.sum; apply List.map_congr_left; intro w _
    simp only [mem_jobsF]; split_ifs <;> simp
  · have : qOf st.2.1 = 0 := le_antisymm (not_lt.1 (fun h => hm ((massPos_iff _).2 h))) (qOf_nonneg _)
    rw [this, zero_mul]
theorem st_mass (B : Fin P.len) (st : StL) (hst : st ∈ d.2.2.1.getD B []) (j : Fin I.n) :
    (if massPos st.2.1 = true then (st.2.2.map fun a => if a.2.2.1 = some (j : ℕ) then
      wOf a else 0).sum else 0) =
      qOf st.2.1 * ∑ C, walkLaw I.n st.2.2 C * (if j ∈ C then 1 else 0) := by
  split_ifs with hm
  · have hp := (massPos_iff _).1 hm
    obtain ⟨_, _, hmg⟩ := st_facts hB B st hst
    rw [← labW_eq]
    have : ∑ C, walkLaw I.n st.2.2 C * (if j ∈ C then (1 : ℝ) else 0) =
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C), walkLaw I.n st.2.2 C := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun C _ => ?_; split_ifs <;> simp
    rw [this, hmg hp j]; field_simp
  · have : qOf st.2.1 = 0 := le_antisymm (not_lt.1 (fun h => hm ((massPos_iff _).2 h))) (qOf_nonneg _)
    rw [this, zero_mul]
end State
end CoordBoundaries.Throughput.GLOB
end
section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
theorem len_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ∑ k ∈ Finset.range n, (if p k = true then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]
theorem lsum_range_fin (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f i) n]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem job_ofInst (I : Instance) (j : Fin I.n) : job (ofInst I) j = (I.p j, I.r j, I.d j) := by
  unfold job ofInst
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
theorem ofInst_len (I : Instance) : (ofInst I).2.length = I.n := by simp [ofInst]
def toO {I : Instance} {P : Partition I.T} (c : Option (ℕ × ℕ)) : Option (Fin P.len × Fin I.m) :=
  match c with
  | none => none
  | some (B, i) => if h : B < P.len ∧ i < I.m then some (⟨B, h.1⟩, ⟨i, h.2⟩) else none
def ext0 (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (L : LInst) (fuel j B : ℕ)
    (cl : List ℕ) : Option (ℕ × ℕ) :=
  if B < pl.2.length then
    match (wit (fuel, loL pl B, hiL pl B, cl, L)).find? (fun t => t.1 = j) with
    | none => none
    | some t => if t.2.1 < L.1 then some (B, t.2.1) else none
  else none
theorem extS_three (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (L : LInst) (fuel j B si nd ah : ℕ)
    (lb : List ℕ) (ct : ℕ) :
    extS wit pl L fuel j (mkS 3 B si nd ah lb ct) = ext0 wit pl L fuel j B (canon L.2.length lb) := by
  unfold extS ext0 mkS
  by_cases h : B < pl.2.length
  · rw [if_pos ⟨rfl, h⟩, if_pos h]; try rfl
  · rw [if_neg (fun h' => h h'.2), if_neg h]
theorem extS_four (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL) (L : LInst) (fuel j B si nd ah : ℕ)
    (lb : List ℕ) (ct : ℕ) : extS wit pl L fuel j (mkS 4 B si nd ah lb ct) = none := by
  unfold extS mkS; rw [if_neg (by simp)]
section Ctx
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hpl : PartOf pl P)
include hpl
theorem loL_eq (B : Fin P.len) : loL pl B = P.lo B := by
  unfold loL Partition.lo; have := hpl.2.2.1 B.castSucc; simpa using this
theorem hiL_eq (B : Fin P.len) : hiL pl B = P.hi B := by
  unfold hiL Partition.hi; have := hpl.2.2.1 B.succ; simpa using this
theorem blL_eq (j : Fin I.n) : blL pl (ofInst I) j = P.BL j := by
  unfold blL Partition.BL
  rw [len_filter_range, Finset.card_filter, hpl.1, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hiL_eq hpl k, job_ofInst]; simp
theorem brL_eq (j : Fin I.n) : brL pl (ofInst I) j = P.BR j := by
  unfold brL Partition.BR
  rw [len_filter_range, Finset.card_filter, hpl.1, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hiL_eq hpl k, job_ofInst]; simp
theorem globL_iff (j : Fin I.n) : globL pl (ofInst I) j = true ↔ P.IsGlobal j := by
  unfold globL Partition.IsGlobal
  rw [blL_eq hpl, brL_eq hpl]; simp
theorem toO_ext0 (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (fuel : ℕ) (j : Fin I.n) (B : Fin P.len)
    (cl : List ℕ) (B0 : Fin P.len) (i0 : Fin I.m) :
    toO (I := I) (P := P) (ext0 wit pl (ofInst I) fuel j B cl) = some (B0, i0) ↔
      B = B0 ∧ ∃ S, schedOf I (wit (fuel, P.lo B, P.hi B, cl, ofInst I)) j = some (i0, S) := by
  unfold ext0 schedOf
  rw [if_pos (by rw [hpl.1]; exact B.2), loL_eq hpl, hiL_eq hpl]
  rcases hf : (wit (fuel, P.lo B, P.hi B, cl, ofInst I)).find? (fun t => t.1 = (j : ℕ)) with _ | t
  · simp only [hf, toO]; simp
  · simp only [hf]
    by_cases hm : t.2.1 < I.m
    · have hm' : t.2.1 < (ofInst I).1 := hm
      rw [if_pos hm', dif_pos hm]
      simp only [toO, dif_pos (show (B : ℕ) < P.len ∧ t.2.1 < I.m from ⟨B.2, hm⟩)]
      constructor
      · intro h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        refine ⟨Fin.ext (by rw [← h.1]), t.2.2, ?_⟩
        rw [← h.2]
      · rintro ⟨rfl, S, hS⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hS ⊢
        refine ⟨trivial, ?_⟩
        exact hS.1
    · have hm' : ¬ t.2.1 < (ofInst I).1 := hm
      rw [if_neg hm', dif_neg hm]; simp [toO]
end Ctx
end CoordBoundaries.Throughput.GLOB
end
section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
theorem getD_range_map (n j : ℕ) (f : ℕ → Bool) (h : j < n) :
    ((List.range n).map f).getD j false = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
theorem wtsS_pos (pre : Pre) (j : ℕ) (s : St) : 0 < (wtsS pre j s).sum := by
  unfold wtsS nz
  split_ifs <;> (try simp) <;> omega
theorem stOf_of_mem {d : OutL} (B : ℕ) (st : StL) (hst : st ∈ d.2.2.1.getD B []) :
    ∃ si, stOf d B si = st := by
  obtain ⟨si, hsi, rfl⟩ := List.getElem_of_mem hst
  exact ⟨si, by unfold stOf; rw [List.getD_eq_getElem _ _ hsi]⟩
theorem iw_real' {d : OutL} (B : ℕ) (st : StL) (hst : st ∈ d.2.2.1.getD B []) (a : WArc) (ha : a ∈ st.2.2) :
    (iw (dProd d) a : ℝ) = dProd d * wOf a := by
  obtain ⟨si, rfl⟩ := stOf_of_mem B st hst
  exact iw_real d B si a ha
theorem nuJ_total {O : Type} [Fintype O] (D0 : ℕ) (W : ℕ → List ℕ → List ℕ) (e : ℕ → List ℕ → O)
    (j : ℕ) (hW : ∀ seg, 0 < (W j seg).sum) : ∑ o, nuJ D0 W e j o = 1 := by
  have h := iS_lin (Finset.univ : Finset O) (W j) (fun _ => (1 : ℝ))
    (fun o s => if e j s = o then 1 else 0) D0 []
  simp only [one_mul] at h
  unfold nuJ; rw [← h]
  have : (fun l => ∑ o, if e j l = o then (1 : ℝ) else 0) = fun _ => 1 := by
    funext l; simp [Finset.sum_ite_eq]
  rw [this]; exact iS_const (W j) hW 1 D0 []
section Main
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {d : OutL}
theorem blocks_sum (hB : BlkOK I P K d) (F : ℕ → StL → ℝ) (Ψ : Fin P.len → Finset (Fin I.n) → ℝ)
    (hF : ∀ B : Fin P.len, ∀ st ∈ d.2.2.1.getD B [],
      F B st = qOf st.2.1 * ∑ C, walkLaw I.n st.2.2 C * Ψ B C) :
    ((List.range d.2.2.1.length).map fun B =>
      ((List.range (d.2.2.1.getD B []).length).map fun si => F B (stOf d B si)).sum).sum =
      ∑ B : Fin P.len, ∑ C, xOf d B C * Ψ B C := by
  rw [hB.2.2.2.1, lsum_range_fin]
  refine Finset.sum_congr rfl fun B _ => ?_
  refine (range_getD_sum (d.2.2.1.getD B []) ([], (0, 0), []) (F B)).trans ?_
  rw [List.map_congr_left (hF B)]
  simp only [Finset.mul_sum]
  rw [lsum_finset_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold xOf
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum; apply List.map_congr_left; intro st _; ring
theorem F_mass (hB : BlkOK I P K d) (q : ℕ) (j : Fin I.n) (B : Fin P.len) (st : StL)
    (hst : st ∈ d.2.2.1.getD B []) :
    (if massPos st.2.1 = true then (st.2.2.map fun a => if a.2.2.1 = some (j : ℕ) then
        (((q - 2) * iw (dProd d) a : ℕ) : ℝ) * 1 else 0).sum else 0) =
      qOf st.2.1 * ∑ C, walkLaw I.n st.2.2 C *
        (((q - 2 : ℕ) : ℝ) * dProd d * (if j ∈ C then 1 else 0)) := by
  have h1 : (if massPos st.2.1 = true then (st.2.2.map fun a => if a.2.2.1 = some (j : ℕ) then
        (((q - 2) * iw (dProd d) a : ℕ) : ℝ) * 1 else 0).sum else 0) =
      ((q - 2 : ℕ) : ℝ) * dProd d * (if massPos st.2.1 = true then (st.2.2.map fun a =>
        if a.2.2.1 = some (j : ℕ) then wOf a else 0).sum else 0) := by
    split_ifs
    · rw [← List.sum_map_mul_left]
      apply congrArg List.sum; apply List.map_congr_left; intro a ha
      split_ifs
      · rw [Nat.cast_mul, iw_real' B st hst a ha]; ring
      · ring
    · ring
  rw [h1, st_mass hB B st hst j]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun C _ => by ring
theorem ysum_le (s : ConfigSol I P K) (hx : s.x = xOf d) (j : Fin I.n) :
    ∑ B : Fin P.len, ∑ C, xOf d B C * (if j ∈ C then (1 : ℝ) else 0) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (s.job_le j)
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← hx, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ (P.configs K B))
    (f := fun C => s.x B C * (if j ∈ C then (1 : ℝ) else 0))]
  · refine Finset.sum_congr rfl fun C _ => ?_; split_ifs <;> simp
  · intro C _ hC; rw [s.x_supp B C hC, zero_mul]
theorem ysum_nonneg (s : ConfigSol I P K) (hx : s.x = xOf d) (j : Fin I.n) :
    0 ≤ ∑ B : Fin P.len, ∑ C, xOf d B C * (if j ∈ C then (1 : ℝ) else 0) := by
  rw [← hx]
  refine Finset.sum_nonneg fun B _ => Finset.sum_nonneg fun C _ => ?_
  have := s.x_nonneg B C; split_ifs <;> simp [this]
theorem cand_le (hB : BlkOK I P K d) (s : ConfigSol I P K) (hx : s.x = xOf d) (q : ℕ)
    (L : LInst) (j : Fin I.n) :
    ((candsI (mkPre pl d L q) j).map fun c => c.2.2.2.2).sum ≤ q * dProd d := by
  have key := cands_sum pl d L q j (fun _ _ _ _ => 1)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_list_sum, List.map_map]
  have e1 : ((candsI (mkPre pl d L q) j).map (Nat.cast ∘ fun c : Cand => c.2.2.2.2)).sum =
      ((candsI (mkPre pl d L q) j).map fun c => (c.2.2.2.2 : ℝ) * 1).sum := by
    simp [Function.comp_def]
  rw [e1, key]
  split_ifs
  · have hb := blocks_sum hB (fun B st => if massPos st.2.1 = true then (st.2.2.map fun a =>
        if a.2.2.1 = some (j : ℕ) then (((q - 2) * iw (dProd d) a : ℕ) : ℝ) * 1 else 0).sum else 0)
      (fun _ C => ((q - 2 : ℕ) : ℝ) * dProd d * (if j ∈ C then 1 else 0))
      (fun B st hst => F_mass hB q j B st hst)
    refine le_trans (le_of_eq hb) ?_
    have h2 : ∑ B : Fin P.len, ∑ C, xOf d B C * (((q - 2 : ℕ) : ℝ) * dProd d * (if j ∈ C then 1 else 0)) =
        ((q - 2 : ℕ) : ℝ) * dProd d * ∑ B : Fin P.len, ∑ C, xOf d B C * (if j ∈ C then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => ?_; ring
    rw [h2]
    have h3 := ysum_le s hx j
    have h4 : ((q - 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 2
    have h5 : (0 : ℝ) ≤ dProd d := by positivity
    have h6 : (0 : ℝ) ≤ ((q - 2 : ℕ) : ℝ) := by positivity
    push_cast
    calc ((q - 2 : ℕ) : ℝ) * dProd d * _ ≤ ((q - 2 : ℕ) : ℝ) * dProd d * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ q * dProd d := by rw [mul_one]; exact mul_le_mul_of_nonneg_right h4 h5
  · positivity
def eJ (I : Instance) (P : Partition I.T) (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (pl : PartL)
    (fuel : ℕ) (pre : Pre) (j : ℕ) (seg : List ℕ) : Option (Fin P.len × Fin I.m) :=
  toO (I := I) (P := P) (extS wit pl (ofInst I) fuel j (foldJ pre j seg))
theorem nu_eq_Ev (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (fuel q : ℕ) (j : ℕ)
    (o : Option (Fin P.len × Fin I.m)) :
    nuJ (D0 d) (Wj (mkPre pl d (ofInst I) q)) (eJ I P wit pl fuel (mkPre pl d (ofInst I) q)) j o =
      Ev (wtsS (mkPre pl d (ofInst I) q) j) (stepS (mkPre pl d (ofInst I) q) j)
        (fun s => if toO (I := I) (P := P) (extS wit pl (ofInst I) fuel j s) = o then 1 else 0) (D0 d) s0 := by
  refine Eq.trans ?_ (iS_fold (wtsS (mkPre pl d (ofInst I) q) j) (stepS (mkPre pl d (ofInst I) q) j)
    (fun s => if toO (I := I) (P := P) (extS wit pl (ofInst I) fuel j s) = o then 1 else 0) s0 (D0 d) [])
  unfold nuJ
  congr 1
  funext l
  unfold eJ foldJ
  split_ifs <;> rfl
noncomputable def phiB (I : Instance) (P : Partition I.T) (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched)
    (pl : PartL) (fuel j : ℕ) (o : Option (Fin P.len × Fin I.m)) (B : ℕ) (C : Finset (Fin I.n)) : ℝ :=
  if toO (I := I) (P := P) (ext0 wit pl (ofInst I) fuel j B (jl C)) = o then 1 else 0
theorem ymach_sum (hpl : PartOf pl P) (s : ConfigSol I P K) (hx : s.x = xOf d)
    (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (fuel : ℕ) (hst : StoreBy wit fuel s)
    (j : Fin I.n) (B0 : Fin P.len) (i0 : Fin I.m) :
    ∑ B : Fin P.len, ∑ C, xOf d B C * (if j ∈ C then phiB I P wit pl fuel j (some (B0, i0)) B C else 0) =
      s.ymach j B0 i0 := by
  rw [Finset.sum_eq_single B0]
  · unfold ConfigSol.ymach
    rw [← hx, ← Finset.sum_subset (Finset.subset_univ (P.configs K B0))
      (f := fun C => s.x B0 C * (if j ∈ C then phiB I P wit pl fuel j (some (B0, i0)) B0 C else 0))]
    · refine Finset.sum_congr rfl fun C hC => ?_
      congr 1
      unfold phiB
      have hs := hst B0 C hC
      have hiff := toO_ext0 hpl wit fuel j B0 (jl C) B0 i0
      rw [← hs] at hiff
      by_cases hS : ∃ S : ℝ, s.store B0 C j = some (i0, S)
      · have hjC : j ∈ C := by
          rw [← (s.store_ok B0 C hC).2.1]
          obtain ⟨S, hS⟩ := hS
          simp [scheduled, hS]
        rw [if_pos hjC, if_pos (hiff.2 ⟨rfl, hS⟩), if_pos hS]
      · rw [if_neg hS]
        split_ifs with h1 h2
        · exact absurd (hiff.1 h2).2 hS
        · rfl
        · rfl
    · intro C _ hC; rw [s.x_supp B0 C hC, zero_mul]
  · intro B _ hB
    refine Finset.sum_eq_zero fun C _ => ?_
    unfold phiB
    have hiff := toO_ext0 hpl wit fuel j B (jl C) B0 i0
    rw [if_neg (fun h => hB (hiff.1 h).1)]
    simp
  · simp
theorem nu_some (hpl : PartOf pl P) (hB : BlkOK I P K d) (s : ConfigSol I P K) (hx : s.x = xOf d)
    (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (fuel : ℕ) (hst : StoreBy wit fuel s)
    (q : ℕ) (hq : 100 ≤ q) (j : Fin I.n) (B0 : Fin P.len) (i0 : Fin I.m) :
    nuJ (D0 d) (Wj (mkPre pl d (ofInst I) q)) (eJ I P wit pl fuel (mkPre pl d (ofInst I) q)) j
      (some (B0, i0)) = s.asgProb q j (some (B0, i0)) := by
  rw [nu_eq_Ev]
  have hQ : 0 < q * dProd d := Nat.mul_pos (by omega) (dProd_pos d)
  have hle := cand_le (pl := pl) hB s hx q (ofInst I) j
  rw [Ev_choose pl d (ofInst I) q j _
    (fun B lb => phiB I P wit pl fuel j (some (B0, i0)) B (jobsF I.n lb)) 0
    (fun B si nd ah lb ct => by
      show (if toO (I := I) (P := P) (extS wit pl (ofInst I) fuel j (mkS 3 B si nd ah lb ct)) =
        some (B0, i0) then (1 : ℝ) else 0) = _
      rw [extS_three, canon_eq, ofInst_len]; rfl)
    (fun B si nd ah lb ct => by
      show (if toO (I := I) (P := P) (extS wit pl (ofInst I) fuel j (mkS 4 B si nd ah lb ct)) =
        some (B0, i0) then (1 : ℝ) else 0) = _
      rw [extS_four]; simp [toO]) hQ hle]
  have hsp : ∀ G f u K, bkS G f u K 0 = bk G 0 f u K := fun G f u K => by rw [bkS_split]; ring
  have hdm : ∀ a b c : ℝ, a / b * c = a * (c / b) := fun a b c => by ring
  simp only [mul_zero, zero_add, hsp, hdm, zero_div]
  refine (cands_sum pl d (ofInst I) q j (fun B si t h =>
    bk (stOf d B si).2.2 0 ((stOf d B si).2.2.length - 1) t (fun l k =>
      wsum (stOf d B si).2.2 ((stOf d B si).2.2.length - 1 - k) h
        (fun l2 => phiB I P wit pl fuel j (some (B0, i0)) B (jobsF I.n (l ++ (j : ℕ) :: l2)))) /
      ((q * dProd d : ℕ) : ℝ))).trans ?_
  have hgl : ((List.range (ofInst I).2.length).map (globL pl (ofInst I))).getD j false = true ↔
      P.IsGlobal j := by
    rw [getD_range_map _ _ _ (by rw [ofInst_len]; exact j.2)]; exact globL_iff hpl j
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hDpos : (0 : ℝ) < dProd d := by exact_mod_cast dProd_pos d
  show _ = (if P.IsGlobal j then (1 - 2 * eta q) * s.ymach j B0 i0 else 0)
  by_cases hg : P.IsGlobal j
  · rw [if_pos (hgl.2 hg), if_pos hg]
    have hb := blocks_sum hB (fun B st => if massPos st.2.1 = true then (st.2.2.map fun a =>
        if a.2.2.1 = some (j : ℕ) then (((q - 2) * iw (dProd d) a : ℕ) : ℝ) *
          (bk st.2.2 0 (st.2.2.length - 1) a.1 (fun l k => wsum st.2.2 (st.2.2.length - 1 - k) a.2.1
            (fun l2 => phiB I P wit pl fuel j (some (B0, i0)) B (jobsF I.n (l ++ (j : ℕ) :: l2)))) /
            ((q * dProd d : ℕ) : ℝ)) else 0).sum else 0)
      (fun B C => ((q : ℝ) - 2) / q * (if j ∈ C then phiB I P wit pl fuel j (some (B0, i0)) B C else 0))
      (fun B st hst => by
        have h1 : (if massPos st.2.1 = true then (st.2.2.map fun a =>
            if a.2.2.1 = some (j : ℕ) then (((q - 2) * iw (dProd d) a : ℕ) : ℝ) *
              (bk st.2.2 0 (st.2.2.length - 1) a.1 (fun l k => wsum st.2.2 (st.2.2.length - 1 - k) a.2.1
                (fun l2 => phiB I P wit pl fuel j (some (B0, i0)) B (jobsF I.n (l ++ (j : ℕ) :: l2)))) /
                ((q * dProd d : ℕ) : ℝ)) else 0).sum else 0) =
            ((q : ℝ) - 2) / q * (if massPos st.2.1 = true then (st.2.2.map fun a =>
              if a.2.2.1 = some (j : ℕ) then wOf a *
                bk st.2.2 0 (st.2.2.length - 1) a.1 (fun l k => wsum st.2.2 (st.2.2.length - 1 - k) a.2.1
                  (fun l2 => phiB I P wit pl fuel j (some (B0, i0)) B (jobsF I.n (l ++ (j : ℕ) :: l2))))
              else 0).sum else 0) := by
          split_ifs
          · rw [← List.sum_map_mul_left]
            apply congrArg List.sum; apply List.map_congr_left; intro a ha
            split_ifs
            · rw [Nat.cast_mul, Nat.cast_mul, hq2, iw_real' B st hst a ha]
              field_simp
            · ring
          · ring
        refine h1.trans ?_
        refine (congrArg (fun t => ((q : ℝ) - 2) / q * t)
          (st_term hB B st hst j (phiB I P wit pl fuel j (some (B0, i0)) B))).trans ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun C _ => by ring)
    refine hb.trans ?_
    rw [← ymach_sum hpl s hx wit fuel hst j B0 i0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    unfold eta; field_simp
  · rw [if_neg (fun h => hg (hgl.1 h)), if_neg hg]
theorem nu_none (hpl : PartOf pl P) (hB : BlkOK I P K d) (s : ConfigSol I P K) (hx : s.x = xOf d)
    (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (fuel : ℕ) (hst : StoreBy wit fuel s)
    (q : ℕ) (hq : 100 ≤ q) (j : Fin I.n) :
    nuJ (D0 d) (Wj (mkPre pl d (ofInst I) q)) (eJ I P wit pl fuel (mkPre pl d (ofInst I) q)) j none =
      s.asgProb q j none := by
  have ht := nuJ_total (D0 d) (Wj (mkPre pl d (ofInst I) q)) (eJ I P wit pl fuel (mkPre pl d (ofInst I) q))
    j (fun seg => wtsS_pos _ _ _)
  rw [Fintype.sum_option] at ht
  have hs : ∑ x : Fin P.len × Fin I.m,
      nuJ (D0 d) (Wj (mkPre pl d (ofInst I) q)) (eJ I P wit pl fuel (mkPre pl d (ofInst I) q)) j (some x) =
      ∑ x : Fin P.len × Fin I.m, s.asgProb q j (some x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact nu_some hpl hB s hx wit fuel hst q hq j x.1 x.2
  rw [hs] at ht
  have h2 : ∑ x : Fin P.len × Fin I.m, s.asgProb q j (some x) =
      if P.IsGlobal j then (1 - 2 * eta q) * ∑ B, ∑ i, s.ymach j B i else 0 := by
    rw [Fintype.sum_prod_type]
    show (∑ B, ∑ i, (if P.IsGlobal j then (1 - 2 * eta q) * s.ymach j B i else 0)) = _
    split_ifs
    · simp only [Finset.mul_sum]
    · simp
  rw [h2] at ht
  show _ = 1 - (if P.IsGlobal j then (1 - 2 * eta q) * ∑ B, ∑ i, s.ymach j B i else 0)
  linarith
theorem nu_eq (hpl : PartOf pl P) (hB : BlkOK I P K d) (s : ConfigSol I P K) (hx : s.x = xOf d)
    (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (fuel : ℕ) (hst : StoreBy wit fuel s)
    (q : ℕ) (hq : 100 ≤ q) (j : Fin I.n) (o : Option (Fin P.len × Fin I.m)) :
    nuJ (D0 d) (Wj (mkPre pl d (ofInst I) q)) (eJ I P wit pl fuel (mkPre pl d (ofInst I) q)) j o =
      s.asgProb q j o := by
  rcases o with _ | ⟨B0, i0⟩
  · exact nu_none hpl hB s hx wit fuel hst q hq j
  · exact nu_some hpl hB s hx wit fuel hst q hq j B0 i0
end Main
end CoordBoundaries.Throughput.GLOB
end
section
open Classical
set_option autoImplicit false
namespace CoordBoundaries.Throughput.GLOB
open Alg Smp M1 M2
theorem sum_filter_range' (n : ℕ) (f : ℕ → Bool) (g : ℕ → ℕ) :
    (((List.range n).filter f).map g).sum = ∑ k : Fin n, if f k = true then g k else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if f k = true then g k else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases h : f n <;> simp [h]
def codeOf {I : Instance} {P : Partition I.T} (o : Option (Fin P.len × Fin I.m)) : Option (ℕ × ℕ) :=
  o.map fun x => ((x.1 : ℕ), (x.2 : ℕ))
def codesOf {I : Instance} {P : Partition I.T} (α : Assign I P) : List (Option (ℕ × ℕ)) :=
  List.ofFn fun j => codeOf (α j)
def outF (pl : PartL) (L : LInst) (q : ℕ) (cd : List (Option (ℕ × ℕ))) (j : ℕ) : Option (ℕ × ℕ × ℕ) :=
  match cd.getD j none with
  | none => none
  | some (B, i) => if (survL pl L q cd B i).contains j then
      some (j, i, startL pl L (survL pl L q cd B i) B j) else none
theorem outS_eq' (pl : PartL) (L : LInst) (q : ℕ) (cd : List (Option (ℕ × ℕ))) :
    outS pl L q cd = (List.range L.2.length).filterMap (outF pl L q cd) := rfl
theorem outF_fst (pl : PartL) (L : LInst) (q : ℕ) (cd : List (Option (ℕ × ℕ))) (j : ℕ) (t : ℕ × ℕ × ℕ)
    (h : outF pl L q cd j = some t) : t.1 = j := by
  unfold outF at h
  split at h
  · simp at h
  · split_ifs at h; simp only [Option.some.injEq] at h; rw [← h]
theorem feasB_of' (I : Instance) (l : LSched) (hnd : (l.map Prod.fst).Nodup)
    (hall : ∀ t ∈ l, ∃ (j : Fin I.n) (i : Fin I.m), t.1 = j ∧ t.2.1 = i ∧ I.r j ≤ t.2.2 ∧
      t.2.2 + I.p j ≤ I.d j)
    (hdisj : ∀ t ∈ l, ∀ u ∈ l, t.1 ≠ u.1 → t.2.1 = u.2.1 →
      t.2.2 + (job (ofInst I) t.1).1 ≤ u.2.2 ∨ u.2.2 + (job (ofInst I) u.1).1 ≤ t.2.2) :
    feasB (ofInst I) l = true := by
  unfold feasB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, ne_eq,
    decide_not, Bool.not_eq_true']
  refine ⟨⟨hnd, fun t ht => ?_⟩, fun t ht u hu => ?_⟩
  · obtain ⟨j, i, h1, h2, h3, h4⟩ := hall t ht
    rw [h1, job_ofInst]
    simp only [ofInst_len, h2]
    refine ⟨⟨⟨j.2, ?_⟩, h3⟩, h4⟩
    simp [ofInst]
  · by_cases h1 : t.1 = u.1
    · left; left; left; exact h1
    by_cases h2 : t.2.1 = u.2.1
    · rcases hdisj t ht u hu h1 h2 with h | h
      · left; right; exact h
      · right; exact h
    · left; left; right; simpa using h2
theorem feasB_len' (I : Instance) (l : LSched) (h : feasB (ofInst I) l = true) : l.length ≤ I.n := by
  unfold feasB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hall⟩, _⟩ := h
  have hsub : (l.map Prod.fst).toFinset ⊆ Finset.range I.n := by
    intro j hj
    rw [List.mem_toFinset, List.mem_map] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    have := hall t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, ofInst_len] at this
    exact Finset.mem_range.2 this.1.1.1
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this
  exact this
theorem clean_len' (I : Instance) (l : LSched) : (clean (ofInst I) l).length ≤ I.n := by
  unfold clean
  split_ifs with h
  · exact feasB_len' I l h
  · simp
section Out
variable {I : Instance} {P : Partition I.T} {pl : PartL} (hpl : PartOf pl P)
theorem codesOf_getD (α : Assign I P) (k : Fin I.n) : (codesOf α).getD k none = codeOf (α k) := by
  unfold codesOf; rw [List.getD_eq_getElem _ _ (by simp)]; simp
theorem codeOf_eq (o : Option (Fin P.len × Fin I.m)) (B : Fin P.len) (i : Fin I.m) :
    codeOf o = some ((B : ℕ), (i : ℕ)) ↔ o = some (B, i) := by
  unfold codeOf
  rcases o with _ | ⟨B', i'⟩
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Fin.ext h1, Fin.ext h2⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
include hpl
theorem short_iff (q : ℕ) (hq : 0 < q) (k : Fin I.n) (B : Fin P.len) :
    shortL pl (ofInst I) q k B = true ↔ (I.p k : ℝ) ≤ eta q ^ 4 * P.usableLen k B := by
  unfold shortL Partition.usableLen eta
  rw [job_ofInst, hiL_eq hpl, loL_eq hpl, decide_eq_true_iff]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha : (min (P.hi B : ℝ) (I.d k : ℝ)) = ((min (P.hi B) (I.d k) : ℕ) : ℝ) := by push_cast; rfl
  have hb : (max (P.lo B : ℝ) (I.r k : ℝ)) = ((max (P.lo B) (I.r k) : ℕ) : ℝ) := by push_cast; rfl
  simp only
  rw [ha, hb]
  generalize min (P.hi B) (I.d k) = a
  generalize max (P.lo B) (I.r k) = b
  have hq4 : (0 : ℝ) < (q : ℝ) ^ 4 := by positivity
  rcases le_total b a with h | h
  · rw [max_eq_right (by rw [sub_nonneg]; exact_mod_cast h), ← Nat.cast_le (α := ℝ), Nat.cast_mul,
      Nat.cast_sub h, Nat.cast_pow, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hq4]
  · rw [max_eq_left (by rw [sub_nonpos]; exact_mod_cast h), Nat.sub_eq_zero_of_le h, mul_zero,
      Nat.le_zero, Nat.mul_eq_zero]
    constructor
    · rintro (h1 | h1)
      · rw [h1]; simp
      · exact absurd h1 (by positivity)
    · intro h1; left; exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
omit hpl in
theorem sumP_eq (S : Finset (Fin I.n)) (F : ℕ → Bool) (hF : ∀ k : Fin I.n, F k = true ↔ k ∈ S) :
    sumP (ofInst I) ((List.range I.n).filter F) = ∑ k ∈ S, I.p k := by
  unfold sumP
  rw [sum_filter_range', ← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp [hF]) fun k _ => ?_
  rw [job_ofInst]
omit hpl in
theorem contains_rf (F : ℕ → Bool) (j : Fin I.n) : ((List.range I.n).filter F).contains (j : ℕ) = F j := by
  by_cases h : F j = true <;> simp [h, j.2]
theorem asgd_eq (q : ℕ) (hq : 0 < q) (α : Assign I P) (B : Fin P.len) (i : Fin I.m) :
    asgdL pl (ofInst I) q (codesOf α) B i =
      (List.range I.n).filter (fun k => decide (∃ h : k < I.n, (⟨k, h⟩ : Fin I.n) ∈ P.shortAssigned q α B i)) := by
  unfold asgdL; rw [ofInst_len]
  apply List.filter_congr; intro k hk
  have hk' := List.mem_range.1 hk
  have h1 : (codesOf α).getD k none = codeOf (α ⟨k, hk'⟩) := codesOf_getD α ⟨k, hk'⟩
  rw [h1]
  have h2 := short_iff hpl q hq ⟨k, hk'⟩ B
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, beq_iff_eq, codeOf_eq, decide_eq_true_eq]
  rw [h2]
  simp [Partition.shortAssigned, hk']
theorem tests_iff (S : Finset (Fin I.n)) (F : ℕ → Bool) (hF : ∀ k : Fin I.n, F k = true ↔ k ∈ S)
    (B : Fin P.len) (j : Fin I.n) :
    testsL pl (ofInst I) ((List.range I.n).filter F) B j = true ↔ P.PassesTests S B j := by
  have h1 := sumP_eq S F hF
  have h2 : sumP (ofInst I) (((List.range I.n).filter F).filter
      fun k => decide ((job (ofInst I) k).2.2 ≤ (job (ofInst I) j).2.2)) =
      ∑ k ∈ S.filter (fun k => I.d k ≤ I.d j), I.p k := by
    rw [List.filter_filter]; apply sumP_eq; intro k
    simp [hF, job_ofInst, Finset.mem_filter, and_comm]
  have h3 : sumP (ofInst I) (((List.range I.n).filter F).filter
      fun k => decide ((job (ofInst I) j).2.1 ≤ (job (ofInst I) k).2.1)) =
      ∑ k ∈ S.filter (fun k => I.r j ≤ I.r k), I.p k := by
    rw [List.filter_filter]; apply sumP_eq; intro k
    simp [hF, job_ofInst, Finset.mem_filter, and_comm]
  unfold testsL Partition.PassesTests
  rw [h1, h2, h3, job_ofInst, loL_eq hpl, hiL_eq hpl]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    refine ⟨ha, fun x y => ?_, fun x y => ?_⟩
    · rcases hb with (hb | hb) | hb
      · exact absurd x hb
      · exact absurd y hb
      · exact hb
    · rcases hc with (hc | hc) | hc
      · exact absurd x hc
      · exact absurd y hc
      · exact hc
  · rintro ⟨ha, hb, hc⟩
    refine ⟨⟨ha, ?_⟩, ?_⟩
    · by_cases x : P.lo B < I.d j
      · by_cases y : I.d j < P.hi B
        · exact Or.inr (hb x y)
        · exact Or.inl (Or.inr y)
      · exact Or.inl (Or.inl x)
    · by_cases x : P.lo B < I.r j
      · by_cases y : I.r j < P.hi B
        · exact Or.inr (hc x y)
        · exact Or.inl (Or.inr y)
      · exact Or.inl (Or.inl x)
theorem surv_eq (q : ℕ) (hq : 0 < q) (α : Assign I P) (B : Fin P.len) (i : Fin I.m) :
    ∃ F : ℕ → Bool, survL pl (ofInst I) q (codesOf α) B i = (List.range I.n).filter F ∧
      ∀ k : Fin I.n, F k = true ↔ k ∈ P.survivors q α B i := by
  have hA := asgd_eq hpl q hq α B i
  have hAF : ∀ k : Fin I.n, decide (∃ h : (k : ℕ) < I.n, (⟨k, h⟩ : Fin I.n) ∈ P.shortAssigned q α B i) = true ↔
      k ∈ P.shortAssigned q α B i := by
    intro k; simp [k.2]
  refine ⟨fun k => testsL pl (ofInst I) (asgdL pl (ofInst I) q (codesOf α) B i) B k &&
    decide (∃ h : k < I.n, (⟨k, h⟩ : Fin I.n) ∈ P.shortAssigned q α B i), ?_, fun k => ?_⟩
  · unfold survL; rw [hA, List.filter_filter]
  · rw [Bool.and_eq_true, hA, tests_iff hpl _ _ hAF B k, hAF, Partition.survivors, Finset.mem_filter]
    exact and_comm
theorem start_eq (S : Finset (Fin I.n)) (F : ℕ → Bool) (hF : ∀ k : Fin I.n, F k = true ↔ k ∈ S)
    (B : Fin P.len) (j : Fin I.n) :
    startL pl (ofInst I) ((List.range I.n).filter F) B j = P.placeStart (fun k => (k : ℕ)) S B j := by
  unfold startL Partition.placeStart
  simp only [List.filter_filter]
  have hc1 : ∀ k : Fin I.n, (decide (loL pl B < (job (ofInst I) k).2.2) &&
      decide ((job (ofInst I) k).2.2 < hiL pl B) && F k) = true ↔
      k ∈ S.filter (fun k => P.lo B < I.d k ∧ I.d k < P.hi B) := by
    intro k; simp [job_ofInst, loL_eq hpl, hiL_eq hpl, hF, and_comm]
  have hc3 : ∀ k : Fin I.n, (decide (loL pl B < (job (ofInst I) k).2.1) &&
      decide ((job (ofInst I) k).2.1 < hiL pl B) && F k) = true ↔
      k ∈ S.filter (fun k => P.lo B < I.r k ∧ I.r k < P.hi B) := by
    intro k; simp [job_ofInst, loL_eq hpl, hiL_eq hpl, hF, and_comm]
  have hb1 : ∀ k : Fin I.n, (decide (loL pl B < (job (ofInst I) k).2.2) &&
      decide ((job (ofInst I) k).2.2 < hiL pl B) && F k) =
      decide (k ∈ S.filter (fun k => P.lo B < I.d k ∧ I.d k < P.hi B)) := fun k =>
    Bool.eq_iff_iff.2 ((hc1 k).trans (decide_eq_true_iff).symm)
  have hb3 : ∀ k : Fin I.n, (decide (loL pl B < (job (ofInst I) k).2.1) &&
      decide ((job (ofInst I) k).2.1 < hiL pl B) && F k) =
      decide (k ∈ S.filter (fun k => P.lo B < I.r k ∧ I.r k < P.hi B)) := fun k =>
    Bool.eq_iff_iff.2 ((hc3 k).trans (decide_eq_true_iff).symm)
  have e1 : ∀ k : Fin I.n, ((List.range I.n).filter fun a => decide (loL pl B < (job (ofInst I) a).2.2) &&
      decide ((job (ofInst I) a).2.2 < hiL pl B) && F a).contains (k : ℕ) =
      decide (k ∈ S.filter (fun k => P.lo B < I.d k ∧ I.d k < P.hi B)) := fun k => by
    rw [contains_rf, hb1]
  have e3 : ∀ k : Fin I.n, ((List.range I.n).filter fun a => decide (loL pl B < (job (ofInst I) a).2.1) &&
      decide ((job (ofInst I) a).2.1 < hiL pl B) && F a).contains (k : ℕ) =
      decide (k ∈ S.filter (fun k => P.lo B < I.r k ∧ I.r k < P.hi B)) := fun k => by
    rw [contains_rf, hb3]
  rw [e1 j, e3 j]
  by_cases h1 : j ∈ S.filter (fun k => P.lo B < I.d k ∧ I.d k < P.hi B)
  · rw [if_pos (by simpa using h1), if_pos h1]
    congr 1
    · exact loL_eq hpl B
    apply sumP_eq; intro k
    simp only [job_ofInst]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_filter,
      loL_eq hpl, hiL_eq hpl, hF]
    tauto
  · rw [if_neg (by simpa using h1), if_neg h1]
    by_cases h3 : j ∈ S.filter (fun k => P.lo B < I.r k ∧ I.r k < P.hi B)
    · rw [if_pos (by simpa using h3), if_pos h3]
      congr 1
      · exact hiL_eq hpl B
      apply sumP_eq; intro k
      simp only [job_ofInst]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_filter,
        loL_eq hpl, hiL_eq hpl, hF]
      tauto
    · rw [if_neg (by simpa using h3), if_neg h3]
      congr 1
      · congr 1
        · exact loL_eq hpl B
        exact sumP_eq _ _ hc1
      apply sumP_eq; intro k
      simp only [e1 k, e3 k]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        Finset.mem_filter, Finset.mem_sdiff, hF]
      tauto
theorem entry (q : ℕ) (hq : 0 < q) (α : Assign I P) (k : Fin I.n) :
    outF pl (ofInst I) q (codesOf α) k = match α k with
      | none => none
      | some (B, i) => if k ∈ P.survivors q α B i then
          some ((k : ℕ), (i : ℕ), P.placeStart (fun k => (k : ℕ)) (P.survivors q α B i) B k) else none := by
  unfold outF
  rw [codesOf_getD]
  rcases h : α k with _ | ⟨B, i⟩
  · simp [codeOf]
  · simp only [codeOf, Option.map_some]
    obtain ⟨F, hFe, hFm⟩ := surv_eq hpl q hq α B i
    rw [hFe, contains_rf, start_eq hpl _ F hFm B k]
    by_cases hk : k ∈ P.survivors q α B i
    · rw [if_pos ((hFm k).2 hk), if_pos hk]
    · rw [if_neg (fun h' => hk ((hFm k).1 h')), if_neg hk]
theorem entry_some (q : ℕ) (hq : 0 < q) (α : Assign I P) (k : Fin I.n) (t : ℕ × ℕ × ℕ)
    (h : outF pl (ofInst I) q (codesOf α) k = some t) :
    ∃ (i : Fin I.m) (S : ℕ), t = ((k : ℕ), (i : ℕ), S) ∧
      P.globSched q (fun j => (j : ℕ)) α k = some (i, (S : ℝ)) := by
  rw [entry hpl q hq α k] at h
  unfold Partition.globSched
  rcases hα : α k with _ | ⟨B, i⟩
  · rw [hα] at h; simp at h
  · rw [hα] at h
    simp only at h ⊢
    by_cases hk : k ∈ P.survivors q α B i
    · rw [if_pos hk] at h ⊢
      simp only [Option.some.injEq] at h
      exact ⟨i, _, h.symm, rfl⟩
    · rw [if_neg hk] at h; simp at h
theorem out_length (q : ℕ) (hq : 0 < q) (α : Assign I P) :
    (outS pl (ofInst I) q (codesOf α)).length = P.Aglob q α := by
  rw [outS_eq', List.length_filterMap_eq_countP, List.countP_eq_length_filter, len_filter_range,
    ofInst_len, Partition.Aglob, Finset.card_filter, ← Fin.sum_univ_eq_sum_range
      (fun k => if (outF pl (ofInst I) q (codesOf α) k).isSome = true then 1 else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [entry hpl q hq α k]
  rcases hα : α k with _ | ⟨B, i⟩
  · simp
  · simp only
    by_cases hk : k ∈ P.survivors q α B i
    · simp [hk]
    · simp [hk]
theorem out_feas (q : ℕ) (hq : 0 < q) (α : Assign I P)
    (hF : Feasible I (P.globSched q (fun j => (j : ℕ)) α)) :
    feasB (ofInst I) (outS pl (ofInst I) q (codesOf α)) = true := by
  have hext : ∀ t ∈ outS pl (ofInst I) q (codesOf α), ∃ (k : Fin I.n) (i : Fin I.m) (S : ℕ),
      t = ((k : ℕ), (i : ℕ), S) ∧ P.globSched q (fun j => (j : ℕ)) α k = some (i, (S : ℝ)) := by
    intro t ht
    rw [outS_eq', List.mem_filterMap] at ht
    obtain ⟨a, ha, hat⟩ := ht
    rw [ofInst_len, List.mem_range] at ha
    obtain ⟨i, S, h1, h2⟩ := entry_some hpl q hq α ⟨a, ha⟩ t hat
    exact ⟨⟨a, ha⟩, i, S, h1, h2⟩
  apply feasB_of'
  · rw [outS_eq', List.map_filterMap]
    apply List.Nodup.filterMap _ List.nodup_range
    intro a a' b hb hb'
    simp only [Option.mem_def, Option.map_eq_some_iff] at hb hb'
    obtain ⟨t, ht, rfl⟩ := hb
    obtain ⟨t', ht', h'⟩ := hb'
    rw [← outF_fst _ _ _ _ _ _ ht, ← outF_fst _ _ _ _ _ _ ht', h']
  · intro t ht
    obtain ⟨k, i, S, rfl, hg⟩ := hext t ht
    obtain ⟨h1, h2⟩ := hF.1 _ _ _ hg
    exact ⟨k, i, rfl, rfl, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · intro t ht u hu hne hm
    obtain ⟨k, i, S, rfl, hg⟩ := hext t ht
    obtain ⟨k', i', S', rfl, hg'⟩ := hext u hu
    dsimp only at hne hm ⊢
    have hii : i = i' := Fin.ext hm
    subst hii
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    rw [job_ofInst, job_ofInst]
    rcases hF.2 k k' i S S' hkk hg hg' with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
theorem out_clean (q : ℕ) (hq : 0 < q) (α : Assign I P)
    (hF : Feasible I (P.globSched q (fun j => (j : ℕ)) α)) :
    (clean (ofInst I) (outS pl (ofInst I) q (codesOf α))).length = P.Aglob q α := by
  unfold clean; rw [if_pos (out_feas hpl q hq α hF), out_length hpl q hq α]
end Out
end CoordBoundaries.Throughput.GLOB
end



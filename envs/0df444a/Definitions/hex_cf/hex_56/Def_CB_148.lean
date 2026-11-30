-- Prove2me | Definitions.hex_cf.hex_56.Def_CB_148
-- name    : CB_148
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:29:18.159229+00:00
-- url     : https://prove2.me/theorems/cf569306-5879-5cbd-b642-0865efc43c77
-- title:
--   Coordinating Boundaries library, part 148
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.ALG2.Ideal`, `Solutions.ALG2.Stage` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_108`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_59.hex_ce.Def_CB_108

section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Smp R3
theorem idealSeq_congr (wt wt' : List ℕ → List ℕ) (h h' : List ℕ → ℝ) :
    ∀ (N : ℕ) (hist hist' : List ℕ),
    (∀ m : List ℕ, m.length < N → wt (hist ++ m) = wt' (hist' ++ m)) →
    (∀ m : List ℕ, m.length = N → h (hist ++ m) = h' (hist' ++ m)) →
    idealSeq wt h N hist = idealSeq wt' h' N hist'
  | 0, hist, hist', _, h2 => by simpa [idealSeq] using h2 [] rfl
  | N + 1, hist, hist', h1, h2 => by
    simp only [idealSeq]
    have e : wt hist = wt' hist' := by simpa using h1 [] (by simp)
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply idealSeq_congr wt wt' h h' N (hist ++ [i]) (hist' ++ [i])
    · intro m hm; simpa using h1 (i :: m) (by simp; omega)
    · intro m hm; simpa using h2 (i :: m) (by simp; omega)
theorem idealSeq_add (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) :
    ∀ (a b : ℕ) (hist : List ℕ),
    idealSeq wt h (a + b) hist = idealSeq wt (fun hist' => idealSeq wt h b hist') a hist
  | 0, b, hist => by simp [idealSeq]
  | a + 1, b, hist => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [idealSeq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [idealSeq_add wt h a b]
theorem idealSeq_mono (wt : List ℕ → List ℕ) (h h' : List ℕ → ℝ) (hh : ∀ l, h l ≤ h' l) :
    ∀ (N : ℕ) (hist : List ℕ), idealSeq wt h N hist ≤ idealSeq wt h' N hist
  | 0, hist => by simpa [idealSeq] using hh hist
  | N + 1, hist => by
    simp only [idealSeq]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (idealSeq_mono wt h h' hh N _) (by positivity)
theorem idealSeq_nonneg (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (hh : ∀ l, 0 ≤ h l) :
    ∀ (N : ℕ) (hist : List ℕ), 0 ≤ idealSeq wt h N hist
  | 0, hist => by simpa [idealSeq] using hh hist
  | N + 1, hist => by
    simp only [idealSeq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (idealSeq_nonneg wt h hh N _)
theorem sum_wn (w : List ℕ) (hw : 0 < w.sum) :
    ∑ i ∈ Finset.range w.length, ((w.getD i 0 : ℕ) : ℝ) / (w.sum : ℝ) = 1 := by
  rw [← Finset.sum_div, list_sum_range_nat']
  · exact div_self (Nat.cast_ne_zero.2 hw.ne')
where
  list_sum_range_nat' : ∑ i ∈ Finset.range w.length, ((w.getD i 0 : ℕ) : ℝ) = ((w.sum : ℕ) : ℝ) := by
    clear hw
    induction w with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons, Nat.cast_add, ← ih, List.length_cons, Finset.sum_range_succ']
      simp [add_comm]
theorem idealSeq_const (wt : List ℕ → List ℕ) (hW : ∀ hist, 0 < (wt hist).sum) (c : ℝ) :
    ∀ (N : ℕ) (hist : List ℕ), idealSeq wt (fun _ => c) N hist = c
  | 0, hist => by simp [idealSeq]
  | N + 1, hist => by
    simp only [idealSeq]
    simp_rw [idealSeq_const wt hW c N]
    rw [← Finset.sum_mul, sum_wn _ (hW hist), one_mul]
theorem idealSeq_comp (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) (hist : List ℕ) (N1 N2 : ℕ)
    (g1 : List ℕ → List ℕ) (g2 : List ℕ → List ℕ → List ℕ)
    (h1 : ∀ m, m.length < N1 → wt (hist ++ m) = g1 m)
    (h2 : ∀ m1 m, m1.length = N1 → m.length < N2 → wt (hist ++ m1 ++ m) = g2 m1 m) :
    idealSeq wt h (N1 + N2) hist =
      idealSeq g1 (fun m1 => idealSeq (g2 m1) (fun m => h (hist ++ m1 ++ m)) N2 []) N1 [] := by
  rw [idealSeq_add]
  apply idealSeq_congr _ _ _ _ N1 hist []
  · intro m hm; simpa using h1 m hm
  · intro m hm
    simp only [List.nil_append]
    apply idealSeq_congr _ _ _ _ N2 (hist ++ m) []
    · intro m' hm'; simpa using h2 m m' hm hm'
    · intro m' _; simp
noncomputable def Er (g : List ℕ → List ℕ) (N : ℕ) (Ψ : List ℕ → ℝ) : ℝ := idealSeq g Ψ N []
theorem Er_succ (g : List ℕ → List ℕ) (N : ℕ) (Ψ : List ℕ → ℝ) :
    Er g (N + 1) Ψ = ∑ i ∈ Finset.range (g []).length,
      ((g []).getD i 0 : ℝ) / ((g []).sum : ℝ) * Er (fun m => g (i :: m)) N (fun m => Ψ (i :: m)) := by
  unfold Er
  simp only [idealSeq]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply idealSeq_congr _ _ _ _ N [i] []
  · intro m _; simp
  · intro m _; simp
theorem Er_zero (g : List ℕ → List ℕ) (Ψ : List ℕ → ℝ) : Er g 0 Ψ = Ψ [] := by
  simp [Er, idealSeq]
theorem Er_congr (g g' : List ℕ → List ℕ) (Ψ Ψ' : List ℕ → ℝ) (N : ℕ)
    (hg : ∀ m, m.length < N → g m = g' m) (hΨ : ∀ m, m.length = N → Ψ m = Ψ' m) :
    Er g N Ψ = Er g' N Ψ' :=
  idealSeq_congr _ _ _ _ N [] [] (by simpa using hg) (by simpa using hΨ)
theorem Er_mono (g : List ℕ → List ℕ) (Ψ Ψ' : List ℕ → ℝ) (N : ℕ) (h : ∀ m, Ψ m ≤ Ψ' m) :
    Er g N Ψ ≤ Er g N Ψ' := idealSeq_mono _ _ _ h _ _
theorem Er_nonneg (g : List ℕ → List ℕ) (Ψ : List ℕ → ℝ) (N : ℕ) (h : ∀ m, 0 ≤ Ψ m) :
    0 ≤ Er g N Ψ := idealSeq_nonneg _ _ h _ _
theorem Er_add (g : List ℕ → List ℕ) (Ψ : List ℕ → ℝ) (N1 N2 : ℕ) (g2 : List ℕ → List ℕ → List ℕ)
    (h2 : ∀ m1 m, m1.length = N1 → m.length < N2 → g (m1 ++ m) = g2 m1 m) :
    Er g (N1 + N2) Ψ = Er g N1 (fun m1 => Er (g2 m1) N2 (fun m => Ψ (m1 ++ m))) := by
  unfold Er
  rw [idealSeq_comp g Ψ [] N1 N2 g (fun m1 m => g2 m1 m) (fun m _ => by simp)
    (fun m1 m hm1 hm => by simpa using h2 m1 m hm1 hm)]
  simp
theorem Er_dummy (g : List ℕ → List ℕ) (Ψ : List ℕ → ℝ) :
    ∀ N, (∀ m, m.length < N → g m = [1]) → Er g N Ψ = Ψ (List.replicate N 0)
  | 0, _ => by simp [Er_zero]
  | N + 1, hg => by
    rw [Er_succ, hg [] (by simp)]
    simp only [List.length_singleton, Finset.range_one, Finset.sum_singleton, List.getD_cons_zero,
      List.sum_singleton, Nat.cast_one, div_one, one_mul]
    rw [Er_dummy _ _ N (fun m hm => hg (0 :: m) (by simp; omega))]
    simp [List.replicate_succ]
end ALG2
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace ALG2
open Smp R3
def blockW : List ℕ → (ℕ → List ℕ → List ℕ) → List ℕ → List ℕ
  | [], _, _ => [1]
  | n0 :: ns, gs, m => if m.length < n0 then gs 0 m else blockW ns (fun k => gs (k + 1)) (m.drop n0)
def decB {β : Type*} : List ℕ → (ℕ → List ℕ → β) → List ℕ → List β
  | [], _, _ => []
  | n0 :: ns, decs, l => decs 0 (l.take n0) :: decB ns (fun k => decs (k + 1)) (l.drop n0)
noncomputable def Tgt {β : Type*} [Fintype β] : ℕ → (ℕ → β → ℝ) → (List β → ℝ) → ℝ
  | 0, _, H => H []
  | N + 1, xs, H => ∑ c : β, xs 0 c * Tgt N (fun k => xs (k + 1)) (fun cs => H (c :: cs))
theorem Tgt_nonneg {β : Type*} [Fintype β] : ∀ (N : ℕ) (xs : ℕ → β → ℝ) (H : List β → ℝ),
    (∀ k c, 0 ≤ xs k c) → (∀ l, 0 ≤ H l) → 0 ≤ Tgt N xs H
  | 0, _, H, _, hH => hH []
  | N + 1, xs, H, hx, hH => Finset.sum_nonneg fun c _ =>
      mul_nonneg (hx 0 c) (Tgt_nonneg N _ _ (fun k c => hx (k + 1) c) (fun l => hH _))
theorem Tgt_eq {β : Type*} [Fintype β] : ∀ (N : ℕ) (xs : ℕ → β → ℝ) (H : List β → ℝ),
    Tgt N xs H = ∑ ω : Fin N → β, (∏ k : Fin N, xs k (ω k)) * H (List.ofFn ω)
  | 0, xs, H => by simp [Tgt]
  | N + 1, xs, H => by
    rw [Tgt]
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => β)).sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Tgt_eq N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, Fin.val_zero, Fin.val_succ]
    ring
theorem blockW_drop (n0 : ℕ) (ns : List ℕ) (gs : ℕ → List ℕ → List ℕ) (m0 m : List ℕ)
    (h : m0.length = n0) :
    blockW (n0 :: ns) gs (m0 ++ m) = blockW ns (fun k => gs (k + 1)) m := by
  rw [blockW, if_neg (by simp; omega)]
  congr 1
  rw [List.drop_append]; subst h; simp
theorem decB_append {β : Type*} (n0 : ℕ) (ns : List ℕ) (decs : ℕ → List ℕ → β) (m0 m : List ℕ)
    (h : m0.length = n0) :
    decB (n0 :: ns) decs (m0 ++ m) = decs 0 m0 :: decB ns (fun k => decs (k + 1)) m := by
  rw [decB]; subst h; simp
theorem idealSeq_mono_len (wt : List ℕ → List ℕ) (h h' : List ℕ → ℝ) :
    ∀ (N : ℕ) (hist : List ℕ), (∀ l, l.length = hist.length + N → h l ≤ h' l) →
    idealSeq wt h N hist ≤ idealSeq wt h' N hist
  | 0, hist, hh => by simpa [idealSeq] using hh hist (by simp)
  | N + 1, hist, hh => by
    simp only [idealSeq]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (idealSeq_mono_len wt h h' N _
      (fun l hl => hh l (by simp at hl; omega))) (by positivity)
theorem Er_mono_len (g : List ℕ → List ℕ) (Ψ Ψ' : List ℕ → ℝ) (N : ℕ)
    (h : ∀ m, m.length = N → Ψ m ≤ Ψ' m) : Er g N Ψ ≤ Er g N Ψ' :=
  idealSeq_mono_len _ _ _ N [] (by simpa using h)
theorem Er_blockW {β : Type*} [Fintype β] :
    ∀ (ns : List ℕ) (gs : ℕ → List ℕ → List ℕ) (decs : ℕ → List ℕ → β) (xs : ℕ → β → ℝ)
      (H : List β → ℝ),
    (∀ k c, 0 ≤ xs k c) → (∀ l, 0 ≤ H l) →
    (∀ k, k < ns.length → ∀ Φ : β → ℝ, (∀ c, 0 ≤ Φ c) →
      ∑ c : β, xs k c * Φ c ≤ Er (gs k) (ns.getD k 0) (fun m => Φ (decs k m))) →
    Tgt ns.length xs H ≤ Er (blockW ns gs) ns.sum (fun l => H (decB ns decs l))
  | [], gs, decs, xs, H, _, _, _ => by simp [Tgt, decB, Er_zero]
  | n0 :: ns, gs, decs, xs, H, hx, hH, hblk => by
    rw [List.sum_cons, Er_add _ _ n0 ns.sum (fun _ m => blockW ns (fun k => gs (k + 1)) m)
      (fun m1 m hm1 _ => blockW_drop n0 ns gs m1 m hm1)]
    have e1 : ∀ m1, m1.length = n0 →
        Tgt ns.length (fun k => xs (k + 1)) (fun cs => H (decs 0 m1 :: cs)) ≤
        Er (blockW ns fun k => gs (k + 1)) ns.sum (fun m => H (decB (n0 :: ns) decs (m1 ++ m))) := by
      intro m1 hm1
      simp_rw [decB_append n0 ns decs m1 _ hm1]
      exact Er_blockW ns _ _ _ _ (fun k c => hx (k + 1) c) (fun l => hH _)
        (fun k hk Φ hΦ => hblk (k + 1) (by simp; omega) Φ hΦ)
    calc Tgt (n0 :: ns).length xs H
        = ∑ c : β, xs 0 c * Tgt ns.length (fun k => xs (k + 1)) (fun cs => H (c :: cs)) := rfl
      _ ≤ Er (gs 0) n0 (fun m => Tgt ns.length (fun k => xs (k + 1)) (fun cs => H (decs 0 m :: cs))) :=
          hblk 0 (by simp) _ (fun c => Tgt_nonneg _ _ _ (fun k c => hx (k + 1) c) (fun l => hH _))
      _ ≤ Er (gs 0) n0 (fun m1 => Er (blockW ns fun k => gs (k + 1)) ns.sum
            (fun m => H (decB (n0 :: ns) decs (m1 ++ m)))) := Er_mono_len _ _ _ _ e1
      _ = _ := Er_congr _ _ _ _ n0 (fun m hm => by rw [blockW, if_pos hm]) (fun _ _ => rfl)
end ALG2
end CoordBoundaries.Throughput
end



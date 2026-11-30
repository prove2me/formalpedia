-- Prove2me | Definitions.hex_9c.hex_67.Def_HRC_FLOW1
-- name    : HRC_FLOW1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:03.85769+00:00
-- url     : https://prove2.me/theorems/9c67d0e9-2cb6-5279-8bc1-296f2ba42e29
-- title:
--   Hypergraph recovery library, part FLOW1 (capped connectivity, the k = 2 branch)
-- statement:
--   Part `HRC_FLOW1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component FLOW (capped connectivity).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Capped connectivity in weighted hypergraphs on list data: augmenting-path flows in the gadget digraph, max-flow/min-cut for the path-family representation, the threshold test $\lambda \ge k$ with a witness cut, the classes of the relation $\lambda_H(u,v) \ge k$, and the canonical output $\hat H$.
--
--   **Component K2 (the k = 2 branch).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The $k=2$ branch: the certificate as a union of per-sample forests, explicit parameters, bridge recovery from a separator-good certificate (Lemma D.2 and D.3), and the core decoder for $k=2$ with failure probability at most $1/8$.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.FLOW.Defs`: FLOW: capped connectivity in weighted hypergraphs (algorithms)
--
--   - `Solutions.FLOW.Flow`: FLOW: max-flow theory for the path-family representation (generic arc lists)
--
--   - `Solutions.FLOW.Cap`: FLOW: correctness of `capFlowL` / `capFlow` (gadget digraph ↔ hypergraph cuts)
--
--   - `Solutions.FLOW.Classes`: FLOW: classes of the relation `λ ≥ k`
--
--   - `Solutions.FLOW.Canon`: FLOW: the canonical output `Ĥ = [(e,1) : e ∈ ℬ_k] ++ [(C,k) : C a class of λ ≥ k, |C| ≥ 2]`
--
--   - `Solutions.K2.Defs`: K2: deterministic bridge recovery from a vertex-connectivity certificate (algorithms)
--
--   - `Solutions.K2.Basic`: K2: graph of the certificate list, star cut = `b_C`, Lemma D.2 (separator form), D.3 facts
--
--   - `Solutions.K2.Bridges`: K2 deliverable 1: `bridges` recovers `ℬ_2(H)` from a separator-good certificate
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Lemma 7.2 and the canonical output of the decoder; Appendix D (Theorem D.1, Lemmas D.2, D.3)

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_dc.hex_77.Def_HypRecov_cutW
import Definitions.hex_44.hex_d8.Def_HypRecov_incident
import Definitions.hex_3b.hex_11.Def_HypRecov_lam
import Definitions.hex_4d.hex_41.Def_HypRecov_twoSection

section
namespace HypRecov.FLOW
def gad (n K i : ℕ) (e : List ℕ) (w : ℕ) : List (ℕ × ℕ × ℕ) :=
  (n + 2 * i, n + 2 * i + 1, w) ::
    (e.map (fun x => (x, n + 2 * i, K)) ++ e.map (fun x => (n + 2 * i + 1, x, K)))
def gadArcs (n K : ℕ) : ℕ → List (List ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | i, (e, w) :: H => gad n K i e w ++ gadArcs n K (i + 1) H
def cap (arcs : List (ℕ × ℕ × ℕ)) (x y : ℕ) : ℕ :=
  (arcs.map (fun a => if a.1 = x ∧ a.2.1 = y then a.2.2 else 0)).sum
def arcsOf (p : List ℕ) : List (ℕ × ℕ) := p.zip p.tail
def keysOf (arcs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) := arcs.map (fun a => (a.1, a.2.1))
def flowV (fl : List ((ℕ × ℕ) × ℤ)) (x y : ℕ) : ℤ :=
  match fl.find? (fun q => decide (q.1 = (x, y))) with
  | some q => q.2
  | none =>
    match fl.find? (fun q => decide (q.1 = (y, x))) with
    | some q => - q.2
    | none => 0
def resV (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (x y : ℕ) : ℤ :=
  (cap arcs x y : ℤ) - flowV fl x y
def reach (r : ℕ → ℕ → ℤ) (N s : ℕ) : ℕ → List ℕ
  | 0 => [s]
  | j + 1 =>
    let R := reach r N s j
    R ++ (List.range N).filter
      (fun y => !(R.contains y) && R.any (fun x => decide (0 < r x y)))
def backPath (r : ℕ → ℕ → ℤ) (N s : ℕ) : ℕ → ℕ → List ℕ
  | 0, y => [y]
  | j + 1, y =>
    let R := reach r N s j
    if R.contains y then backPath r N s j y
    else
      match R.find? (fun x => decide (0 < r x y)) with
      | some x => backPath r N s j x ++ [y]
      | none => [y]
def augment (fl : List ((ℕ × ℕ) × ℤ)) (p : List ℕ) : List ((ℕ × ℕ) × ℤ) :=
  fl.map (fun q => (q.1, q.2 + ((arcsOf p).count q.1 : ℤ) - ((arcsOf p).count q.1.swap : ℤ)))
def augLoop (arcs : List (ℕ × ℕ × ℕ)) (N s t : ℕ) :
    ℕ → List ((ℕ × ℕ) × ℤ) → ℕ → ℕ × List ((ℕ × ℕ) × ℤ)
  | 0, fl, c => (c, fl)
  | f + 1, fl, c =>
    if (reach (resV arcs fl) N s N).contains t then
      augLoop arcs N s t f (augment fl (backPath (resV arcs fl) N s N t)) (c + 1)
    else (c, fl)
def capFlowL (n : ℕ) (H : List (List ℕ × ℕ)) (u v k : ℕ) : ℕ × List ℕ :=
  let arcs := gadArcs n k 0 H
  let N := n + 2 * H.length
  let out := augLoop arcs N u v k ((keysOf arcs).map (fun key => (key, 0))) 0
  (out.1, if out.1 < k then (reach (resV arcs out.2) N u N).filter (fun x => decide (x < n)) else [])
def toLE {n : ℕ} (e : Finset (Fin n)) : List ℕ :=
  ((List.finRange n).filter (fun x => decide (x ∈ e))).map Fin.val
def toLH {n : ℕ} (H : List (Finset (Fin n) × ℕ)) : List (List ℕ × ℕ) :=
  H.map (fun p => (toLE p.1, p.2))
def capFlow {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (u v : Fin n) (k : ℕ) : ℕ × List (Fin n) :=
  let r := capFlowL n (toLH H) u.val v.val k
  (r.1, (List.finRange n).filter (fun x => r.2.contains x.val))
def classesOf {n : ℕ} (rel : Fin n → Fin n → Bool) : List (List (Fin n)) :=
  ((List.finRange n).filter
      (fun x => (List.finRange n).all (fun y => !(decide (y < x) && rel y x)))).map
    (fun x => (List.finRange n).filter (fun y => rel x y))
def relK {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (k : ℕ) (x y : Fin n) : Bool :=
  decide (x = y) || decide ((capFlow H x y k).1 = k)
def classesK {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (k : ℕ) : List (List (Fin n)) :=
  classesOf (relK H k)
def bigClassesK {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (k : ℕ) : List (List (Fin n)) :=
  (classesK H k).filter (fun C => decide (2 ≤ C.length))
end HypRecov.FLOW

end
section
namespace HypRecov.FLOW
open Finset
@[simp] theorem arcsOf_nil : arcsOf [] = [] := rfl
@[simp] theorem arcsOf_single (a : ℕ) : arcsOf [a] = [] := rfl
@[simp] theorem arcsOf_cons_cons (a b : ℕ) (l : List ℕ) :
    arcsOf (a :: b :: l) = (a, b) :: arcsOf (b :: l) := rfl
theorem mem_of_mem_arcsOf : ∀ {p : List ℕ} {a : ℕ × ℕ}, a ∈ arcsOf p → a.1 ∈ p ∧ a.2 ∈ p
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: l, a, h => by
    rw [arcsOf_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_of_mem_arcsOf h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
theorem nodup_arcsOf : ∀ {p : List ℕ}, p.Nodup → (arcsOf p).Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: l, h => by
    rw [arcsOf_cons_cons, List.nodup_cons]
    rw [List.nodup_cons] at h
    exact ⟨fun hm => h.1 (mem_of_mem_arcsOf hm).1, nodup_arcsOf h.2⟩
theorem arcsOf_append_single : ∀ (p : List ℕ) (x y : ℕ), p.getLast? = some x →
    arcsOf (p ++ [y]) = arcsOf p ++ [(x, y)]
  | [], x, y, h => by simp at h
  | [a], x, y, h => by
    simp at h; subst h; rfl
  | a :: b :: l, x, y, h => by
    have h' : (b :: l).getLast? = some x := by
      rw [List.getLast?_cons_cons] at h; exact h
    show arcsOf (a :: b :: (l ++ [y])) = _
    rw [arcsOf_cons_cons, ← List.cons_append, arcsOf_append_single (b :: l) x y h']
    rfl
theorem sum_ind_fst (N c d x : ℕ) (hd : d < N) :
    ∑ y ∈ range N, (if (c, d) = (x, y) then (1 : ℤ) else 0) = if c = x then 1 else 0 := by
  by_cases h : c = x
  · subst h
    simp only [Prod.mk.injEq, true_and]
    rw [Finset.sum_ite_eq]; simp [hd]
  · simp [h]
theorem sum_ind_snd (N c d x : ℕ) (hc : c < N) :
    ∑ y ∈ range N, (if (c, d) = (y, x) then (1 : ℤ) else 0) = if d = x then 1 else 0 := by
  by_cases h : d = x
  · subst h
    simp only [Prod.mk.injEq, and_true]
    rw [Finset.sum_ite_eq]; simp [hc]
  · simp [h]
theorem path_sum (N : ℕ) : ∀ (p : List ℕ) (a b : ℕ), p.head? = some a → p.getLast? = some b →
    (∀ z ∈ p, z < N) → ∀ x,
    ∑ y ∈ range N, (((arcsOf p).count (x, y) : ℤ) - (arcsOf p).count (y, x)) =
      (if a = x then 1 else 0) - (if b = x then 1 else 0)
  | [], a, b, h, _, _, _ => by simp at h
  | [c], a, b, ha, hb, _, x => by
    simp at ha hb; subst ha; subst hb; simp
  | c :: d :: l, a, b, ha, hb, hN, x => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have hb' : (d :: l).getLast? = some b := by rw [List.getLast?_cons_cons] at hb; exact hb
    have ih := path_sum N (d :: l) d b rfl hb' (fun z hz => hN z (List.mem_cons_of_mem _ hz)) x
    have hc : c < N := hN c (by simp)
    have hd : d < N := hN d (by simp)
    have e1 : ∀ y, (((arcsOf (c :: d :: l)).count (x, y) : ℤ) - (arcsOf (c :: d :: l)).count (y, x)) =
        ((if (c, d) = (x, y) then (1 : ℤ) else 0) - (if (c, d) = (y, x) then (1 : ℤ) else 0)) +
        (((arcsOf (d :: l)).count (x, y) : ℤ) - (arcsOf (d :: l)).count (y, x)) := by
      intro y
      rw [arcsOf_cons_cons, List.count_cons, List.count_cons]
      simp only [beq_iff_eq]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun y _ => e1 y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_ind_fst N c d x hd, sum_ind_snd N c d x hc, ih]
    ring
def flowP (P : List (List ℕ)) (x y : ℕ) : ℤ :=
  (P.map (fun p => ((arcsOf p).count (x, y) : ℤ) - (arcsOf p).count (y, x))).sum
def res (arcs : List (ℕ × ℕ × ℕ)) (P : List (List ℕ)) (x y : ℕ) : ℤ :=
  (cap arcs x y : ℤ) - flowP P x y
theorem flowP_nil (x y : ℕ) : flowP [] x y = 0 := rfl
theorem flowP_cons (p : List ℕ) (P : List (List ℕ)) (x y : ℕ) :
    flowP (p :: P) x y = (((arcsOf p).count (x, y) : ℤ) - (arcsOf p).count (y, x)) + flowP P x y := by
  simp [flowP]
theorem flowP_antisymm (P : List (List ℕ)) (x y : ℕ) : flowP P x y = - flowP P y x := by
  induction P with
  | nil => simp [flowP_nil]
  | cons p P ih => rw [flowP_cons, flowP_cons, ih]; ring
def PathsOK (N s t : ℕ) (P : List (List ℕ)) : Prop :=
  ∀ p ∈ P, p.head? = some s ∧ p.getLast? = some t ∧ ∀ z ∈ p, z < N
def CapOK (arcs : List (ℕ × ℕ × ℕ)) (P : List (List ℕ)) : Prop :=
  ∀ x y, flowP P x y ≤ cap arcs x y
theorem flow_sum (N s t : ℕ) (P : List (List ℕ)) (hP : PathsOK N s t P) (x : ℕ) :
    ∑ y ∈ range N, flowP P x y =
      (P.length : ℤ) * ((if s = x then 1 else 0) - (if t = x then 1 else 0)) := by
  induction P with
  | nil => simp [flowP_nil]
  | cons p P ih =>
    have hp := hP p (by simp)
    have ih' := ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
    simp only [flowP_cons]
    rw [Finset.sum_add_distrib, path_sum N p s t hp.1 hp.2.1 hp.2.2 x, ih']
    simp only [List.length_cons]; push_cast; ring
theorem flow_out (N s t : ℕ) (P : List (List ℕ)) (hP : PathsOK N s t P) (A : Finset ℕ)
    (hA : A ⊆ range N) (hs : s ∈ A) (ht : t ∉ A) :
    ∑ x ∈ A, ∑ y ∈ range N \ A, flowP P x y = P.length := by
  have h1 : ∑ x ∈ A, ∑ y ∈ range N, flowP P x y = P.length := by
    rw [Finset.sum_congr rfl (fun x _ => flow_sum N s t P hP x), ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [hs, ht]
  have h2 : ∑ x ∈ A, ∑ y ∈ A, flowP P x y = 0 := by
    have h3 : ∑ x ∈ A, ∑ y ∈ A, flowP P x y = - ∑ x ∈ A, ∑ y ∈ A, flowP P x y := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun y _ => flowP_antisymm P y x)
    linarith
  have h4 : ∀ x, ∑ y ∈ range N, flowP P x y =
      ∑ y ∈ range N \ A, flowP P x y + ∑ y ∈ A, flowP P x y :=
    fun x => (Finset.sum_sdiff hA).symm
  rw [Finset.sum_congr rfl (fun x _ => h4 x), Finset.sum_add_distrib, h2, add_zero] at h1
  exact h1
def capSum (A : Finset ℕ) (arcs : List (ℕ × ℕ × ℕ)) : ℕ :=
  (arcs.map (fun a => if a.1 ∈ A ∧ a.2.1 ∉ A then a.2.2 else 0)).sum
theorem capSum_append (A : Finset ℕ) (l l' : List (ℕ × ℕ × ℕ)) :
    capSum A (l ++ l') = capSum A l + capSum A l' := by
  simp [capSum]
theorem sum_cap (A B : Finset ℕ) (arcs : List (ℕ × ℕ × ℕ)) :
    ∑ x ∈ A, ∑ y ∈ B, cap arcs x y =
      (arcs.map (fun a => if a.1 ∈ A ∧ a.2.1 ∈ B then a.2.2 else 0)).sum := by
  induction arcs with
  | nil => simp [cap]
  | cons a l ih =>
    have e : ∀ x y, cap (a :: l) x y =
        (if a.1 = x then (if a.2.1 = y then a.2.2 else 0) else 0) + cap l x y := by
      intro x y; simp only [cap, List.map_cons, List.sum_cons]; congr 1
      by_cases h1 : a.1 = x <;> by_cases h2 : a.2.1 = y <;> simp [h1, h2]
    simp only [e, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    have e2 : ∀ x, ∑ y ∈ B, (if a.1 = x then (if a.2.1 = y then a.2.2 else 0) else 0) =
        if a.1 = x then (if a.2.1 ∈ B then a.2.2 else 0) else 0 := by
      intro x
      by_cases h : a.1 = x
      · simp only [h, if_true]; rw [Finset.sum_ite_eq]
      · simp [h]
    rw [Finset.sum_congr rfl (fun x _ => e2 x), Finset.sum_ite_eq]
    by_cases h1 : a.1 ∈ A <;> by_cases h2 : a.2.1 ∈ B <;> simp [h1, h2]
theorem sum_cap_cut (N : ℕ) (A : Finset ℕ) (arcs : List (ℕ × ℕ × ℕ))
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) :
    ∑ x ∈ A, ∑ y ∈ range N \ A, cap arcs x y = capSum A arcs := by
  rw [sum_cap, capSum]
  congr 1
  refine List.map_congr_left (fun a ha => ?_)
  have := (harcs a ha).2
  simp [Finset.mem_sdiff, this]
theorem weak_duality (arcs : List (ℕ × ℕ × ℕ)) (N s t : ℕ) (P : List (List ℕ))
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) (hP : PathsOK N s t P) (hC : CapOK arcs P)
    (A : Finset ℕ) (hA : A ⊆ range N) (hs : s ∈ A) (ht : t ∉ A) :
    P.length ≤ capSum A arcs := by
  have h1 := flow_out N s t P hP A hA hs ht
  have h2 : ∑ x ∈ A, ∑ y ∈ range N \ A, flowP P x y ≤ ∑ x ∈ A, ∑ y ∈ range N \ A, (cap arcs x y : ℤ) :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hC x y))
  have h3 : ∑ x ∈ A, ∑ y ∈ range N \ A, (cap arcs x y : ℤ) = (capSum A arcs : ℤ) := by
    rw [← sum_cap_cut N A arcs harcs]; push_cast; rfl
  rw [h1, h3] at h2
  exact_mod_cast h2
theorem capOK_cons (arcs : List (ℕ × ℕ × ℕ)) (P : List (List ℕ)) (p : List ℕ) (hC : CapOK arcs P)
    (hnd : p.Nodup) (hpos : ∀ a ∈ arcsOf p, 0 < res arcs P a.1 a.2) : CapOK arcs (p :: P) := by
  intro x y
  rw [flowP_cons]
  have hcnt := (List.nodup_iff_count_le_one.1 (nodup_arcsOf hnd)) (x, y)
  have hC' := hC x y
  by_cases hm : (x, y) ∈ arcsOf p
  · have := hpos _ hm
    simp only [res] at this
    have : ((arcsOf p).count (x, y) : ℤ) ≤ 1 := by exact_mod_cast hcnt
    have : (0 : ℤ) ≤ (arcsOf p).count (y, x) := by positivity
    linarith
  · rw [List.count_eq_zero_of_not_mem hm]
    have : (0 : ℤ) ≤ (arcsOf p).count (y, x) := by positivity
    push_cast; linarith
section reach
variable (r : ℕ → ℕ → ℤ) (N s : ℕ)
theorem mem_reach_zero (y : ℕ) : y ∈ reach r N s 0 ↔ y = s := by
  simp [reach]
theorem mem_reach_succ (j y : ℕ) : y ∈ reach r N s (j + 1) ↔
    y ∈ reach r N s j ∨ (y < N ∧ ∃ x ∈ reach r N s j, 0 < r x y) := by
  simp only [reach, List.mem_append, List.mem_filter, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h1, -, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h3⟩
  · rintro (h | ⟨h1, h3⟩)
    · exact Or.inl h
    · by_cases h : y ∈ reach r N s j
      · exact Or.inl h
      · refine Or.inr ⟨h1, ?_, h3⟩
        simpa using h
theorem reach_succ_sub (j : ℕ) : ∀ y ∈ reach r N s j, y ∈ reach r N s (j + 1) :=
  fun y hy => (mem_reach_succ r N s j y).2 (Or.inl hy)
theorem reach_mono (j j' : ℕ) (h : j ≤ j') : ∀ y ∈ reach r N s j, y ∈ reach r N s j' := by
  induction h with
  | refl => exact fun y hy => hy
  | step _ ih => exact fun y hy => reach_succ_sub r N s _ y (ih y hy)
theorem s_mem_reach (j : ℕ) : s ∈ reach r N s j :=
  reach_mono r N s 0 j (Nat.zero_le _) s ((mem_reach_zero r N s s).2 rfl)
theorem reach_lt (hs : s < N) (j : ℕ) : ∀ y ∈ reach r N s j, y < N := by
  induction j with
  | zero => intro y hy; rw [mem_reach_zero] at hy; omega
  | succ j ih =>
    intro y hy
    rcases (mem_reach_succ r N s j y).1 hy with h | h
    · exact ih y h
    · exact h.1
theorem reach_stable (j : ℕ) (h : ∀ y ∈ reach r N s (j + 1), y ∈ reach r N s j) :
    ∀ y ∈ reach r N s (j + 2), y ∈ reach r N s (j + 1) := by
  intro y hy
  rcases (mem_reach_succ r N s (j + 1) y).1 hy with h' | ⟨h1, x, hx, hr⟩
  · exact h'
  · exact (mem_reach_succ r N s j y).2 (Or.inr ⟨h1, x, h x hx, hr⟩)
theorem reach_card_grow (j : ℕ) :
    (∃ y ∈ reach r N s (j + 1), y ∉ reach r N s j) →
      j + 2 ≤ (reach r N s (j + 1)).toFinset.card := by
  induction j with
  | zero =>
    rintro ⟨y, hy, hy0⟩
    rw [mem_reach_zero] at hy0
    have hsub : ({s, y} : Finset ℕ) ⊆ (reach r N s 1).toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [List.mem_toFinset]
      rcases hz with hz | hz
      · rw [hz]; exact s_mem_reach r N s 1
      · rw [hz]; exact hy
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hy0)] at this
    omega
  | succ j ih =>
    rintro ⟨y, hy, hyn⟩
    have hns : ∃ y ∈ reach r N s (j + 1), y ∉ reach r N s j := by
      by_contra hc
      push Not at hc
      exact hyn (reach_stable r N s j hc y hy)
    have h1 := ih hns
    have hss : (reach r N s (j + 1)).toFinset ⊂ (reach r N s (j + 1 + 1)).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨y, List.mem_toFinset.2 hy, by simpa using hyn⟩
      · intro z hz
        rw [List.mem_toFinset] at hz ⊢
        exact reach_succ_sub r N s _ z hz
    have := Finset.card_lt_card hss
    omega
theorem reach_closed (hs : s < N) (x : ℕ) (hx : x ∈ reach r N s N) (y : ℕ) (hy : y < N)
    (hr : 0 < r x y) : y ∈ reach r N s N := by
  by_contra hyn
  have hmem : y ∈ reach r N s (N + 1) := (mem_reach_succ r N s N y).2 (Or.inr ⟨hy, x, hx, hr⟩)
  have h1 := reach_card_grow r N s N ⟨y, hmem, hyn⟩
  have hsub : (reach r N s (N + 1)).toFinset ⊆ range N := by
    intro z hz
    rw [List.mem_toFinset] at hz
    exact Finset.mem_range.2 (reach_lt r N s hs _ z hz)
  have := Finset.card_le_card hsub
  simp at this
  omega
theorem backPath_spec (j : ℕ) : ∀ y ∈ reach r N s j,
    (backPath r N s j y).head? = some s ∧ (backPath r N s j y).getLast? = some y ∧
    (backPath r N s j y).Nodup ∧ (∀ z ∈ backPath r N s j y, z ∈ reach r N s j) ∧
    (∀ a ∈ arcsOf (backPath r N s j y), 0 < r a.1 a.2) := by
  induction j with
  | zero =>
    intro y hy
    rw [mem_reach_zero] at hy
    subst hy
    simp [backPath, mem_reach_zero]
  | succ j ih =>
    intro y hy
    by_cases hyj : y ∈ reach r N s j
    · have hb : backPath r N s (j + 1) y = backPath r N s j y := by
        simp [backPath, hyj]
      rw [hb]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih y hyj
      exact ⟨h1, h2, h3, fun z hz => reach_succ_sub r N s j z (h4 z hz), h5⟩
    · rcases (mem_reach_succ r N s j y).1 hy with h | ⟨-, x0, hx0, hr0⟩
      · exact absurd h hyj
      · cases hf : (reach r N s j).find? (fun x => decide (0 < r x y)) with
        | none =>
          rw [List.find?_eq_none] at hf
          exact absurd (by simpa using hf x0 hx0) (by simpa using hr0)
        | some x =>
          have hx : x ∈ reach r N s j := List.mem_of_find?_eq_some hf
          have hrx : 0 < r x y := by simpa using List.find?_some hf
          have hb : backPath r N s (j + 1) y = backPath r N s j x ++ [y] := by
            simp [backPath, hyj, hf]
          rw [hb]
          obtain ⟨h1, h2, h3, h4, h5⟩ := ih x hx
          refine ⟨?_, by simp, ?_, ?_, ?_⟩
          · rw [List.head?_append, h1]; rfl
          · rw [List.nodup_append]
            refine ⟨h3, List.nodup_singleton y, ?_⟩
            intro a ha b hb' hab
            simp only [List.mem_singleton] at hb'
            subst hb'; subst hab
            exact hyj (h4 _ ha)
          · intro z hz
            rw [List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact reach_succ_sub r N s j z (h4 z hz)
            · exact hy
          · rw [arcsOf_append_single _ x y h2]
            intro a ha
            rw [List.mem_append, List.mem_singleton] at ha
            rcases ha with ha | rfl
            · exact h5 a ha
            · exact hrx
end reach
def Rep (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (P : List (List ℕ)) : Prop :=
  fl = (keysOf arcs).map (fun key => (key, flowP P key.1 key.2)) ∧
    ∀ x y, flowP P x y ≠ 0 → (x, y) ∈ keysOf arcs ∨ (y, x) ∈ keysOf arcs
theorem flowV_eq (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (P : List (List ℕ))
    (h : Rep arcs fl P) (x y : ℕ) : flowV fl x y = flowP P x y := by
  obtain ⟨rfl, hsupp⟩ := h
  unfold flowV
  rw [List.find?_map]
  cases h1 : (keysOf arcs).find? ((fun q : (ℕ × ℕ) × ℤ => decide (q.1 = (x, y))) ∘
      (fun key => (key, flowP P key.1 key.2))) with
  | some key =>
    have := List.find?_some h1
    simp only [Function.comp_apply, decide_eq_true_eq] at this
    subst this
    rfl
  | none =>
    simp only [Option.map_none]
    rw [List.find?_map]
    cases h2 : (keysOf arcs).find? ((fun q : (ℕ × ℕ) × ℤ => decide (q.1 = (y, x))) ∘
        (fun key => (key, flowP P key.1 key.2))) with
    | some key =>
      have := List.find?_some h2
      simp only [Function.comp_apply, decide_eq_true_eq] at this
      subst this
      simp only [Option.map_some]
      rw [flowP_antisymm P y x, neg_neg]
    | none =>
      simp only [Option.map_none]
      rw [List.find?_eq_none] at h1 h2
      by_contra hne
      rcases hsupp x y (Ne.symm hne) with hk | hk
      · exact absurd (by simp) (h1 _ hk)
      · exact absurd (by simp) (h2 _ hk)
theorem resV_eq (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (P : List (List ℕ))
    (h : Rep arcs fl P) : resV arcs fl = res arcs P := by
  funext x y
  simp only [resV, res, flowV_eq arcs fl P h x y]
theorem mem_keysOf_of_cap (arcs : List (ℕ × ℕ × ℕ)) (x y : ℕ) (h : 0 < cap arcs x y) :
    (x, y) ∈ keysOf arcs := by
  by_contra hn
  have : cap arcs x y = 0 := by
    unfold cap
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hn (List.mem_map.2 ⟨a, ha, by rw [h1, h2]⟩)
  omega
theorem rep_augment (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (P : List (List ℕ))
    (h : Rep arcs fl P) (p : List ℕ) (hpos : ∀ a ∈ arcsOf p, 0 < res arcs P a.1 a.2) :
    Rep arcs (augment fl p) (p :: P) := by
  obtain ⟨rfl, hsupp⟩ := h
  constructor
  · unfold augment
    rw [List.map_map]
    refine List.map_congr_left (fun key _ => ?_)
    simp only [Function.comp_apply, flowP_cons, Prod.swap]
    congr 1; ring
  · intro x y hne
    have hk : ∀ a ∈ arcsOf p, (a.1, a.2) ∈ keysOf arcs ∨ (a.2, a.1) ∈ keysOf arcs := by
      intro a ha
      have := hpos a ha
      unfold res at this
      by_cases hc : 0 < cap arcs a.1 a.2
      · exact Or.inl (mem_keysOf_of_cap arcs _ _ hc)
      · exact hsupp a.1 a.2 (by omega)
    rw [flowP_cons] at hne
    by_cases h0 : flowP P x y = 0
    · rw [h0, add_zero] at hne
      by_cases h1 : (x, y) ∈ arcsOf p
      · exact hk _ h1
      · by_cases h2 : (y, x) ∈ arcsOf p
        · exact (hk _ h2).symm
        · rw [List.count_eq_zero_of_not_mem h1, List.count_eq_zero_of_not_mem h2] at hne
          simp at hne
    · exact hsupp x y h0
theorem rep_init (arcs : List (ℕ × ℕ × ℕ)) :
    Rep arcs ((keysOf arcs).map (fun key => (key, 0))) [] := by
  refine ⟨?_, fun x y h => absurd (flowP_nil x y) h⟩
  simp [flowP_nil]
theorem augLoop_spec (arcs : List (ℕ × ℕ × ℕ)) (N s t : ℕ) (hs : s < N) :
    ∀ (f : ℕ) (fl : List ((ℕ × ℕ) × ℤ)) (P : List (List ℕ)), Rep arcs fl P → PathsOK N s t P →
      CapOK arcs P → ∃ P' : List (List ℕ),
      (augLoop arcs N s t f fl P.length).1 = P'.length ∧
      Rep arcs (augLoop arcs N s t f fl P.length).2 P' ∧ PathsOK N s t P' ∧ CapOK arcs P' ∧
      P'.length ≤ P.length + f ∧
      (P'.length < P.length + f → t ∉ reach (res arcs P') N s N) := by
  intro f
  induction f with
  | zero => intro fl P hR hP hC; exact ⟨P, rfl, hR, hP, hC, by omega, fun h => by omega⟩
  | succ f ih =>
    intro fl P hR hP hC
    have hres := resV_eq arcs fl P hR
    by_cases ht : t ∈ reach (res arcs P) N s N
    · have hl : augLoop arcs N s t (f + 1) fl P.length =
          augLoop arcs N s t f (augment fl (backPath (res arcs P) N s N t)) (P.length + 1) := by
        simp [augLoop, hres, ht]
      rw [hl]
      obtain ⟨h1, h2, h3, h4, h5⟩ := backPath_spec (res arcs P) N s N t ht
      have hP' : PathsOK N s t (backPath (res arcs P) N s N t :: P) := by
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨h1, h2, fun z hz => reach_lt (res arcs P) N s hs N z (h4 z hz)⟩
        · exact hP p hp
      have hC' := capOK_cons arcs P _ hC h3 h5
      have hR' := rep_augment arcs fl P hR _ h5
      obtain ⟨P', a0, a1, a2, a3, a4, a5⟩ := ih _ _ hR' hP' hC'
      simp only [List.length_cons] at a0 a4 a5
      exact ⟨P', a0, a1, a2, a3, by omega, fun hlt => a5 (by omega)⟩
    · have hl : augLoop arcs N s t (f + 1) fl P.length = (P.length, fl) := by
        simp [augLoop, hres, ht]
      rw [hl]
      exact ⟨P, rfl, hR, hP, hC, by omega, fun _ => ht⟩
theorem capSum_reach (arcs : List (ℕ × ℕ × ℕ)) (N s t : ℕ) (P : List (List ℕ))
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) (hs : s < N) (hP : PathsOK N s t P)
    (hC : CapOK arcs P) (ht : t ∉ reach (res arcs P) N s N) :
    capSum (reach (res arcs P) N s N).toFinset arcs = P.length := by
  set R := (reach (res arcs P) N s N).toFinset with hR
  have hRsub : R ⊆ range N := by
    intro z hz; rw [hR, List.mem_toFinset] at hz
    exact Finset.mem_range.2 (reach_lt (res arcs P) N s hs N z hz)
  have h1 := flow_out N s t P hP R hRsub (by rw [hR, List.mem_toFinset]; exact s_mem_reach _ _ _ _)
    (by rw [hR, List.mem_toFinset]; exact ht)
  have h2 : ∀ x ∈ R, ∀ y ∈ range N \ R, flowP P x y = cap arcs x y := by
    intro x hx y hy
    rw [Finset.mem_sdiff, Finset.mem_range] at hy
    have : ¬ (0 < res arcs P x y) := by
      intro hr
      exact hy.2 (by rw [hR, List.mem_toFinset] at hx ⊢; exact reach_closed (res arcs P) N s hs x hx y hy.1 hr)
    simp only [res] at this
    have := hC x y
    linarith
  rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => h2 x hx y hy))] at h1
  have h3 : ∑ x ∈ R, ∑ y ∈ range N \ R, (cap arcs x y : ℤ) = (capSum R arcs : ℤ) := by
    rw [← sum_cap_cut N R arcs harcs]; push_cast; rfl
  rw [h3] at h1
  exact_mod_cast h1
theorem augLoop_main (arcs : List (ℕ × ℕ × ℕ)) (N s t k : ℕ)
    (harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N) (hs : s < N) :
    let out := augLoop arcs N s t k ((keysOf arcs).map (fun key => (key, 0))) 0
    out.1 ≤ k ∧
    (∀ A : Finset ℕ, A ⊆ range N → s ∈ A → t ∉ A → out.1 ≤ capSum A arcs) ∧
    (out.1 < k →
      s ∈ reach (resV arcs out.2) N s N ∧ t ∉ reach (resV arcs out.2) N s N ∧
      (∀ z ∈ reach (resV arcs out.2) N s N, z < N) ∧
      capSum (reach (resV arcs out.2) N s N).toFinset arcs = out.1) := by
  intro out
  have h0P : PathsOK N s t [] := by intro p hp; simp at hp
  have h0C : CapOK arcs [] := by intro x y; simp [flowP_nil]
  obtain ⟨P, a0, aR, a1, a2, a3, a4⟩ := augLoop_spec arcs N s t hs k _ [] (rep_init arcs) h0P h0C
  simp only [List.length_nil, zero_add] at a0 a3 a4
  have hres : resV arcs out.2 = res arcs P := resV_eq arcs _ P aR
  have hout : out.1 = P.length := a0
  refine ⟨hout ▸ a3, fun A hA hsA htA => hout ▸ weak_duality arcs N s t _ harcs a1 a2 A hA hsA htA,
    fun hlt => ?_⟩
  rw [hout] at hlt ⊢
  rw [hres]
  have ht := a4 hlt
  exact ⟨s_mem_reach _ _ _ _, ht, reach_lt _ _ _ hs _, capSum_reach arcs N s t _ harcs hs a1 a2 ht⟩
end HypRecov.FLOW

end
section
namespace HypRecov.FLOW
open Finset
def crossB (e : List ℕ) (S : Finset ℕ) : Bool :=
  e.any (fun x => decide (x ∈ S)) && e.any (fun x => decide (x ∉ S))
def cutL (H : List (List ℕ × ℕ)) (S : Finset ℕ) : ℕ :=
  (H.map (fun p => if crossB p.1 S then p.2 else 0)).sum
theorem crossB_iff (e : List ℕ) (S : Finset ℕ) :
    crossB e S = true ↔ (∃ x ∈ e, x ∈ S) ∧ (∃ x ∈ e, x ∉ S) := by
  simp [crossB, List.any_eq_true]
theorem gadArcs_bound (n K : ℕ) : ∀ (H : List (List ℕ × ℕ)) (i : ℕ), (∀ p ∈ H, ∀ x ∈ p.1, x < n) →
    ∀ a ∈ gadArcs n K i H, a.1 < n + 2 * (i + H.length) ∧ a.2.1 < n + 2 * (i + H.length)
  | [], i, _, a, ha => by simp [gadArcs] at ha
  | (e, w) :: H, i, hH, a, ha => by
    simp only [gadArcs, List.mem_append] at ha
    have hl : (List.length ((e, w) :: H)) = H.length + 1 := rfl
    rw [hl]
    rcases ha with ha | ha
    · have he : ∀ x ∈ e, x < n := hH (e, w) (by simp)
      simp only [gad, List.mem_cons, List.mem_append, List.mem_map] at ha
      rcases ha with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · simp; omega
      · have := he x hx; simp; omega
      · have := he x hx; simp; omega
    · have := gadArcs_bound n K H (i + 1) (fun p hp => hH p (List.mem_cons_of_mem _ hp)) a ha
      constructor <;> omega
theorem capSum_gad (A : Finset ℕ) (n K i : ℕ) (e : List ℕ) (w : ℕ) :
    capSum A (gad n K i e w) =
      (if n + 2 * i ∈ A ∧ n + 2 * i + 1 ∉ A then w else 0) +
      ((e.map (fun x => if x ∈ A ∧ n + 2 * i ∉ A then K else 0)).sum +
       (e.map (fun x => if n + 2 * i + 1 ∈ A ∧ x ∉ A then K else 0)).sum) := by
  simp [gad, capSum, List.map_map, Function.comp_def]
theorem capSum_gadArcs_cons (A : Finset ℕ) (n K i : ℕ) (e : List ℕ) (w : ℕ) (H : List (List ℕ × ℕ)) :
    capSum A (gadArcs n K i ((e, w) :: H)) = capSum A (gad n K i e w) + capSum A (gadArcs n K (i + 1) H) := by
  simp [gadArcs, capSum_append]
theorem cutL_cons (S : Finset ℕ) (e : List ℕ) (w : ℕ) (H : List (List ℕ × ℕ)) :
    cutL ((e, w) :: H) S = (if crossB e S then w else 0) + cutL H S := by
  simp [cutL]
theorem sum_map_zero (e : List ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ e, f x = 0) : (e.map f).sum = 0 := by
  rw [List.map_congr_left h]; simp
theorem capSum_gadArcs_eq (n K : ℕ) (A S : Finset ℕ) : ∀ (H : List (List ℕ × ℕ)) (i : ℕ),
    (∀ j (hj : j < H.length), (n + 2 * i + 2 * j ∈ A ↔ ∃ x ∈ H[j].1, x ∈ S) ∧
      (n + 2 * i + 2 * j + 1 ∈ A ↔ ∀ x ∈ H[j].1, x ∈ S)) →
    (∀ p ∈ H, ∀ x ∈ p.1, x ∈ A ↔ x ∈ S) →
    capSum A (gadArcs n K i H) = cutL H S
  | [], i, _, _ => by simp [gadArcs, capSum, cutL]
  | (e, w) :: H, i, hA, hV => by
    rw [capSum_gadArcs_cons, cutL_cons, capSum_gad]
    have h0 := hA 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h0
    have hVe : ∀ x ∈ e, x ∈ A ↔ x ∈ S := hV (e, w) (by simp)
    have ih := capSum_gadArcs_eq n K A S H (i + 1)
      (fun j hj => by
        have := hA (j + 1) (by simp; omega)
        have e1 : n + 2 * (i + 1) + 2 * j = n + 2 * i + 2 * (j + 1) := by ring
        rw [e1]; simpa using this)
      (fun p hp => hV p (List.mem_cons_of_mem _ hp))
    rw [ih]
    have k1 : (e.map (fun x => if x ∈ A ∧ n + 2 * i ∉ A then K else 0)).sum = 0 := by
      apply sum_map_zero
      intro x hx
      rw [if_neg]
      rintro ⟨hxA, hin⟩
      exact hin (h0.1.2 ⟨x, hx, (hVe x hx).1 hxA⟩)
    have k2 : (e.map (fun x => if n + 2 * i + 1 ∈ A ∧ x ∉ A then K else 0)).sum = 0 := by
      apply sum_map_zero
      intro x hx
      rw [if_neg]
      rintro ⟨hout, hxA⟩
      exact hxA ((hVe x hx).2 (h0.2.1 hout x hx))
    rw [k1, k2, Nat.add_zero]
    congr 1
    have hc : (n + 2 * i ∈ A ∧ n + 2 * i + 1 ∉ A) ↔ crossB e S = true := by
      rw [crossB_iff, h0.1, h0.2]
      constructor
      · rintro ⟨h1, h2⟩
        push Not at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, x, hx, hxS⟩
        exact ⟨h1, fun h => hxS (h x hx)⟩
    by_cases h : crossB e S = true
    · rw [if_pos (hc.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]
theorem cutL_le_capSum (n K : ℕ) (R : Finset ℕ) : ∀ (H : List (List ℕ × ℕ)) (i : ℕ),
    (∀ p ∈ H, ∀ x ∈ p.1, x < n) → capSum R (gadArcs n K i H) < K →
    cutL H (R.filter (fun x => x < n)) ≤ capSum R (gadArcs n K i H)
  | [], i, _, _ => by simp [gadArcs, capSum, cutL]
  | (e, w) :: H, i, hH, hK => by
    rw [capSum_gadArcs_cons] at hK ⊢
    rw [cutL_cons]
    have ih := cutL_le_capSum n K R H (i + 1) (fun p hp => hH p (List.mem_cons_of_mem _ hp))
      (by omega)
    have he : ∀ x ∈ e, x < n := hH (e, w) (by simp)
    suffices (if crossB e (R.filter (fun x => x < n)) then w else 0) ≤ capSum R (gad n K i e w) by
      omega
    by_cases hc : crossB e (R.filter (fun x => x < n)) = true
    · rw [if_pos hc]
      rw [crossB_iff] at hc
      obtain ⟨⟨x, hx, hxR⟩, ⟨y, hy, hyR⟩⟩ := hc
      rw [Finset.mem_filter] at hxR hyR
      have hyR' : y ∉ R := fun h => hyR ⟨h, he y hy⟩
      have hK1 : capSum R (gad n K i e w) < K := by omega
      rw [capSum_gad] at hK1 ⊢
      have hin : n + 2 * i ∈ R := by
        by_contra hin
        have := List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩ :
          (if x ∈ R ∧ n + 2 * i ∉ R then K else 0) ∈
            e.map (fun x => if x ∈ R ∧ n + 2 * i ∉ R then K else 0))
        rw [if_pos ⟨hxR.1, hin⟩] at this
        omega
      have hout : n + 2 * i + 1 ∉ R := by
        intro hout
        have := List.le_sum_of_mem (List.mem_map.2 ⟨y, hy, rfl⟩ :
          (if n + 2 * i + 1 ∈ R ∧ y ∉ R then K else 0) ∈
            e.map (fun x => if n + 2 * i + 1 ∈ R ∧ x ∉ R then K else 0))
        rw [if_pos ⟨hout, hyR'⟩] at this
        omega
      rw [if_pos ⟨hin, hout⟩]
      omega
    · rw [if_neg hc]; exact Nat.zero_le _
theorem exists_cutSet (n : ℕ) (H : List (List ℕ × ℕ)) (S : Finset ℕ) :
    ∃ A : Finset ℕ, A ⊆ range (n + 2 * H.length) ∧ (∀ x < n, x ∈ A ↔ x ∈ S) ∧
      ∀ j (hj : j < H.length), (n + 2 * 0 + 2 * j ∈ A ↔ ∃ x ∈ H[j].1, x ∈ S) ∧
        (n + 2 * 0 + 2 * j + 1 ∈ A ↔ ∀ x ∈ H[j].1, x ∈ S) := by
  classical
  refine ⟨(range (n + 2 * H.length)).filter (fun x => (x < n ∧ x ∈ S) ∨
      ∃ j, ∃ hj : j < H.length, (x = n + 2 * j ∧ ∃ y ∈ H[j].1, y ∈ S) ∨
        (x = n + 2 * j + 1 ∧ ∀ y ∈ H[j].1, y ∈ S)), Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, ⟨-, h⟩ | ⟨j, hj, ⟨h1, -⟩ | ⟨h1, -⟩⟩⟩
      · exact h
      · omega
      · omega
    · intro h; exact ⟨by omega, Or.inl ⟨hx, h⟩⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨j', hj', ⟨h1, h2⟩ | ⟨h1, -⟩⟩⟩
        · omega
        · have : j' = j := by omega
          subst this; exact h2
        · omega
      · intro h; exact ⟨by omega, Or.inr ⟨j, hj, Or.inl ⟨by ring, h⟩⟩⟩
    · constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨j', hj', ⟨h1, -⟩ | ⟨h1, h2⟩⟩⟩
        · omega
        · omega
        · have : j' = j := by omega
          subst this; exact h2
      · intro h; exact ⟨by omega, Or.inr ⟨j, hj, Or.inr ⟨by ring, h⟩⟩⟩
theorem capFlowL_spec (n : ℕ) (H : List (List ℕ × ℕ)) (u v k : ℕ) (hH : ∀ p ∈ H, ∀ x ∈ p.1, x < n)
    (hu : u < n) (hv : v < n) :
    (capFlowL n H u v k).1 ≤ k ∧
    (∀ S : Finset ℕ, u ∈ S → v ∉ S → (capFlowL n H u v k).1 ≤ cutL H S) ∧
    ((capFlowL n H u v k).1 < k →
      u ∈ (capFlowL n H u v k).2 ∧ v ∉ (capFlowL n H u v k).2 ∧
      (∀ x ∈ (capFlowL n H u v k).2, x < n) ∧
      cutL H (capFlowL n H u v k).2.toFinset = (capFlowL n H u v k).1) := by
  set N := n + 2 * H.length with hN
  set arcs := gadArcs n k 0 H with harcsDef
  have harcs : ∀ a ∈ arcs, a.1 < N ∧ a.2.1 < N := by
    intro a ha
    have := gadArcs_bound n k H 0 hH a ha
    simpa [hN] using this
  obtain ⟨m1, m2, m3⟩ := augLoop_main arcs N u v k harcs (by omega)
  set out := augLoop arcs N u v k ((keysOf arcs).map (fun key => (key, 0))) 0 with hout
  have hval : (capFlowL n H u v k).1 = out.1 := rfl
  have hwd : ∀ S : Finset ℕ, u ∈ S → v ∉ S → (capFlowL n H u v k).1 ≤ cutL H S := by
    intro S huS hvS
    obtain ⟨A, hA, hAV, hAE⟩ := exists_cutSet n H S
    have hcap := capSum_gadArcs_eq n k A S H 0 hAE
      (fun p hp x hx => hAV x (hH p hp x hx))
    rw [hval, ← hcap]
    exact m2 A hA ((hAV u hu).2 huS) (fun h => hvS ((hAV v hv).1 h))
  refine ⟨hval ▸ m1, hwd, fun hlt => ?_⟩
  rw [hval] at hlt
  obtain ⟨r1, r2, r3, r4⟩ := m3 hlt
  have hS : (capFlowL n H u v k).2 =
      (reach (resV arcs out.2) N u N).filter (fun x => decide (x < n)) := by
    simp only [capFlowL, ← harcsDef, ← hN, ← hout, if_pos hlt]
  have hmem : ∀ x, x ∈ (capFlowL n H u v k).2 ↔
      x ∈ reach (resV arcs out.2) N u N ∧ x < n := by
    intro x; rw [hS, List.mem_filter, decide_eq_true_eq]
  have hu' : u ∈ (capFlowL n H u v k).2 := (hmem u).2 ⟨r1, hu⟩
  have hv' : v ∉ (capFlowL n H u v k).2 := fun h => r2 ((hmem v).1 h).1
  refine ⟨hu', hv', fun x hx => ((hmem x).1 hx).2, ?_⟩
  have hfin : (capFlowL n H u v k).2.toFinset =
      (reach (resV arcs out.2) N u N).toFinset.filter (fun x => x < n) := by
    ext x; rw [List.mem_toFinset, hmem, Finset.mem_filter, List.mem_toFinset]
  have hle := cutL_le_capSum n k (reach (resV arcs out.2) N u N).toFinset H 0 hH
    (by rw [← harcsDef, r4]; exact hlt)
  rw [← harcsDef, r4, ← hfin] at hle
  have hge := hwd _ (List.mem_toFinset.2 hu') (fun h => hv' (List.mem_toFinset.1 h))
  rw [hval] at hge ⊢
  omega
theorem cutW_cons {n : ℕ} (p : Finset (Fin n) × ℕ) (H : List (Finset (Fin n) × ℕ)) (S : Finset (Fin n)) :
    cutW (p :: H) S = (if (p.1 ∩ S).Nonempty ∧ (p.1 \ S).Nonempty then p.2 else 0) + cutW H S := by
  unfold cutW
  rw [List.filter_cons]
  by_cases h : (p.1 ∩ S).Nonempty ∧ (p.1 \ S).Nonempty
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, if_false, zero_add]
theorem mem_toLE {n : ℕ} (e : Finset (Fin n)) (x : ℕ) : x ∈ toLE e ↔ ∃ a ∈ e, a.val = x := by
  simp [toLE]
theorem toLH_wf {n : ℕ} (H : List (Finset (Fin n) × ℕ)) : ∀ p ∈ toLH H, ∀ x ∈ p.1, x < n := by
  intro p hp x hx
  simp only [toLH, List.mem_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  obtain ⟨a, -, rfl⟩ := (mem_toLE q.1 x).1 hx
  exact a.isLt
theorem cutW_eq_cutL {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (S : Finset (Fin n)) :
    cutW H S = cutL (toLH H) (S.map Fin.valEmbedding) := by
  induction H with
  | nil => simp [cutW, cutL, toLH]
  | cons p H ih =>
    rw [cutW_cons, ih]
    have : toLH (p :: H) = (toLE p.1, p.2) :: toLH H := rfl
    rw [this, cutL_cons]
    congr 1
    have hc : ((p.1 ∩ S).Nonempty ∧ (p.1 \ S).Nonempty) ↔ crossB (toLE p.1) (S.map Fin.valEmbedding) = true := by
      rw [crossB_iff]
      simp only [mem_toLE, Finset.mem_map, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        rw [Finset.mem_inter] at ha; rw [Finset.mem_sdiff] at hb
        refine ⟨⟨a.val, ⟨a, ha.1, rfl⟩, a, ha.2, rfl⟩, ⟨b.val, ⟨b, hb.1, rfl⟩, ?_⟩⟩
        rintro ⟨c, hc, hcb⟩
        exact hb.2 (Fin.ext hcb ▸ hc)
      · rintro ⟨⟨x, ⟨a, ha, rfl⟩, c, hc, hca⟩, ⟨y, ⟨b, hb, rfl⟩, hy⟩⟩
        refine ⟨⟨a, Finset.mem_inter.2 ⟨ha, Fin.ext hca ▸ hc⟩⟩, ⟨b, Finset.mem_sdiff.2 ⟨hb, ?_⟩⟩⟩
        intro hbS; exact hy ⟨b, hbS, rfl⟩
    by_cases h : (p.1 ∩ S).Nonempty ∧ (p.1 \ S).Nonempty
    · rw [if_pos h, if_pos (hc.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
theorem cutW_compl {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (S : Finset (Fin n)) :
    cutW H Sᶜ = cutW H S := by
  unfold cutW
  congr 2
  apply List.filter_congr
  intro p _
  have e1 : p.1 ∩ Sᶜ = p.1 \ S := by ext x; simp
  have e2 : p.1 \ Sᶜ = p.1 ∩ S := by ext x; simp
  rw [e1, e2]
  apply decide_eq_decide.2
  tauto
theorem mem_map_val {n : ℕ} (S : Finset (Fin n)) (u : Fin n) :
    u.val ∈ S.map Fin.valEmbedding ↔ u ∈ S :=
  Finset.mem_map' Fin.valEmbedding
theorem mem_capFlow_snd {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (u v : Fin n) (k : ℕ) (x : Fin n) :
    x ∈ (capFlow H u v k).2 ↔ x.val ∈ (capFlowL n (toLH H) u.val v.val k).2 := by
  simp [capFlow]
theorem capFlow_le_cutW {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (u v : Fin n) (k : ℕ)
    (S : Finset (Fin n)) (hS : u ∈ S ↔ v ∉ S) : (capFlow H u v k).1 ≤ cutW H S := by
  obtain ⟨-, h2, -⟩ := capFlowL_spec n (toLH H) u.val v.val k (toLH_wf H) u.isLt v.isLt
  show (capFlowL n (toLH H) u.val v.val k).1 ≤ _
  by_cases hu : u ∈ S
  · rw [cutW_eq_cutL]
    exact h2 _ ((mem_map_val S u).2 hu) (fun h => hS.1 hu ((mem_map_val S v).1 h))
  · rw [← cutW_compl, cutW_eq_cutL]
    refine h2 _ ((mem_map_val _ u).2 (Finset.mem_compl.2 hu)) (fun h => ?_)
    have := Finset.mem_compl.1 ((mem_map_val _ v).1 h)
    exact hu (hS.2 this)
theorem capFlow_fst_le {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (u v : Fin n) (k : ℕ) :
    (capFlow H u v k).1 ≤ k :=
  (capFlowL_spec n (toLH H) u.val v.val k (toLH_wf H) u.isLt v.isLt).1
theorem capFlow_snd_spec {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (u v : Fin n) (k : ℕ)
    (hlt : (capFlow H u v k).1 < k) :
    u ∈ (capFlow H u v k).2 ∧ v ∉ (capFlow H u v k).2 ∧
      cutW H (capFlow H u v k).2.toFinset = (capFlow H u v k).1 := by
  obtain ⟨-, -, h3⟩ := capFlowL_spec n (toLH H) u.val v.val k (toLH_wf H) u.isLt v.isLt
  obtain ⟨r1, r2, r3, r4⟩ := h3 hlt
  refine ⟨(mem_capFlow_snd H u v k u).2 r1, fun h => r2 ((mem_capFlow_snd H u v k v).1 h), ?_⟩
  rw [cutW_eq_cutL]
  have : (capFlow H u v k).2.toFinset.map Fin.valEmbedding =
      (capFlowL n (toLH H) u.val v.val k).2.toFinset := by
    ext x
    simp only [Finset.mem_map, List.mem_toFinset, Fin.valEmbedding_apply, mem_capFlow_snd]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, r3 x hx⟩, hx, rfl⟩
  rw [this, r4]
  rfl
theorem sep_nonempty {n : ℕ} (f : Finset (Fin n) → ℕ) {u v : Fin n} (huv : u ≠ v) :
    {c : ℕ | ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ f S = c}.Nonempty :=
  ⟨f {u}, {u}, by simp [Finset.mem_singleton, Ne.symm huv], rfl⟩
theorem capFlow_fst {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (u v : Fin n) (k : ℕ) (huv : u ≠ v) :
    (capFlow H u v k).1 = min (lamW H u v) k := by
  have hle : (capFlow H u v k).1 ≤ lamW H u v :=
    le_csInf (sep_nonempty (cutW H) huv) (fun b ⟨S, hS, hb⟩ => hb ▸ capFlow_le_cutW H u v k S hS)
  have hk := capFlow_fst_le H u v k
  rcases Nat.lt_or_ge (capFlow H u v k).1 k with hlt | hge
  · obtain ⟨h1, h2, h3⟩ := capFlow_snd_spec H u v k hlt
    have : lamW H u v ≤ (capFlow H u v k).1 :=
      Nat.sInf_le ⟨_, by simp only [List.mem_toFinset]; exact ⟨fun _ => h2, fun _ => h1⟩, h3⟩
    omega
  · omega
end HypRecov.FLOW

end
section
namespace HypRecov.FLOW
open Finset
noncomputable def lamF {n : ℕ} (f : Finset (Fin n) → ℕ) (u v : Fin n) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ f S = c}
theorem lam_eq_lamF {n : ℕ} (E : Finset (Finset (Fin n))) (u v : Fin n) : lam E u v = lamF (cut E) u v := rfl
theorem lamW_eq_lamF {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (u v : Fin n) :
    lamW H u v = lamF (cutW H) u v := rfl
theorem le_lamF_iff {n : ℕ} (f : Finset (Fin n) → ℕ) {u v : Fin n} (huv : u ≠ v) (k : ℕ) :
    k ≤ lamF f u v ↔ ∀ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) → k ≤ f S := by
  constructor
  · intro h S hS
    exact le_trans h (Nat.sInf_le ⟨S, hS, rfl⟩)
  · intro h
    exact le_csInf (sep_nonempty f huv) (fun b ⟨S, hS, hb⟩ => hb ▸ h S hS)
theorem lamF_le {n : ℕ} (f : Finset (Fin n) → ℕ) {u v : Fin n} (S : Finset (Fin n))
    (hS : u ∈ S ↔ v ∉ S) : lamF f u v ≤ f S :=
  Nat.sInf_le ⟨S, hS, rfl⟩
theorem lamF_symm {n : ℕ} (f : Finset (Fin n) → ℕ) (u v : Fin n) : lamF f u v = lamF f v u := by
  unfold lamF
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨S, hS, hc⟩ <;> exact ⟨S, by tauto, hc⟩
theorem le_lamF_trans {n : ℕ} (f : Finset (Fin n) → ℕ) {u v w : Fin n} (k : ℕ) (huw : u ≠ w)
    (h1 : u = v ∨ k ≤ lamF f u v) (h2 : v = w ∨ k ≤ lamF f v w) : k ≤ lamF f u w := by
  rcases h1 with rfl | h1
  · rcases h2 with rfl | h2
    · exact absurd rfl huw
    · exact h2
  rcases h2 with rfl | h2
  · exact h1
  rw [le_lamF_iff f huw]
  intro S hS
  by_cases hv : (v ∈ S ↔ u ∈ S)
  · exact le_trans h2 (lamF_le f S (by tauto))
  · exact le_trans h1 (lamF_le f S (by tauto))
theorem le_lamF_congr {n : ℕ} (f g : Finset (Fin n) → ℕ) (k : ℕ) (h : ∀ S, min (f S) k = min (g S) k)
    {u v : Fin n} (huv : u ≠ v) : k ≤ lamF f u v ↔ k ≤ lamF g u v := by
  rw [le_lamF_iff f huv, le_lamF_iff g huv]
  have : ∀ S, k ≤ f S ↔ k ≤ g S := by
    intro S
    have := h S
    constructor
    · intro hf; rw [min_eq_right hf] at this
      by_contra hg; push Not at hg; rw [min_eq_left hg.le] at this; omega
    · intro hg; rw [min_eq_right hg] at this
      by_contra hf; push Not at hf; rw [min_eq_left hf.le] at this; omega
  exact forall_congr' (fun S => imp_congr_right (fun _ => this S))
noncomputable def relLam {n : ℕ} (f : Finset (Fin n) → ℕ) (k : ℕ) (x y : Fin n) : Bool :=
  decide (x = y ∨ k ≤ lamF f x y)
theorem relLam_refl {n : ℕ} (f : Finset (Fin n) → ℕ) (k : ℕ) (x : Fin n) : relLam f k x x = true := by
  simp [relLam]
theorem relLam_symm {n : ℕ} (f : Finset (Fin n) → ℕ) (k : ℕ) (x y : Fin n) :
    relLam f k x y = relLam f k y x := by
  unfold relLam
  apply decide_eq_decide.2
  rw [lamF_symm f x y, eq_comm]
theorem relLam_trans {n : ℕ} (f : Finset (Fin n) → ℕ) (k : ℕ) (x y z : Fin n)
    (h1 : relLam f k x y = true) (h2 : relLam f k y z = true) : relLam f k x z = true := by
  unfold relLam at *
  rw [decide_eq_true_eq] at *
  by_cases hxz : x = z
  · exact Or.inl hxz
  · exact Or.inr (le_lamF_trans f k hxz h1 h2)
theorem relLam_equivalence {n : ℕ} (f : Finset (Fin n) → ℕ) (k : ℕ) :
    Equivalence (fun x y => relLam f k x y = true) :=
  ⟨relLam_refl f k, fun h => (relLam_symm f k _ _) ▸ h, fun h1 h2 => relLam_trans f k _ _ _ h1 h2⟩
section classes
variable {n : ℕ} (r : Fin n → Fin n → Bool)
theorem mem_classesOf_iff (C : List (Fin n)) :
    C ∈ classesOf r ↔ ∃ x, (∀ y, y < x → r y x = false) ∧ C = (List.finRange n).filter (r x) := by
  simp only [classesOf, List.mem_map, List.mem_filter, List.mem_finRange, true_and, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, fun y hy => hx y trivial hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, fun y _ hy => hx y hy, rfl⟩
theorem mem_class_iff (x y : Fin n) : y ∈ (List.finRange n).filter (r x) ↔ r x y = true := by
  simp
variable (hs : ∀ x y, r x y = true → r y x = true)
  (ht : ∀ x y z, r x y = true → r y z = true → r x z = true)
include hs ht
theorem classesOf_pairwise (C : List (Fin n)) (hC : C ∈ classesOf r) (x y : Fin n) (hx : x ∈ C)
    (hy : y ∈ C) : r x y = true := by
  obtain ⟨m, -, rfl⟩ := (mem_classesOf_iff r C).1 hC
  rw [mem_class_iff] at hx hy
  exact ht _ _ _ (hs _ _ hx) hy
theorem classesOf_cover (x y : Fin n) (hxy : r x y = true) :
    ∃ C ∈ classesOf r, x ∈ C ∧ y ∈ C := by
  classical
  have hne : (Finset.univ.filter (fun z => r z x = true)).Nonempty := ⟨x, by simp [ht x y x hxy (hs x y hxy)]⟩
  set m := (Finset.univ.filter (fun z => r z x = true)).min' hne with hm
  have hmx : r m x = true := by
    have := Finset.min'_mem _ hne
    rw [← hm] at this
    simpa using this
  refine ⟨(List.finRange n).filter (r m), (mem_classesOf_iff r _).2 ⟨m, ?_, rfl⟩, ?_, ?_⟩
  · intro z hz
    by_contra hzm
    rw [Bool.not_eq_false] at hzm
    have hzx : r z x = true := ht _ _ _ hzm hmx
    have := Finset.min'_le (Finset.univ.filter (fun z => r z x = true)) z (by simpa using hzx)
    rw [← hm] at this
    exact absurd hz (not_lt.2 this)
  · rw [mem_class_iff]; exact hmx
  · rw [mem_class_iff]; exact ht _ _ _ hmx hxy
end classes
theorem relK_eq {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (k : ℕ) : relK H k = relLam (cutW H) k := by
  funext x y
  unfold relK relLam
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, decide_false, Bool.false_or, false_or]
    apply decide_eq_decide.2
    rw [capFlow_fst H x y k hxy, min_eq_right_iff, lamW_eq_lamF]
theorem classesK_eq {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (k : ℕ) :
    classesK H k = classesOf (relLam (cutW H) k) := by
  rw [classesK, relK_eq]
theorem relLam_congr {n : ℕ} (f g : Finset (Fin n) → ℕ) (k : ℕ) (h : ∀ S, min (f S) k = min (g S) k) :
    relLam f k = relLam g k := by
  funext x y
  unfold relLam
  apply decide_eq_decide.2
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, false_or]
    exact le_lamF_congr f g k h hxy
theorem classesK_eq_of_capped {n : ℕ} (H H' : List (Finset (Fin n) × ℕ)) (k : ℕ)
    (h : ∀ S : Finset (Fin n), min (cutW H S) k = min (cutW H' S) k) :
    classesK H k = classesK H' k := by
  rw [classesK_eq, classesK_eq, relLam_congr _ _ k h]
noncomputable def classesLam {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) : List (List (Fin n)) :=
  classesOf (fun x y => decide (x = y ∨ k ≤ lam E x y))
noncomputable def canonClasses {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) : List (List (Fin n)) :=
  (classesLam E k).filter (fun C => decide (2 ≤ C.length))
theorem classesLam_eq {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) :
    classesLam E k = classesOf (relLam (cut E) k) := rfl
theorem classesK_eq_lam {n : ℕ} (E : Finset (Finset (Fin n))) (H : List (Finset (Fin n) × ℕ)) (k : ℕ)
    (h : ∀ S : Finset (Fin n), min (cut E S) k = min (cutW H S) k) :
    classesK H k = classesLam E k := by
  rw [classesK_eq, classesLam_eq, relLam_congr (cutW H) (cut E) k (fun S => (h S).symm)]
theorem bigClassesK_eq_canon {n : ℕ} (E : Finset (Finset (Fin n))) (H : List (Finset (Fin n) × ℕ)) (k : ℕ)
    (h : ∀ S : Finset (Fin n), min (cut E S) k = min (cutW H S) k) :
    bigClassesK H k = canonClasses E k := by
  rw [bigClassesK, canonClasses, classesK_eq_lam E H k h]
end HypRecov.FLOW

end
section
namespace HypRecov.FLOW
open Finset
theorem cutW_append' {n : ℕ} (A B : List (Finset (Fin n) × ℕ)) (S : Finset (Fin n)) :
    cutW (A ++ B) S = cutW A S + cutW B S := by
  simp [cutW, List.filter_append]
theorem lam_le_cut {n : ℕ} (E : Finset (Finset (Fin n))) {x y : Fin n} (S : Finset (Fin n))
    (hS : x ∈ S ↔ y ∉ S) : lam E x y ≤ cut E S :=
  Nat.sInf_le ⟨S, hS, rfl⟩
theorem crisp_subset {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) : crisp E k ⊆ E := by
  intro e he
  simp only [crisp, Finset.mem_biUnion, bdry, Finset.mem_filter] at he
  obtain ⟨_, _, he, _⟩ := he
  exact he
theorem cross_of_sep {n : ℕ} (e S : Finset (Fin n)) {x y : Fin n} (hx : x ∈ e) (hy : y ∈ e)
    (hS : x ∈ S ↔ y ∉ S) : (e ∩ S).Nonempty ∧ (e \ S).Nonempty := by
  by_cases hxS : x ∈ S
  · exact ⟨⟨x, Finset.mem_inter.2 ⟨hx, hxS⟩⟩, ⟨y, Finset.mem_sdiff.2 ⟨hy, hS.1 hxS⟩⟩⟩
  · have hyS : y ∈ S := by by_contra h; exact hxS (hS.2 h)
    exact ⟨⟨y, Finset.mem_inter.2 ⟨hy, hyS⟩⟩, ⟨x, Finset.mem_sdiff.2 ⟨hx, hxS⟩⟩⟩
theorem le_lam_of_not_crisp {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (e : Finset (Fin n))
    (he : e ∈ E) (hc : e ∉ crisp E k) (x y : Fin n) (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    k ≤ lam E x y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hS, hcS⟩ := Nat.sInf_mem (sep_nonempty (cut E) hxy)
  apply hc
  simp only [crisp, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, bdry]
  refine ⟨S, ?_, he, cross_of_sep e S hx hy hS⟩
  rw [hcS]; exact hlt
theorem cutW_ones {n : ℕ} (L : List (Finset (Fin n))) (S : Finset (Fin n)) :
    cutW (L.map (fun e => (e, 1))) S =
      (L.filter (fun e => decide ((e ∩ S).Nonempty ∧ (e \ S).Nonempty))).length := by
  induction L with
  | nil => simp [cutW]
  | cons e L ih =>
    rw [List.map_cons, cutW_cons, ih, List.filter_cons]
    by_cases h : (e ∩ S).Nonempty ∧ (e \ S).Nonempty
    · simp [h, Nat.add_comm]
    · simp only [h, if_false, decide_false, Bool.false_eq_true, zero_add]
theorem cutW_consts_ge {n : ℕ} (Cls : List (Finset (Fin n))) (k : ℕ) (S : Finset (Fin n))
    (h : ∃ C ∈ Cls, (C ∩ S).Nonempty ∧ (C \ S).Nonempty) : k ≤ cutW (Cls.map (fun C => (C, k))) S := by
  induction Cls with
  | nil => simp at h
  | cons C Cls ih =>
    rw [List.map_cons, cutW_cons]
    obtain ⟨C', hC', hP⟩ := h
    rcases List.mem_cons.1 hC' with rfl | hC'
    · rw [if_pos hP]; omega
    · have := ih ⟨C', hC', hP⟩; omega
theorem cutW_consts_zero {n : ℕ} (Cls : List (Finset (Fin n))) (k : ℕ) (S : Finset (Fin n))
    (h : ∀ C ∈ Cls, ¬ ((C ∩ S).Nonempty ∧ (C \ S).Nonempty)) : cutW (Cls.map (fun C => (C, k))) S = 0 := by
  induction Cls with
  | nil => simp [cutW]
  | cons C Cls ih =>
    rw [List.map_cons, cutW_cons, if_neg (h C (by simp)),
      ih (fun C' hC' => h C' (List.mem_cons_of_mem _ hC'))]
theorem canon_general {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (L : List (Finset (Fin n)))
    (hL : L.Nodup) (hLc : L.toFinset = crisp E k) (Cls : List (Finset (Fin n)))
    (hC1 : ∀ C ∈ Cls, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → k ≤ lam E x y)
    (hC2 : ∀ x y : Fin n, x ≠ y → k ≤ lam E x y → ∃ C ∈ Cls, x ∈ C ∧ y ∈ C)
    (S : Finset (Fin n)) :
    min (cut E S) k = min (cutW (L.map (fun e => (e, 1)) ++ Cls.map (fun C => (C, k))) S) k := by
  rw [cutW_append']
  by_cases hA : ∃ C ∈ Cls, (C ∩ S).Nonempty ∧ (C \ S).Nonempty
  · obtain ⟨C, hC, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hA
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_sdiff] at hy
    have hxy : x ≠ y := by rintro rfl; exact hy.2 hx.2
    have h1 := le_trans (hC1 C hC x hx.1 y hy.1 hxy) (lam_le_cut E S ⟨fun _ => hy.2, fun _ => hx.2⟩)
    have h2 := cutW_consts_ge Cls k S ⟨C, hC, ⟨x, Finset.mem_inter.2 hx⟩, ⟨y, Finset.mem_sdiff.2 hy⟩⟩
    rw [min_eq_right h1, min_eq_right (by omega)]
  · push Not at hA
    rw [cutW_consts_zero Cls k S (fun C hC h => (Finset.nonempty_iff_ne_empty.1 h.2) (hA C hC h.1)), Nat.add_zero, cutW_ones]
    have hB : (crisp E k).filter (fun e => (e ∩ S).Nonempty ∧ (e \ S).Nonempty) = bdry E S := by
      ext e
      simp only [Finset.mem_filter, bdry]
      constructor
      · rintro ⟨hc, hx⟩; exact ⟨crisp_subset E k hc, hx⟩
      · rintro ⟨he, hx⟩
        refine ⟨?_, hx⟩
        by_contra hc
        obtain ⟨⟨x, hx1⟩, ⟨y, hy1⟩⟩ := hx
        rw [Finset.mem_inter] at hx1
        rw [Finset.mem_sdiff] at hy1
        have hxy : x ≠ y := by rintro rfl; exact hy1.2 hx1.2
        obtain ⟨C, hC, hxC, hyC⟩ :=
          hC2 x y hxy (le_lam_of_not_crisp E k e he hc x y hx1.1 hy1.1 hxy)
        exact (Finset.nonempty_iff_ne_empty.1 ⟨y, Finset.mem_sdiff.2 ⟨hyC, hy1.2⟩⟩)
          (hA C hC ⟨x, Finset.mem_inter.2 ⟨hxC, hx1.2⟩⟩)
    have hlen : (L.filter (fun e => decide ((e ∩ S).Nonempty ∧ (e \ S).Nonempty))).length =
        ((crisp E k).filter (fun e => (e ∩ S).Nonempty ∧ (e \ S).Nonempty)).card := by
      rw [← hLc, ← List.toFinset_card_of_nodup (hL.filter _)]
      congr 1
      ext e
      simp
    rw [hlen, hB]
    rfl
theorem relLam_cut_true {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (x y : Fin n) :
    relLam (cut E) k x y = true ↔ x = y ∨ k ≤ lam E x y := by
  simp [relLam, lam_eq_lamF]
theorem canonClasses_pairwise {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) :
    ∀ C ∈ (canonClasses E k).map List.toFinset, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → k ≤ lam E x y := by
  intro C hC x hx y hy hxy
  obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
  rw [List.mem_toFinset] at hx hy
  have hC'' : C' ∈ classesOf (relLam (cut E) k) := (List.mem_filter.1 hC').1
  have := classesOf_pairwise (relLam (cut E) k)
    (fun a b h => (relLam_symm _ k a b) ▸ h) (fun a b c h1 h2 => relLam_trans _ k a b c h1 h2)
    C' hC'' x y hx hy
  exact ((relLam_cut_true E k x y).1 this).resolve_left hxy
theorem canonClasses_cover {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) :
    ∀ x y : Fin n, x ≠ y → k ≤ lam E x y →
      ∃ C ∈ (canonClasses E k).map List.toFinset, x ∈ C ∧ y ∈ C := by
  intro x y hxy hk
  obtain ⟨C, hC, hxC, hyC⟩ := classesOf_cover (relLam (cut E) k)
    (fun a b h => (relLam_symm _ k a b) ▸ h) (fun a b c h1 h2 => relLam_trans _ k a b c h1 h2)
    x y ((relLam_cut_true E k x y).2 (Or.inr hk))
  refine ⟨C.toFinset, List.mem_map.2 ⟨C, ?_, rfl⟩, List.mem_toFinset.2 hxC, List.mem_toFinset.2 hyC⟩
  refine List.mem_filter.2 ⟨hC, ?_⟩
  have hsub : ({x, y} : Finset (Fin n)) ⊆ C.toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simpa
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at h1
  have h2 := List.toFinset_card_le C
  exact decide_eq_true (by omega)
theorem canonOut_cut {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (L : List (Finset (Fin n)))
    (hL : L.Nodup) (hLc : L.toFinset = crisp E k) (S : Finset (Fin n)) :
    min (cut E S) k =
      min (cutW (L.map (fun e => (e, 1)) ++ (canonClasses E k).map (fun C => (C.toFinset, k))) S) k := by
  have := canon_general E k L hL hLc ((canonClasses E k).map List.toFinset)
    (canonClasses_pairwise E k) (canonClasses_cover E k) S
  rw [List.map_map] at this
  exact this
theorem canonOut_cut_of_rep {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (H : List (Finset (Fin n) × ℕ))
    (hH : ∀ S : Finset (Fin n), min (cut E S) k = min (cutW H S) k)
    (L : List (Finset (Fin n))) (hL : L.Nodup) (hLc : L.toFinset = crisp E k) (S : Finset (Fin n)) :
    min (cut E S) k =
      min (cutW (L.map (fun e => (e, 1)) ++ (bigClassesK H k).map (fun C => (C.toFinset, k))) S) k := by
  rw [bigClassesK_eq_canon E H k hH]
  exact canonOut_cut E k L hL hLc S
theorem canonOut_cut_toList {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) (S : Finset (Fin n)) :
    min (cut E S) k =
      min (cutW ((crisp E k).toList.map (fun e => (e, 1)) ++
        (canonClasses E k).map (fun C => (C.toFinset, k))) S) k :=
  canonOut_cut E k _ (Finset.nodup_toList _) (Finset.toList_toFinset _) S
end HypRecov.FLOW

end
section
namespace HypRecov.K2
def adjB (C : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  !(a == b) && C.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))
def nbrs (n : ℕ) (C : List (ℕ × ℕ)) (w : ℕ) : List ℕ :=
  (List.range n).filter (adjB C w)
def starL (n : ℕ) (C : List (ℕ × ℕ)) : List (List ℕ × ℕ) :=
  (List.range n).map (fun w => (w :: nbrs n C w, 1))
def incL (n : ℕ) (C : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  (List.range n).filter
    (fun x => (List.range n).any (fun y => adjB C x y && (S.contains x != S.contains y)))
def brStep (n r : ℕ) (C : List (ℕ × ℕ)) (H : List (List ℕ × ℕ)) (acc : List (List ℕ)) (u v : ℕ) :
    List (List ℕ) :=
  let res := FLOW.capFlowL n H u v (r + 1)
  if res.1 = r then
    let U := incL n C res.2
    if acc.contains U || decide (n ≤ acc.length) then acc else U :: acc
  else acc
def bridgesRaw (n r : ℕ) (C : List (ℕ × ℕ)) : List (List ℕ) :=
  let H := starL n C
  (List.range n).foldl (fun acc u =>
    (List.range n).foldl (fun acc v => if u < v then brStep n r C H acc u v else acc) acc) []
def bridges (n r : ℕ) (C : List (ℕ × ℕ)) : List (List ℕ) :=
  (bridgesRaw n r C).insertionSort (· ≤ ·)
end HypRecov.K2

end
section
namespace HypRecov.K2
open Finset
theorem adjB_iff (C : List (ℕ × ℕ)) (a b : ℕ) :
    adjB C a b = true ↔ a ≠ b ∧ ((a, b) ∈ C ∨ (b, a) ∈ C) := by
  simp only [adjB, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h, p, hp, h1 | h1⟩
    · exact ⟨h, Or.inl (by obtain ⟨x, y⟩ := p; simp at h1; rw [← h1.1, ← h1.2]; exact hp)⟩
    · exact ⟨h, Or.inr (by obtain ⟨x, y⟩ := p; simp at h1; rw [← h1.1, ← h1.2]; exact hp)⟩
  · rintro ⟨h, h1 | h1⟩
    · exact ⟨h, _, h1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨h, _, h1, Or.inr ⟨rfl, rfl⟩⟩
theorem adjB_symm (C : List (ℕ × ℕ)) (a b : ℕ) : adjB C a b = adjB C b a := by
  rw [Bool.eq_iff_iff, adjB_iff, adjB_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, h2.symm⟩
theorem adjB_irrefl (C : List (ℕ × ℕ)) (a : ℕ) : adjB C a a = false := by
  rw [Bool.eq_false_iff]; intro h; exact ((adjB_iff C a a).1 h).1 rfl
def cGraph (n : ℕ) (C : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj a b := adjB C a.val b.val = true
  symm := ⟨fun a b h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun a h => by simp [adjB_irrefl] at h⟩
instance (n : ℕ) (C : List (ℕ × ℕ)) : DecidableRel (cGraph n C).Adj :=
  fun a b => inferInstanceAs (Decidable (adjB C a.val b.val = true))
def SepGood {n : ℕ} (G C : SimpleGraph (Fin n)) (h : ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v → ¬ C.Adj u v → ∀ X : Finset (Fin n), u ∉ X → v ∉ X → X.card < h →
    ∃ p : C.Walk u v, ∀ w ∈ p.support, w ∉ X
def ofT (n : ℕ) (T : Finset ℕ) : Finset (Fin n) := univ.filter (fun x => x.val ∈ T)
theorem mem_ofT {n : ℕ} (T : Finset ℕ) (x : Fin n) : x ∈ ofT n T ↔ x.val ∈ T := by
  simp [ofT]
theorem ofT_map (n : ℕ) (S : Finset (Fin n)) : ofT n (S.map Fin.valEmbedding) = S := by
  ext x
  simp only [ofT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, ha, h⟩ => Fin.ext h ▸ ha, fun h => ⟨x, h, rfl⟩⟩
theorem range_filter_eq (n : ℕ) (p : ℕ → Bool) :
    (List.range n).filter p = ((List.finRange n).filter (fun x => p x.val)).map Fin.val := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  rfl
theorem length_finRange_filter (n : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter (fun x => decide (p x))).length = (univ.filter p).card := by
  have hnd : ((List.finRange n).filter (fun x => decide (p x))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x; simp
theorem sum_ite_one (l : List ℕ) (p : ℕ → Bool) :
    (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases p a <;> simp; omega
theorem crossB_star (n : ℕ) (C : List (ℕ × ℕ)) (T : Finset ℕ) (w : ℕ) :
    FLOW.crossB (w :: nbrs n C w) T = true ↔ ∃ y < n, adjB C w y = true ∧ (w ∈ T ↔ y ∉ T) := by
  rw [FLOW.crossB_iff]
  simp only [List.mem_cons, nbrs, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨⟨x, hx, hxT⟩, ⟨y, hy, hyT⟩⟩
    rcases hx with rfl | ⟨hxn, hxa⟩
    · rcases hy with rfl | ⟨hyn, hya⟩
      · exact absurd hxT hyT
      · exact ⟨y, hyn, hya, ⟨fun _ => hyT, fun _ => hxT⟩⟩
    · by_cases hw : w ∈ T
      · rcases hy with rfl | ⟨hyn, hya⟩
        · exact absurd hw hyT
        · exact ⟨y, hyn, hya, ⟨fun _ => hyT, fun _ => hw⟩⟩
      · exact ⟨x, hxn, hxa, ⟨fun h => absurd h hw, fun h => absurd hxT h⟩⟩
  · rintro ⟨y, hyn, hya, hT⟩
    by_cases hw : w ∈ T
    · exact ⟨⟨w, Or.inl rfl, hw⟩, ⟨y, Or.inr ⟨hyn, hya⟩, hT.1 hw⟩⟩
    · have hy : y ∈ T := by tauto
      exact ⟨⟨y, Or.inr ⟨hyn, hya⟩, hy⟩, ⟨w, Or.inl rfl, hw⟩⟩
theorem cutL_starL (n : ℕ) (C : List (ℕ × ℕ)) (T : Finset ℕ) :
    FLOW.cutL (starL n C) T = (incident (cGraph n C) (ofT n T)).card := by
  unfold FLOW.cutL starL
  rw [List.map_map]
  have : ((fun p : List ℕ × ℕ => if FLOW.crossB p.1 T = true then p.2 else 0) ∘
      fun w => (w :: nbrs n C w, 1)) = fun w => if FLOW.crossB (w :: nbrs n C w) T then 1 else 0 := by
    funext w; simp
  rw [this, sum_ite_one, range_filter_eq, List.length_map]
  have h2 := length_finRange_filter n
    (fun x : Fin n => ∃ y : Fin n, (cGraph n C).Adj x y ∧ (x ∈ ofT n T ↔ y ∉ ofT n T))
  unfold incident
  rw [← h2]
  congr 2
  funext x
  rw [Bool.eq_iff_iff, crossB_star, decide_eq_true_iff]
  constructor
  · rintro ⟨y, hy, ha, hT⟩
    exact ⟨⟨y, hy⟩, ha, by rw [mem_ofT, mem_ofT]; exact hT⟩
  · rintro ⟨y, ha, hT⟩
    exact ⟨y.val, y.isLt, ha, by rw [mem_ofT, mem_ofT] at hT; exact hT⟩
theorem incL_eq (n : ℕ) (C : List (ℕ × ℕ)) (S : List ℕ) :
    incL n C S = FLOW.toLE (incident (cGraph n C) (ofT n S.toFinset)) := by
  unfold incL FLOW.toLE
  rw [range_filter_eq]
  congr 2
  funext x
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
  simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofT, List.mem_toFinset,
    List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨y, hy, ha, hne⟩
    refine ⟨⟨y, hy⟩, ha, ?_⟩
    by_cases hx : x.val ∈ S <;> by_cases hy' : y ∈ S <;> simp_all
  · rintro ⟨y, ha, hT⟩
    refine ⟨y.val, y.isLt, ha, ?_⟩
    by_cases hx : x.val ∈ S <;> by_cases hy' : y.val ∈ S <;> simp_all
end HypRecov.K2

end
section
namespace HypRecov.K2
open Finset
theorem sep_crossing_adj {n : ℕ} (G C : SimpleGraph (Fin n)) [DecidableRel C.Adj] (h : ℕ)
    (hgood : SepGood G C h) (S : Finset (Fin n)) (hb : (incident C S).card < h)
    (u v : Fin n) (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S) : C.Adj u v := by
  by_contra hC
  set X := ((incident C S).erase u).erase v with hX
  have hXc : X.card < h :=
    lt_of_le_of_lt ((Finset.card_erase_le).trans Finset.card_erase_le) hb
  obtain ⟨p, hp⟩ := hgood u v huv hC X (by simp [hX]) (by simp [hX]) hXc
  obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (S : Set (Fin n)) hu hv
  have hadj : C.Adj d.fst d.snd := d.adj
  have hfst : d.fst ∈ incident C S := by
    simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨d.snd, hadj, by simp_all⟩
  have hsnd : d.snd ∈ incident C S := by
    simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨d.fst, hadj.symm, by simp_all⟩
  have h1 := hp _ (p.dart_fst_mem_support_of_mem_darts hd)
  have h2 := hp _ (p.dart_snd_mem_support_of_mem_darts hd)
  have hfu : d.fst = u := by
    by_contra hne
    have : d.fst ≠ v := fun e => hv (e ▸ (show d.fst ∈ S from hd1))
    exact h1 (by simp [hX, hne, this, hfst])
  have hsv : d.snd = v := by
    by_contra hne
    have : d.snd ≠ u := fun e => hd2 (by rw [e]; exact hu)
    exact h2 (by simp [hX, hne, this, hsnd])
  exact hC (hfu ▸ hsv ▸ hadj)
theorem sep_incident_eq {n : ℕ} (G C : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (hCG : C ≤ G) (h : ℕ) (hgood : SepGood G C h) (S : Finset (Fin n))
    (hb : (incident C S).card < h) : incident C S = incident G S := by
  have key := sep_crossing_adj G C h hgood S hb
  ext x
  simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hxy, hs⟩
    exact ⟨y, hCG hxy, hs⟩
  · rintro ⟨y, hxy, hs⟩
    refine ⟨y, ?_, hs⟩
    by_cases hx : x ∈ S
    · exact key x y hxy hx (hs.mp hx)
    · have hy : y ∈ S := by tauto
      exact (key y x hxy.symm hy hx).symm
theorem incident_mono {n : ℕ} (G C : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (hCG : C ≤ G) (S : Finset (Fin n)) : incident C S ⊆ incident G S := by
  intro x
  simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨y, hxy, hs⟩
  exact ⟨y, hCG hxy, hs⟩
theorem incident_twoSection_eq {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    incident (twoSection E) S = (bdry E S).biUnion id := by
  ext v
  rw [incident, Finset.mem_filter, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, id, bdry, Finset.mem_filter, twoSection]
  constructor
  · rintro ⟨w, ⟨hne, e, he, hv, hw⟩, hvw⟩
    refine ⟨e, ⟨he, ?_, ?_⟩, hv⟩
    · by_cases hvS : v ∈ S
      · exact ⟨v, Finset.mem_inter.2 ⟨hv, hvS⟩⟩
      · exact ⟨w, Finset.mem_inter.2 ⟨hw, by tauto⟩⟩
    · by_cases hvS : v ∈ S
      · exact ⟨w, Finset.mem_sdiff.2 ⟨hw, hvw.1 hvS⟩⟩
      · exact ⟨v, Finset.mem_sdiff.2 ⟨hv, hvS⟩⟩
  · rintro ⟨e, ⟨he, ⟨a, ha⟩, ⟨b, hb⟩⟩, hv⟩
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    by_cases hvS : v ∈ S
    · refine ⟨b, ⟨?_, e, he, hv, hb.1⟩, ?_⟩
      · rintro rfl; exact hb.2 hvS
      · exact ⟨fun _ => hb.2, fun _ => hvS⟩
    · refine ⟨a, ⟨?_, e, he, hv, ha.1⟩, ?_⟩
      · rintro rfl; exact hvS ha.2
      · exact ⟨fun h => absurd h hvS, fun h => absurd ha.2 h⟩
theorem bdry_single_of_card {n : ℕ} (E : Finset (Finset (Fin n))) (r : ℕ)
    (hE : ∀ e ∈ E, e.card = r) (S : Finset (Fin n)) (hcard : (incident (twoSection E) S).card = r)
    (hpos : 0 < r) :
    ∃ e, bdry E S = {e} ∧ incident (twoSection E) S = e := by
  have hU := incident_twoSection_eq E S
  have hbE : ∀ e ∈ bdry E S, e ∈ E := fun e he => (Finset.mem_filter.1 he).1
  have hsub : ∀ e ∈ bdry E S, e ⊆ (bdry E S).biUnion id := fun e he =>
    Finset.subset_biUnion_of_mem id he
  rw [hU] at hcard ⊢
  have heq : ∀ e ∈ bdry E S, e = (bdry E S).biUnion id := fun e he =>
    Finset.eq_of_subset_of_card_le (hsub e he) (by rw [hcard, hE e (hbE e he)])
  have hne : (bdry E S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hcard
    simp at hcard
    omega
  obtain ⟨e, he⟩ := hne
  refine ⟨e, Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun f hf => ?_⟩, (heq e he).symm⟩
  rw [heq f hf, ← heq e he]
theorem mem_bdry_of_sep {n : ℕ} (E : Finset (Finset (Fin n))) (S e : Finset (Fin n)) (he : e ∈ E)
    (u v : Fin n) (hu : u ∈ e) (hv : v ∈ e) (huS : u ∈ S) (hvS : v ∉ S) : e ∈ bdry E S := by
  simp only [bdry, Finset.mem_filter]
  exact ⟨he, ⟨u, Finset.mem_inter.2 ⟨hu, huS⟩⟩, ⟨v, Finset.mem_sdiff.2 ⟨hv, hvS⟩⟩⟩
theorem bdry_compl {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    bdry E Sᶜ = bdry E S := by
  unfold bdry
  apply Finset.filter_congr
  intro e _
  have e1 : e ∩ Sᶜ = e \ S := by ext x; simp
  have e2 : e \ Sᶜ = e ∩ S := by ext x; simp
  rw [e1, e2]; tauto
theorem mem_crisp_two {n : ℕ} (E : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    e ∈ crisp E 2 ↔ ∃ S, bdry E S = {e} := by
  unfold crisp
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hS, he⟩
    have hS' : cut E S < 2 := (Finset.mem_filter.1 hS).2
    unfold cut at hS'
    refine ⟨S, ?_⟩
    have h1 : (bdry E S).card = 1 := by
      have := Finset.card_pos.2 ⟨e, he⟩; omega
    obtain ⟨f, hf⟩ := Finset.card_eq_one.1 h1
    rw [hf] at he ⊢; rw [Finset.mem_singleton.1 he]
  · rintro ⟨S, hS⟩
    exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold cut; rw [hS]; simp⟩, by rw [hS]; simp⟩
section Step
variable {n r h : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (hr : 0 < r)
  (C : List (ℕ × ℕ)) (hCG : cGraph n C ≤ twoSection E) (hrh : r < h)
  (hgood : SepGood (twoSection E) (cGraph n C) h)
include hE hr hCG hrh hgood
theorem step_sound (u v : Fin n) (hval : (FLOW.capFlowL n (starL n C) u.val v.val (r + 1)).1 = r) :
    ∃ e ∈ crisp E 2,
      incL n C (FLOW.capFlowL n (starL n C) u.val v.val (r + 1)).2 = FLOW.toLE e := by
  set res := FLOW.capFlowL n (starL n C) u.val v.val (r + 1) with hres
  have hwf : ∀ p ∈ starL n C, ∀ x ∈ p.1, x < n := by
    intro p hp x hx
    simp only [starL, List.mem_map, List.mem_range] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    simp only [List.mem_cons, nbrs, List.mem_filter, List.mem_range] at hx
    rcases hx with rfl | ⟨hx, -⟩ <;> assumption
  obtain ⟨-, -, h3⟩ := FLOW.capFlowL_spec n (starL n C) u.val v.val (r + 1) hwf u.isLt v.isLt
  obtain ⟨-, -, -, hcut⟩ := h3 (by rw [← hres, hval]; omega)
  rw [← hres, cutL_starL, hval] at hcut
  set SF := ofT n res.2.toFinset
  have hD2 := sep_incident_eq (twoSection E) (cGraph n C) hCG h hgood SF (by omega)
  rw [hD2] at hcut
  obtain ⟨e, he1, he2⟩ := bdry_single_of_card E r hE SF hcut hr
  refine ⟨e, (mem_crisp_two E e).2 ⟨SF, he1⟩, ?_⟩
  rw [incL_eq, hD2, he2]
theorem step_complete (u v : Fin n) (e S0 : Finset (Fin n)) (hS0 : bdry E S0 = {e})
    (hu : u ∈ e) (hv : v ∈ e) (huS : u ∈ S0 ↔ v ∉ S0) :
    (FLOW.capFlowL n (starL n C) u.val v.val (r + 1)).1 = r ∧
      incL n C (FLOW.capFlowL n (starL n C) u.val v.val (r + 1)).2 = FLOW.toLE e := by
  set res := FLOW.capFlowL n (starL n C) u.val v.val (r + 1) with hres
  have hwf : ∀ p ∈ starL n C, ∀ x ∈ p.1, x < n := by
    intro p hp x hx
    simp only [starL, List.mem_map, List.mem_range] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    simp only [List.mem_cons, nbrs, List.mem_filter, List.mem_range] at hx
    rcases hx with rfl | ⟨hx, -⟩ <;> assumption
  have heE : e ∈ E := (Finset.mem_filter.1 (hS0 ▸ Finset.mem_singleton_self e : e ∈ bdry E S0)).1
  obtain ⟨T0, hT0, huT, hvT⟩ : ∃ T0, bdry E T0 = {e} ∧ u ∈ T0 ∧ v ∉ T0 := by
    by_cases hu0 : u ∈ S0
    · exact ⟨S0, hS0, hu0, huS.1 hu0⟩
    · refine ⟨S0ᶜ, by rw [bdry_compl]; exact hS0, by simpa using hu0, ?_⟩
      have : v ∈ S0 := by tauto
      simpa using this
  obtain ⟨-, h2, h3⟩ := FLOW.capFlowL_spec n (starL n C) u.val v.val (r + 1) hwf u.isLt v.isLt
  have hle : res.1 ≤ r := by
    have := h2 (T0.map Fin.valEmbedding) ((FLOW.mem_map_val T0 u).2 huT)
      (fun hh => hvT ((FLOW.mem_map_val T0 v).1 hh))
    rw [cutL_starL, ofT_map] at this
    have hmono := Finset.card_le_card (incident_mono _ _ hCG T0)
    rw [incident_twoSection_eq, hT0] at hmono
    simp only [Finset.singleton_biUnion, id, hE e heE] at hmono
    rw [← hres] at this; omega
  obtain ⟨r1, r2, -, hcut⟩ := h3 (by rw [← hres]; omega)
  rw [← hres, cutL_starL] at hcut
  rw [← hres] at r1 r2
  set SF := ofT n res.2.toFinset
  have hD2 := sep_incident_eq (twoSection E) (cGraph n C) hCG h hgood SF (by omega)
  have huSF : u ∈ SF := (mem_ofT _ u).2 (List.mem_toFinset.2 r1)
  have hvSF : v ∉ SF := fun hh => r2 (List.mem_toFinset.1 ((mem_ofT _ v).1 hh))
  have heb : e ∈ bdry E SF := mem_bdry_of_sep E SF e heE u v hu hv huSF hvSF
  have hge : r ≤ (incident (twoSection E) SF).card := by
    rw [incident_twoSection_eq, ← hE e heE]
    exact Finset.card_le_card (Finset.subset_biUnion_of_mem id heb)
  rw [hD2] at hcut
  have hval : res.1 = r := by omega
  refine ⟨hval, ?_⟩
  obtain ⟨f, hf1, hf2⟩ := bdry_single_of_card E r hE SF (by omega) hr
  rw [hf1, Finset.mem_singleton] at heb
  rw [incL_eq, hD2, hf2, heb]
end Step
theorem card_lt_of_cuts {α ι : Type*} [DecidableEq α] [DecidableEq ι] (S : ι → α → Prop) :
    ∀ (m : ℕ) (V : Finset α) (I : Finset ι) (a b : ι → α), V.card = m →
    (∀ i ∈ I, a i ∈ V) → (∀ i ∈ I, b i ∈ V) → (∀ i ∈ I, S i (a i)) → (∀ i ∈ I, ¬ S i (b i)) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i (a j) ↔ S i (b j))) → I.card < V.card ∨ I = ∅ := by
  intro m
  induction m with
  | zero =>
    intro V I a b hV ha _ _ _ _
    right
    rw [Finset.card_eq_zero] at hV
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have := ha i hi
    rw [hV] at this; simp at this
  | succ m ih =>
    intro V I a b hV ha hb haS hbS hx
    rcases I.eq_empty_or_nonempty with hI | ⟨i0, hi0⟩
    · exact Or.inr hI
    left
    have hab : a i0 ≠ b i0 := fun h => hbS i0 hi0 (h ▸ haS i0 hi0)
    let φ : α → α := fun x => if x = b i0 then a i0 else x
    have hφV : ∀ x ∈ V, φ x ∈ V.erase (b i0) := by
      intro x hxV
      by_cases hxb : x = b i0
      · simp only [φ, if_pos hxb]; exact Finset.mem_erase.2 ⟨hab, ha i0 hi0⟩
      · simp only [φ, if_neg hxb]; exact Finset.mem_erase.2 ⟨hxb, hxV⟩
    have hφS : ∀ i ∈ I, i ≠ i0 → ∀ x, (S i (φ x) ↔ S i x) := by
      intro i hi hne x
      by_cases hxb : x = b i0
      · simp only [φ, if_pos hxb]; rw [hxb]; exact hx i hi i0 hi0 hne
      · simp only [φ, if_neg hxb]
    have hmemI : ∀ i ∈ I.erase i0, i ∈ I ∧ i ≠ i0 := fun i hi =>
      ⟨Finset.mem_of_mem_erase hi, Finset.ne_of_mem_erase hi⟩
    have hrec := ih (V.erase (b i0)) (I.erase i0) (φ ∘ a) (φ ∘ b)
      (by rw [Finset.card_erase_of_mem (hb i0 hi0), hV]; simp)
      (fun i hi => hφV _ (ha i (hmemI i hi).1)) (fun i hi => hφV _ (hb i (hmemI i hi).1))
      (fun i hi => (hφS i (hmemI i hi).1 (hmemI i hi).2 _).2 (haS i (hmemI i hi).1))
      (fun i hi h => hbS i (hmemI i hi).1 ((hφS i (hmemI i hi).1 (hmemI i hi).2 _).1 h))
      (fun i hi j hj hne => by
        simp only [Function.comp]
        rw [hφS i (hmemI i hi).1 (hmemI i hi).2, hφS i (hmemI i hi).1 (hmemI i hi).2]
        exact hx i (hmemI i hi).1 j (hmemI j hj).1 hne)
    have hI0 := Finset.card_pos.2 ⟨i0, hi0⟩
    rcases hrec with h | h
    · rw [Finset.card_erase_of_mem hi0, Finset.card_erase_of_mem (hb i0 hi0)] at h
      omega
    · have hI1 : I.card = 1 := by
        have := Finset.card_erase_of_mem hi0; rw [h] at this; simp at this; omega
      have h2 : ({a i0, b i0} : Finset α) ⊆ V := by
        intro x hxx
        rcases Finset.mem_insert.1 hxx with rfl | hxx
        · exact ha i0 hi0
        · rw [Finset.mem_singleton.1 hxx]; exact hb i0 hi0
      have := Finset.card_le_card h2
      rw [Finset.card_pair hab] at this
      omega
theorem crisp_two_subset {n : ℕ} (E : Finset (Finset (Fin n))) {e : Finset (Fin n)}
    (he : e ∈ crisp E 2) : e ∈ E := by
  obtain ⟨S, hS⟩ := (mem_crisp_two E e).1 he
  exact (Finset.mem_filter.1 (hS ▸ Finset.mem_singleton_self e : e ∈ bdry E S)).1
theorem card_crisp_two_le {n : ℕ} (E : Finset (Finset (Fin n))) : (crisp E 2).card ≤ n - 1 := by
  classical
  have hx : ∀ e : {e // e ∈ crisp E 2}, ∃ S : Finset (Fin n), ∃ a b : Fin n,
      bdry E S = {e.1} ∧ a ∈ e.1 ∧ b ∈ e.1 ∧ a ∈ S ∧ b ∉ S := by
    intro e
    obtain ⟨S, hS⟩ := (mem_crisp_two E e.1).1 e.2
    have heb : e.1 ∈ bdry E S := hS ▸ Finset.mem_singleton_self e.1
    obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.1 heb
    rw [Finset.mem_inter] at ha; rw [Finset.mem_sdiff] at hb
    exact ⟨S, a, b, hS, ha.1, hb.1, ha.2, hb.2⟩
  choose S a b hS using hx
  have key := card_lt_of_cuts (fun e x => x ∈ S e) _ Finset.univ Finset.univ a b rfl
    (by simp) (by simp) (fun e _ => (hS e).2.2.2.1) (fun e _ => (hS e).2.2.2.2) (by
      intro i _ j _ hne
      by_contra hc
      have hjE : j.1 ∈ E := crisp_two_subset E j.2
      have : j.1 ∈ bdry E (S i) := by
        by_cases ha : a j ∈ S i
        · exact mem_bdry_of_sep E (S i) j.1 hjE (a j) (b j) (hS j).2.1 (hS j).2.2.1 ha
            (fun hb => hc ⟨fun _ => hb, fun _ => ha⟩)
        · have hb : b j ∈ S i := by tauto
          exact mem_bdry_of_sep E (S i) j.1 hjE (b j) (a j) (hS j).2.2.1 (hS j).2.1 hb ha
      rw [(hS i).1, Finset.mem_singleton] at this
      exact hne (Subtype.ext this).symm)
  have hc : (Finset.univ : Finset {e // e ∈ crisp E 2}).card = (crisp E 2).card := by
    simp
  rcases key with h | h
  · rw [hc] at h; simp only [Finset.card_univ, Fintype.card_fin] at h; omega
  · have : (Finset.univ : Finset {e // e ∈ crisp E 2}).card = 0 := by rw [h]; rfl
    omega
theorem foldl_inv {α β : Type*} (g : α → β → α) (P : α → Prop) (l : List β)
    (hP : ∀ a, ∀ b ∈ l, P a → P (g a b)) : ∀ a, P a → P (l.foldl g a) := by
  induction l with
  | nil => intro a ha; exact ha
  | cons x l ih =>
    intro a ha
    exact ih (fun a b hb => hP a b (List.mem_cons_of_mem _ hb)) _ (hP a x (by simp) ha)
theorem foldl_mono {α β : Type*} (g : α → β → α) (P Q : α → Prop) (l : List β)
    (hP : ∀ a, ∀ b ∈ l, P a → P (g a b)) (hQ : ∀ a, ∀ b ∈ l, P a → Q a → Q (g a b)) :
    ∀ a, P a → Q a → Q (l.foldl g a) := by
  induction l with
  | nil => intro a _ hq; exact hq
  | cons x l ih =>
    intro a ha hq
    exact ih (fun a b hb => hP a b (List.mem_cons_of_mem _ hb))
      (fun a b hb => hQ a b (List.mem_cons_of_mem _ hb)) _ (hP a x (by simp) ha)
      (hQ a x (by simp) ha hq)
theorem foldl_hit {α β : Type*} (g : α → β → α) (P Q : α → Prop) (l : List β)
    (hP : ∀ a, ∀ b ∈ l, P a → P (g a b)) (hQ : ∀ a, ∀ b ∈ l, P a → Q a → Q (g a b))
    (b0 : β) (hb0 : b0 ∈ l) (hhit : ∀ a, P a → Q (g a b0)) :
    ∀ a, P a → Q (l.foldl g a) := by
  induction l with
  | nil => simp at hb0
  | cons x l ih =>
    intro a ha
    rcases List.mem_cons.1 hb0 with rfl | hb
    · exact foldl_mono g P Q l (fun a b hb => hP a b (List.mem_cons_of_mem _ hb))
        (fun a b hb => hQ a b (List.mem_cons_of_mem _ hb)) _ (hP a _ (by simp) ha) (hhit a ha)
    · exact ih (fun a b hb => hP a b (List.mem_cons_of_mem _ hb))
        (fun a b hb => hQ a b (List.mem_cons_of_mem _ hb)) hb _ (hP a x (by simp) ha)
def BrInv {n : ℕ} (E : Finset (Finset (Fin n))) (acc : List (List ℕ)) : Prop :=
  acc.Nodup ∧ ∀ l ∈ acc, ∃ e ∈ crisp E 2, l = FLOW.toLE e
theorem brStep_mono (n r : ℕ) (C : List (ℕ × ℕ)) (H : List (List ℕ × ℕ)) (acc : List (List ℕ))
    (u v : ℕ) (x : List ℕ) (hx : x ∈ acc) : x ∈ brStep n r C H acc u v := by
  unfold brStep
  dsimp only
  split_ifs <;> simp_all
theorem length_lt_of_inv {n : ℕ} (E : Finset (Finset (Fin n))) (acc : List (List ℕ))
    (hacc : BrInv E acc) (e : Finset (Fin n)) (he : e ∈ crisp E 2) (hne : FLOW.toLE e ∉ acc) :
    acc.length < n := by
  classical
  have hsub : acc.toFinset ⊂ (crisp E 2).image FLOW.toLE := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨FLOW.toLE e, Finset.mem_image_of_mem _ he, by simpa using hne⟩
    · intro l hl
      obtain ⟨f, hf, rfl⟩ := hacc.2 l (List.mem_toFinset.1 hl)
      exact Finset.mem_image_of_mem _ hf
  have h1 := Finset.card_lt_card hsub
  have h2 := Finset.card_image_le (s := crisp E 2) (f := FLOW.toLE)
  have h3 := card_crisp_two_le E
  rw [List.toFinset_card_of_nodup hacc.1] at h1
  have : 0 < (crisp E 2).card := Finset.card_pos.2 ⟨e, he⟩
  omega
theorem bridgesRaw_eq (n r : ℕ) (C : List (ℕ × ℕ)) :
    bridgesRaw n r C = (List.range n).foldl (fun acc u =>
      (List.range n).foldl (fun acc v => if u < v then brStep n r C (starL n C) acc u v else acc) acc) [] :=
  rfl
section Main
variable {n r h : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (hr : 0 < r)
  (C : List (ℕ × ℕ)) (hCG : cGraph n C ≤ twoSection E) (hrh : r < h)
  (hgood : SepGood (twoSection E) (cGraph n C) h)
include hE hr hCG hrh hgood
theorem brStep_inv (u v : Fin n) (acc : List (List ℕ)) (hacc : BrInv E acc) :
    BrInv E (brStep n r C (starL n C) acc u.val v.val) := by
  unfold brStep
  simp only
  split_ifs with h1 h2
  · exact hacc
  · obtain ⟨e, he, heq⟩ := step_sound E hE hr C hCG hrh hgood u v h1
    have hnot : incL n C (FLOW.capFlowL n (starL n C) u.val v.val (r + 1)).2 ∉ acc := by
      intro hm; apply h2; simp [hm]
    refine ⟨List.nodup_cons.2 ⟨hnot, hacc.1⟩, ?_⟩
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨e, he, heq⟩
    · exact hacc.2 l hl
  · exact hacc
theorem brStep_hit (u v : Fin n) (e S0 : Finset (Fin n)) (hS0 : bdry E S0 = {e})
    (hu : u ∈ e) (hv : v ∈ e) (huS : u ∈ S0 ↔ v ∉ S0) (acc : List (List ℕ)) (hacc : BrInv E acc) :
    FLOW.toLE e ∈ brStep n r C (starL n C) acc u.val v.val := by
  obtain ⟨h1, h2⟩ := step_complete E hE hr C hCG hrh hgood u v e S0 hS0 hu hv huS
  have he : e ∈ crisp E 2 := (mem_crisp_two E e).2 ⟨S0, hS0⟩
  by_cases hm : FLOW.toLE e ∈ acc
  · exact brStep_mono _ _ _ _ _ _ _ _ hm
  have hlen := length_lt_of_inv E acc hacc e he hm
  unfold brStep
  simp only [h1, h2, if_true]
  have : ¬ ((acc.contains (FLOW.toLE e) || decide (n ≤ acc.length)) = true) := by
    simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq]
    rintro (hh | hh)
    · exact hm hh
    · omega
  rw [if_neg this]
  exact List.mem_cons_self
theorem inner_inv (u : ℕ) (hu : u < n) (acc : List (List ℕ)) (hacc : BrInv E acc) :
    BrInv E ((List.range n).foldl
      (fun acc v => if u < v then brStep n r C (starL n C) acc u v else acc) acc) := by
  refine foldl_inv _ _ _ (fun a v hv ha => ?_) acc hacc
  split_ifs
  · exact brStep_inv E hE hr C hCG hrh hgood ⟨u, hu⟩ ⟨v, List.mem_range.1 hv⟩ a ha
  · exact ha
theorem bridgesRaw_inv : BrInv E (bridgesRaw n r C) := by
  rw [bridgesRaw_eq]
  refine foldl_inv _ _ _ (fun a u hu ha => inner_inv E hE hr C hCG hrh hgood u
    (List.mem_range.1 hu) a ha) [] ⟨List.nodup_nil, by simp⟩
theorem bridgesRaw_complete (e : Finset (Fin n)) (he : e ∈ crisp E 2) :
    FLOW.toLE e ∈ bridgesRaw n r C := by
  obtain ⟨S0, hS0⟩ := (mem_crisp_two E e).1 he
  have heb : e ∈ bdry E S0 := hS0 ▸ Finset.mem_singleton_self e
  obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.1 heb
  rw [Finset.mem_inter] at ha; rw [Finset.mem_sdiff] at hb
  have hab : a ≠ b := fun h => hb.2 (h ▸ ha.2)
  obtain ⟨u, v, huv, hu, hv, huS⟩ : ∃ u v : Fin n, u < v ∧ u ∈ e ∧ v ∈ e ∧ (u ∈ S0 ↔ v ∉ S0) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, ha.1, hb.1, ⟨fun _ => hb.2, fun _ => ha.2⟩⟩
    · exact ⟨b, a, h, hb.1, ha.1, ⟨fun h' => absurd h' hb.2, fun h' => absurd ha.2 h'⟩⟩
  rw [bridgesRaw_eq]
  refine foldl_hit _ (BrInv E) (fun acc => FLOW.toLE e ∈ acc) _
    (fun a u hu ha => inner_inv E hE hr C hCG hrh hgood u (List.mem_range.1 hu) a ha)
    (fun a u _ _ hq => foldl_mono _ (fun _ => True) _ _ (fun _ _ _ _ => trivial)
      (fun a' v _ _ hq' => by split_ifs <;> [exact brStep_mono _ _ _ _ _ _ _ _ hq'; exact hq'])
      a trivial hq)
    u.val (List.mem_range.2 u.isLt) ?_ [] ⟨List.nodup_nil, by simp⟩
  intro a ha
  refine foldl_hit _ (BrInv E) (fun acc => FLOW.toLE e ∈ acc) _
    (fun a' v hv ha' => by
      split_ifs
      · exact brStep_inv E hE hr C hCG hrh hgood u ⟨v, List.mem_range.1 hv⟩ a' ha'
      · exact ha')
    (fun a' v _ _ hq' => by split_ifs <;> [exact brStep_mono _ _ _ _ _ _ _ _ hq'; exact hq'])
    v.val (List.mem_range.2 v.isLt) ?_ a ha
  intro a' ha'
  rw [if_pos (show u.val < v.val from huv)]
  exact brStep_hit E hE hr C hCG hrh hgood u v e S0 hS0 hu hv huS a' ha'
theorem bridges_spec :
    (∀ l, l ∈ bridges n r C ↔ ∃ e ∈ crisp E 2, l = FLOW.toLE e) ∧
      (bridges n r C).Pairwise (· < ·) := by
  have hinv := bridgesRaw_inv E hE hr C hCG hrh hgood
  have hperm := List.perm_insertionSort (fun a b : List ℕ => a ≤ b) (bridgesRaw n r C)
  refine ⟨fun l => ?_, ?_⟩
  · rw [bridges, hperm.mem_iff]
    constructor
    · exact hinv.2 l
    · rintro ⟨e, he, rfl⟩; exact bridgesRaw_complete E hE hr C hCG hrh hgood e he
  · have hs := List.pairwise_insertionSort (fun a b : List ℕ => a ≤ b) (bridgesRaw n r C)
    have hnd : (bridges n r C).Nodup := hperm.nodup_iff.2 hinv.1
    exact (hs.and hnd).imp (fun hh => lt_of_le_of_ne hh.1 hh.2)
end Main
theorem ofT_toLE {n : ℕ} (e : Finset (Fin n)) : ofT n (FLOW.toLE e).toFinset = e := by
  ext x
  rw [mem_ofT, List.mem_toFinset, FLOW.mem_toLE]
  exact ⟨fun ⟨a, ha, h⟩ => Fin.ext h ▸ ha, fun h => ⟨x, h, rfl⟩⟩
theorem toLE_injective {n : ℕ} : Function.Injective (FLOW.toLE (n := n)) := by
  intro e f h
  rw [← ofT_toLE e, ← ofT_toLE f, h]
noncomputable def canonBr {n : ℕ} (E : Finset (Finset (Fin n))) : List (List ℕ) :=
  ((crisp E 2).toList.map FLOW.toLE).insertionSort (· ≤ ·)
theorem canonBr_spec {n : ℕ} (E : Finset (Finset (Fin n))) :
    (∀ l, l ∈ canonBr E ↔ ∃ e ∈ crisp E 2, l = FLOW.toLE e) ∧ (canonBr E).Pairwise (· < ·) := by
  have hperm := List.perm_insertionSort (fun a b : List ℕ => a ≤ b) ((crisp E 2).toList.map FLOW.toLE)
  refine ⟨fun l => ?_, ?_⟩
  · rw [canonBr, hperm.mem_iff, List.mem_map]
    simp only [Finset.mem_toList]
    exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  · have hs := List.pairwise_insertionSort (fun a b : List ℕ => a ≤ b) ((crisp E 2).toList.map FLOW.toLE)
    have hnd : (canonBr E).Nodup :=
      hperm.nodup_iff.2 ((List.nodup_map_iff toLE_injective).2 (Finset.nodup_toList _))
    exact (hs.and hnd).imp (fun hh => lt_of_le_of_ne hh.1 hh.2)
theorem eq_canonBr_of_spec {n : ℕ} (E : Finset (Finset (Fin n))) (l : List (List ℕ))
    (h1 : ∀ x, x ∈ l ↔ ∃ e ∈ crisp E 2, x = FLOW.toLE e) (h2 : l.Pairwise (· < ·)) :
    l = canonBr E :=
  List.Pairwise.eq_of_mem_iff h2 (canonBr_spec E).2 (fun x => by rw [h1, (canonBr_spec E).1])
section Main2
variable {n r h : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (hr : 0 < r)
  (C : List (ℕ × ℕ)) (hCG : cGraph n C ≤ twoSection E) (hrh : r < h)
  (hgood : SepGood (twoSection E) (cGraph n C) h)
include hE hr hCG hrh hgood
theorem bridges_eq_canonBr : bridges n r C = canonBr E :=
  eq_canonBr_of_spec E _ (bridges_spec E hE hr C hCG hrh hgood).1
    (bridges_spec E hE hr C hCG hrh hgood).2
theorem bridges_toFinset :
    ((bridges n r C).map (fun l => ofT n l.toFinset)).toFinset = crisp E 2 := by
  classical
  ext e
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨f, hf, rfl⟩ := ((bridges_spec E hE hr C hCG hrh hgood).1 l).1 hl
    rw [ofT_toLE]; exact hf
  · intro he
    exact ⟨FLOW.toLE e, ((bridges_spec E hE hr C hCG hrh hgood).1 _).2 ⟨e, he, rfl⟩, ofT_toLE e⟩
theorem bridges_length_le : (bridges n r C).length ≤ n - 1 := by
  rw [bridges_eq_canonBr E hE hr C hCG hrh hgood, canonBr, List.length_insertionSort,
    List.length_map, Finset.length_toList]
  exact card_crisp_two_le E
end Main2
theorem bridges_length_le_n (n r : ℕ) (C : List (ℕ × ℕ)) : (bridges n r C).length ≤ n := by
  rw [bridges, List.length_insertionSort, bridgesRaw_eq]
  have hstep : ∀ (H : List (List ℕ × ℕ)) acc u v, acc.length ≤ n → (brStep n r C H acc u v).length ≤ n := by
    intro H acc u v hacc
    unfold brStep
    dsimp only
    split_ifs with h1 h2
    · exact hacc
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
      simp only [List.length_cons]; omega
    · exact hacc
  refine foldl_inv _ (fun acc : List (List ℕ) => acc.length ≤ n) _ (fun a u _ ha => ?_) [] (by simp)
  refine foldl_inv _ (fun acc : List (List ℕ) => acc.length ≤ n) _ (fun a' v _ ha' => ?_) a ha
  split_ifs
  · exact hstep _ _ _ _ ha'
  · exact ha'
theorem mem_bridges_sub (n r : ℕ) (C : List (ℕ × ℕ)) (l : List ℕ) (hl : l ∈ bridges n r C) :
    ∀ x ∈ l, x < n := by
  rw [bridges, (List.perm_insertionSort _ _).mem_iff, bridgesRaw_eq] at hl
  revert hl
  refine foldl_inv _ (fun acc : List (List ℕ) => l ∈ acc → ∀ x ∈ l, x < n) _ (fun a u _ ha => ?_) []
    (by simp)
  refine foldl_inv _ (fun acc : List (List ℕ) => l ∈ acc → ∀ x ∈ l, x < n) _ (fun a' v _ ha' => ?_) a ha
  split_ifs
  · unfold brStep
    dsimp only
    split_ifs
    · exact ha'
    · intro hm
      rcases List.mem_cons.1 hm with rfl | hm
      · intro x hx
        simp only [incL, List.mem_filter, List.mem_range] at hx
        exact hx.1
      · exact ha' hm
    · exact ha'
  · exact ha'
end HypRecov.K2

end



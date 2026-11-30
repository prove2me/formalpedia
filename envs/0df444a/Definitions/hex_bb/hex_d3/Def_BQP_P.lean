-- Prove2me | Definitions.hex_bb.hex_d3.Def_BQP_P
-- name    : BQP_P
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:27:34.479897+00:00
-- url     : https://prove2.me/theorems/bbd39da6-1576-5e96-af4d-dc27aa59a714
-- title:
--   QPTAS: program semantics and cost
-- statement:
--   Semantics and cost of the full algorithm `qptasProgram` (Section 4, Theorem 1.1).
--
--   For $m\ge2$ machines, the program runs the reduction: it computes $P=\sum_jq_jp_j$, $\varepsilon=1/(5k)$ and the thresholds $T,\sigma,D$, splits the jobs into large, medium and small jobs, rounds the medium sizes geometrically, groups them into size classes and fills the memoized DP table. The table it outputs satisfies all the invariants used by the lookup policy: correct DP entries, closure, the root entry, and the list-scheduling data for the large and small jobs. Its charged cost is bounded by $2^{64}\,S^{24}$ steps plus the cost of the memoized DP, where $S=N+m+k+|I|+2$.
--
--   For $m=1$, the program outputs the SEPT order (non-decreasing $q_jp_j$), with cost polynomial in the input length.
-- source:
--   Junho Hwang, A QPTAS for Stochastic Scheduling of Bernoulli Jobs, STOC 2027 submission #427, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/427.pdf, Sections 2-4 and proof of Theorem 1.1 (pp. 6-14)

import Definitions.hex_18.hex_36.Def_BQP_H
import Definitions.hex_89.hex_e3.Def_BQP_E
section

open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace BernoulliQPTAS.Scheduling
namespace QP
namespace P

variable {N m : ℕ}

def CLe {α : Type} (x : Charged α) (a : α) (c : ℕ) : Prop := x.val = a ∧ x.cost ≤ c

def PLe {α : Type} (p : Prog N α) (T : Table N) (a : α) (T' : Table N) (c : ℕ) : Prop :=
  (p.run T).val = (a, T') ∧ (p.run T).cost ≤ c

theorem CLe.bind {α β : Type} {x : Charged α} {f : α → Charged β} {a : α} {b : β}
    {c1 c2 : ℕ} (h1 : CLe x a c1) (h2 : CLe (f a) b c2) : CLe (x >>= f) b (c1 + c2) := by
  obtain ⟨h1v, h1c⟩ := h1
  obtain ⟨h2v, h2c⟩ := h2
  have e : (x >>= f) = ⟨(f x.val).val, x.cost + (f x.val).cost⟩ := rfl
  rw [e, h1v]
  exact ⟨h2v, by simp only; omega⟩

theorem CLe.pure' {α : Type} (a : α) : CLe (pure a : Charged α) a 0 := ⟨rfl, le_refl _⟩

theorem CLe.mono {α : Type} {x : Charged α} {a : α} {c c' : ℕ} (h : CLe x a c) (hc : c ≤ c') :
    CLe x a c' := ⟨h.1, le_trans h.2 hc⟩

theorem CLe.self {α : Type} (x : Charged α) : CLe x x.val x.cost := ⟨rfl, le_refl _⟩

theorem PLe.bind {α β : Type} {x : Prog N α} {f : α → Prog N β} {T T1 T2 : Table N} {a : α}
    {b : β} {c1 c2 : ℕ} (h1 : PLe x T a T1 c1) (h2 : PLe (f a) T1 b T2 c2) :
    PLe (x >>= f) T b T2 (c1 + c2) := by
  obtain ⟨h1v, h1c⟩ := h1
  obtain ⟨h2v, h2c⟩ := h2
  have e : (x >>= f).run T = ⟨((f (x.run T).val.1).run (x.run T).val.2).val,
      (x.run T).cost + ((f (x.run T).val.1).run (x.run T).val.2).cost⟩ := rfl
  unfold PLe; rw [e, h1v]
  exact ⟨h2v, by simp only; omega⟩

theorem PLe.pure' {α : Type} (a : α) (T : Table N) : PLe (pure a : Prog N α) T a T 0 :=
  ⟨rfl, le_refl _⟩

theorem PLe.run' {α : Type} {x : Charged α} {a : α} {c : ℕ} (h : CLe x a c) (T : Table N) :
    PLe (run x : Prog N α) T a T c := by
  obtain ⟨hv, hc⟩ := h
  exact ⟨by simp [run, StateT.run, hv], hc⟩

theorem PLe.memWrite' (a : Addr) (e : Entry N) (T : Table N) :
    PLe (memWrite a e : Prog N Unit) T () (Function.update T a (some e)) (addrBits a + entryBits e) :=
  ⟨rfl, le_refl _⟩

theorem PLe.self {α : Type} (p : Prog N α) (T : Table N) :
    PLe p T (p.run T).val.1 (p.run T).val.2 (p.run T).cost := ⟨rfl, le_refl _⟩

theorem PLe.mono {α : Type} {p : Prog N α} {T T' : Table N} {a : α} {c c' : ℕ}
    (h : PLe p T a T' c) (hc : c ≤ c') : PLe p T a T' c' := ⟨h.1, le_trans h.2 hc⟩

theorem mapM_loop_CLe {α β : Type} (f : α → Charged β) (c : ℕ) :
    ∀ (l : List α) (bs : List β), (∀ x ∈ l, (f x).cost ≤ c) →
      CLe (List.mapM.loop f l bs) (bs.reverse ++ l.map (fun x => (f x).val)) (l.length * c)
  | [], bs, _ => by simpa [List.mapM.loop] using CLe.pure' bs.reverse
  | a :: l, bs, h => by
    have h1 : CLe (f a) (f a).val c := ⟨rfl, h a (by simp)⟩
    have h2 := mapM_loop_CLe f c l ((f a).val :: bs) (fun x hx => h x (by simp [hx]))
    have := CLe.bind (f := fun b => List.mapM.loop f l (b :: bs)) h1 h2
    refine ⟨this.1.trans (by simp), le_trans this.2 (by simp [Nat.succ_mul]; omega)⟩

theorem mapM_CLe {α β : Type} (f : α → Charged β) (c : ℕ) (l : List α)
    (h : ∀ x ∈ l, (f x).cost ≤ c) :
    CLe (l.mapM f) (l.map (fun x => (f x).val)) (l.length * c) := by
  have := mapM_loop_CLe f c l [] h
  simpa [List.mapM] using this

theorem partition_CLe {α : Type} (test : α → Charged Bool) (c : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, (test x).cost ≤ c) →
      CLe (partitionCharged test l)
        (l.filter (fun x => (test x).val), l.filter (fun x => !(test x).val)) (l.length * c)
  | [], _ => ⟨rfl, by simp [partitionCharged]; rfl⟩
  | x :: l, h => by
    have ih := partition_CLe test c l (fun y hy => h y (by simp [hy]))
    obtain ⟨ihv, ihc⟩ := ih
    have e : partitionCharged test (x :: l) = ⟨(if (test x).val then
        ((x :: (partitionCharged test l).val.1, (partitionCharged test l).val.2) : List α × List α)
        else ((partitionCharged test l).val.1, x :: (partitionCharged test l).val.2)),
        (partitionCharged test l).cost + ((test x).cost + 0)⟩ := by
      simp only [partitionCharged]
      generalize test x = tx
      obtain ⟨b, cb⟩ := tx
      cases b <;> rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [ihv]; rcases hb : (test x).val with _ | _ <;> simp [hb]
    · simp only; have := h x (by simp); simp only [List.length_cons, Nat.succ_mul]; omega

theorem insertBy_CLe {α : Type} (le : α → α → Charged Bool) (c : ℕ) (x : α) :
    ∀ (r : List α), (∀ y ∈ r, (le x y).cost ≤ c) →
      (insertBy le x r).val.Perm (x :: r) ∧ (insertBy le x r).cost ≤ r.length * c
  | [], _ => by simp [insertBy]; exact ⟨rfl, rfl⟩
  | y :: ys, h => by
    have ih := insertBy_CLe le c x ys (fun z hz => h z (by simp [hz]))
    have hy := h y (by simp)
    have e : insertBy le x (y :: ys) = ⟨(if (le x y).val then x :: y :: ys
        else y :: (insertBy le x ys).val),
        (le x y).cost + (if (le x y).val then 0 else (insertBy le x ys).cost + 0)⟩ := by
      simp only [insertBy]
      generalize le x y = tx
      obtain ⟨b, cb⟩ := tx
      cases b <;> rfl
    rw [e]
    rcases hb : (le x y).val with _ | _
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨?_, ?_⟩
      · exact ((ih.1.cons y).trans (List.Perm.swap x y ys))
      · simp only [List.length_cons, Nat.succ_mul]; omega
    · simp only [if_true]
      exact ⟨List.Perm.refl _, by simp only [List.length_cons, Nat.succ_mul]; omega⟩

theorem sortBy_CLe {α : Type} (le : α → α → Charged Bool) (c : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ∀ b ∈ l, (le a b).cost ≤ c) →
      (sortBy le l).val.Perm l ∧ (sortBy le l).cost ≤ l.length * l.length * c
  | [], _ => by simp [sortBy]; exact ⟨rfl, rfl⟩
  | x :: xs, h => by
    have ih := sortBy_CLe le c xs (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))
    have hi := insertBy_CLe le c x (sortBy le xs).val
      (fun y hy => h x (by simp) y (by simp [ih.1.mem_iff.mp hy]))
    have e : sortBy le (x :: xs) = ⟨(insertBy le x (sortBy le xs).val).val,
        (sortBy le xs).cost + (insertBy le x (sortBy le xs).val).cost⟩ := rfl
    rw [e]
    refine ⟨hi.1.trans (ih.1.cons x), ?_⟩
    have hl := ih.1.length_eq
    simp only [List.length_cons]
    rw [hl] at hi
    nlinarith [hi.2, ih.2]

def wRun (I : Instance N m) (addr : ℕ → Addr) (after : Addr) :
    ℕ → List (Fin N) → Table N → Table N
  | _, [], T => T
  | i, j :: rest, T => wRun I addr after (i + 1) rest (Function.update T (addr i)
      (some (.actual j (I.size j) (if rest.isEmpty then after else addr (i + 1))
        (if rest.isEmpty then after else addr (i + 1)))))

def wTests (I : Instance N m) (after : Addr) : ℕ → List (Fin N) → Table N → Table N
  | _, [], T => T
  | i, j :: rest, T => wTests I after (i + 1) rest (Function.update T (.test i)
      (some (.actual j (I.size j) (if rest.isEmpty then after else .test (i + 1)) (.list (i + 1)))))

theorem writeRun_PLe (I : Instance N m) (addr : ℕ → Addr) (after : Addr) (c1 c2 : ℕ)
    (hafter : addrBits after ≤ c2) :
    ∀ (l : List (Fin N)) (i : ℕ) (T : Table N),
      (∀ j ∈ l, 2 * (ratBits (I.size j) + natBits j.val) ≤ c1) →
      (∀ i', i ≤ i' → i' ≤ i + l.length → addrBits (addr i') ≤ c2) →
      PLe (writeRun I addr after i l) T () (wRun I addr after i l T) (l.length * (c1 + 3 * c2))
  | [], i, T, _, _ => by simpa [writeRun, wRun] using PLe.pure' () T
  | j :: rest, i, T, h1, h2 => by
    have ih := writeRun_PLe I addr after c1 c2 hafter rest (i + 1)
      (Function.update T (addr i) (some (.actual j (I.size j)
        (if rest.isEmpty then after else addr (i + 1))
        (if rest.isEmpty then after else addr (i + 1)))))
      (fun j' hj' => h1 j' (by simp [hj']))
      (fun i' hi1 hi2 => h2 i' (by omega) (by simp; omega))
    rw [writeRun]
    apply PLe.mono
    · apply PLe.bind (PLe.run' (CLe.self (readSize I j)) T)
      exact PLe.bind (PLe.memWrite' _ _ _) ih
    · have hj := h1 j (by simp)
      have ha := h2 i (le_refl _) (by simp)
      have hn : addrBits (if rest.isEmpty then after else addr (i + 1)) ≤ c2 := by
        split_ifs
        · exact hafter
        · exact h2 (i + 1) (by omega) (by simp)
      simp only [readSize, entryBits, List.length_cons]
      nlinarith

theorem wRun_other (I : Instance N m) (addr : ℕ → Addr) (after : Addr) :
    ∀ (l : List (Fin N)) (i : ℕ) (T : Table N) (a : Addr),
      (∀ n, n < l.length → a ≠ addr (i + n)) → wRun I addr after i l T a = T a
  | [], _, _, _, _ => rfl
  | j :: rest, i, T, a, h => by
    rw [wRun, wRun_other I addr after rest (i + 1) _ a (fun n hn => by
      have := h (n + 1) (by simp; omega); rwa [show i + (n + 1) = i + 1 + n by omega] at this)]
    rw [Function.update_of_ne (by simpa using h 0 (by simp))]

theorem wRun_at (I : Instance N m) (addr : ℕ → Addr) (after : Addr)
    (hinj : Function.Injective addr) :
    ∀ (l : List (Fin N)) (i : ℕ) (T : Table N) (n : ℕ) (hn : n < l.length),
      wRun I addr after i l T (addr (i + n)) = some (.actual l[n] (I.size l[n])
        (if n + 1 = l.length then after else addr (i + n + 1))
        (if n + 1 = l.length then after else addr (i + n + 1)))
  | [], _, _, _, hn => by simp at hn
  | j :: rest, i, T, 0, _ => by
    rw [wRun, wRun_other I addr after rest (i + 1) _ _ (fun n hn h => by
      have := hinj h; omega)]
    simp [List.isEmpty_iff, ← List.length_eq_zero_iff]
  | j :: rest, i, T, n + 1, hn => by
    rw [wRun, show i + (n + 1) = i + 1 + n by omega,
      wRun_at I addr after hinj rest (i + 1) _ n (by simpa using hn)]
    simp [show i + 1 + n + 1 = i + (n + 1) + 1 by omega]

theorem writeTests_PLe (I : Instance N m) (after : Addr) (c1 c2 : ℕ)
    (hafter : addrBits after ≤ c2) :
    ∀ (l : List (Fin N)) (i : ℕ) (T : Table N),
      (∀ j ∈ l, 2 * (ratBits (I.size j) + natBits j.val) ≤ c1) →
      (∀ i', i' ≤ i + l.length + 1 → natBits i' + 1 ≤ c2) →
      PLe (writeTests I after i l) T () (wTests I after i l T) (l.length * (c1 + 3 * c2))
  | [], i, T, _, _ => by simpa [writeTests, wTests] using PLe.pure' () T
  | j :: rest, i, T, h1, h2 => by
    have ih := writeTests_PLe I after c1 c2 hafter rest (i + 1)
      (Function.update T (.test i) (some (.actual j (I.size j)
        (if rest.isEmpty then after else .test (i + 1)) (.list (i + 1)))))
      (fun j' hj' => h1 j' (by simp [hj']))
      (fun i' hi => h2 i' (by simp; omega))
    rw [writeTests]
    apply PLe.mono
    · apply PLe.bind (PLe.run' (CLe.self (readSize I j)) T)
      exact PLe.bind (PLe.memWrite' _ _ _) ih
    · have hj := h1 j (by simp)
      have ha := h2 i (by simp; omega)
      have hl := h2 (i + 1) (by simp)
      have hn : addrBits (if rest.isEmpty then after else Addr.test (i + 1)) ≤ c2 := by
        split_ifs
        · exact hafter
        · exact hl
      simp only [readSize, entryBits, addrBits, List.length_cons] at hn ⊢
      nlinarith

theorem wTests_other (I : Instance N m) (after : Addr) :
    ∀ (l : List (Fin N)) (i : ℕ) (T : Table N) (a : Addr),
      (∀ n, a ≠ .test n) → wTests I after i l T a = T a
  | [], _, _, _, _ => rfl
  | j :: rest, i, T, a, h => by
    rw [wTests, wTests_other I after rest (i + 1) _ a h, Function.update_of_ne (h i)]

theorem wTests_other' (I : Instance N m) (after : Addr) :
    ∀ (l : List (Fin N)) (i : ℕ) (T : Table N) (a : ℕ), a < i →
      wTests I after i l T (.test a) = T (.test a)
  | [], _, _, _, _ => rfl
  | j :: rest, i, T, a, h => by
    rw [wTests, wTests_other' I after rest (i + 1) _ a (by omega),
      Function.update_of_ne (by simp; omega)]

theorem wTests_at (I : Instance N m) (after : Addr) :
    ∀ (l : List (Fin N)) (i : ℕ) (T : Table N) (n : ℕ) (hn : n < l.length),
      wTests I after i l T (.test (i + n)) = some (.actual l[n] (I.size l[n])
        (if n + 1 = l.length then after else .test (i + n + 1)) (.list (i + n + 1)))
  | [], _, _, _, hn => by simp at hn
  | j :: rest, i, T, 0, _ => by
    rw [wTests, wTests_other' I after rest (i + 1) _ _ (by omega)]
    simp [List.isEmpty_iff, ← List.length_eq_zero_iff]
  | j :: rest, i, T, n + 1, hn => by
    rw [wTests, show i + (n + 1) = i + 1 + n by omega,
      wTests_at I after rest (i + 1) _ n (by simpa using hn)]
    simp [show i + 1 + n + 1 = i + (n + 1) + 1 by omega]

theorem natBits_succ_le (a : ℕ) : natBits (a + 1) ≤ natBits a + 2 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · decide
  · calc natBits (a + 1) ≤ natBits (2 * a) := natBits_mono (by omega)
      _ ≤ natBits 2 + natBits a := natBits_mul_le 2 a
      _ = natBits a + 2 := by rw [show natBits 2 = 2 by decide]; ring

theorem natBits_add_le (a b : ℕ) : natBits (a + b) ≤ natBits a + natBits b + 4 := by
  calc natBits (a + b) ≤ natBits ((a + 1) * (b + 1)) := natBits_mono (by nlinarith)
    _ ≤ natBits (a + 1) + natBits (b + 1) := natBits_mul_le _ _
    _ ≤ natBits a + natBits b + 4 := by
        have := natBits_succ_le a; have := natBits_succ_le b; omega

theorem natBits_list_sum_le (xs : List ℕ) :
    natBits xs.sum ≤ (xs.map (fun x => natBits x + 4)).sum + 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    have := natBits_add_le x xs.sum; omega

theorem natBits_list_prod_le (xs : List ℕ) :
    natBits xs.prod ≤ (xs.map natBits).sum + 1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have := natBits_mul_le x xs.prod; omega

theorem list_sum_mul_den_int (xs : List ℚ) :
    ∃ z : ℤ, xs.sum * ((xs.map Rat.den).prod : ℕ) = z := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨x.num * ((xs.map Rat.den).prod : ℕ) + z * x.den, ?_⟩
    simp only [List.sum_cons, List.map_cons, List.prod_cons, Nat.cast_mul]
    have hx : x * (x.den : ℚ) = x.num := Rat.mul_den_eq_num x
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← hz, ← hx]
    ring

theorem abs_list_sum_le (xs : List ℚ) :
    |xs.sum| ≤ ((xs.map (fun x => x.num.natAbs)).sum : ℕ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    push_cast
    have hx : |x| ≤ (x.num.natAbs : ℚ) := by
      have h1 : x * (x.den : ℚ) = x.num := Rat.mul_den_eq_num x
      have h2 : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
      have h3 : |x| * (x.den : ℚ) = (x.num.natAbs : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← h1, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ x.den)]
      nlinarith [abs_nonneg x]
    calc |x + xs.sum| ≤ |x| + |xs.sum| := abs_add_le _ _
      _ ≤ _ := by push_cast at ih; linarith

theorem ratBits_list_sum_le (xs : List ℚ) :
    ratBits xs.sum ≤ 4 * (xs.map ratBits).sum + 3 := by
  have hD : 0 < (xs.map Rat.den).prod := by
    apply List.prod_pos; intro a ha; simp at ha; obtain ⟨x, _, rfl⟩ := ha; exact x.den_pos
  have h := ratBits_le_of_mul xs.sum _ _ hD (list_sum_mul_den_int xs) (abs_list_sum_le xs)
  have h1 := natBits_mul_le ((xs.map (fun x => x.num.natAbs)).sum) (xs.map Rat.den).prod
  have h2 := natBits_list_prod_le (xs.map Rat.den)
  have h3 := natBits_list_sum_le (xs.map (fun x => x.num.natAbs))
  have h4 : ((xs.map (fun x => x.num.natAbs)).map (fun x => natBits x + 4)).sum +
      2 * ((xs.map Rat.den).map natBits).sum ≤ 4 * (xs.map ratBits).sum := by
    simp only [List.map_map]
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum; intro x _
    simp only [Function.comp, ratBits]
    have := natBits_pos x.num.natAbs; have := natBits_pos x.den; omega
  omega

section InputBits
variable (I : Instance N m)

theorem sum_sp_le : ∑ j, (ratBits (I.size j) + ratBits (I.probability j)) ≤ inputLength I := by
  unfold inputLength; omega

theorem sp_le (j : Fin N) : ratBits (I.size j) + ratBits (I.probability j) ≤ inputLength I :=
  le_trans (Finset.single_le_sum (f := fun j => ratBits (I.size j) + ratBits (I.probability j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (sum_sp_le I)

theorem size_le (j : Fin N) : ratBits (I.size j) ≤ inputLength I := by
  have := sp_le I j; omega
theorem prob_le (j : Fin N) : ratBits (I.probability j) ≤ inputLength I := by
  have := sp_le I j; omega

theorem N_le_L : N ≤ inputLength I := by
  have h : ∑ _j : Fin N, 1 ≤ ∑ j, (ratBits (I.size j) + ratBits (I.probability j)) :=
    Finset.sum_le_sum (fun j _ => by have := two_le_ratBits (I.size j); omega)
  simp at h; have := sum_sp_le I; omega

theorem jbits_le (j : Fin N) : natBits j.val ≤ inputLength I := by
  have := natBits_le_self j.val; have := N_le_L I; have := j.isLt; omega

end InputBits

def muq (I : Instance N m) (j : Fin N) : ℚ := I.probability j * I.size j

theorem muq_bits (I : Instance N m) (j : Fin N) :
    ratBits (muq I j) ≤ ratBits (I.size j) + ratBits (I.probability j) := by
  have := ratBits_mul_le (I.probability j) (I.size j); unfold muq; omega

theorem sublist_muq_bits (I : Instance N m) (l : List (Fin N)) (hl : l.Sublist (List.finRange N)) :
    (l.map (fun j => ratBits (muq I j))).sum ≤ inputLength I := by
  have h1 : (l.map (fun j => ratBits (muq I j))).sum ≤
      ((List.finRange N).map (fun j => ratBits (muq I j))).sum :=
    (hl.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h2 : ((List.finRange N).map (fun j => ratBits (muq I j))).sum ≤
      ∑ j, (ratBits (I.size j) + ratBits (I.probability j)) := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    exact Finset.sum_le_sum (fun j _ => muq_bits I j)
  have := sum_sp_le I; omega

theorem prefix_bits (I : Instance N m) (pre : List (Fin N)) (hl : pre.Sublist (List.finRange N)) :
    ratBits ((pre.map (muq I)).sum) ≤ 4 * inputLength I + 3 := by
  have h := ratBits_list_sum_le (pre.map (muq I))
  rw [List.map_map] at h
  have := sublist_muq_bits I pre hl
  simp only [Function.comp_def] at h
  omega

def meanStep (I : Instance N m) (acc : ℚ) (j : Fin N) : Charged ℚ := do
  let p ← readSize I j
  let q ← readProbability I j
  let μ ← qMul q p
  qAdd acc μ

def meanStepCost (L : ℕ) : ℕ := 4 * L + 4 * L ^ 2 + (9 * L + 6) ^ 2

theorem meanStep_CLe (I : Instance N m) (pre : List (Fin N)) (j : Fin N)
    (hl : (pre ++ [j]).Sublist (List.finRange N)) :
    CLe (meanStep I ((pre.map (muq I)).sum) j) (((pre ++ [j]).map (muq I)).sum)
      (meanStepCost (inputLength I)) := by
  set L := inputLength I
  have hp := sp_le I j
  have hjb := jbits_le I j
  have hacc := prefix_bits I pre (List.sublist_append_left pre [j] |>.trans hl)
  have hacc' := prefix_bits I (pre ++ [j]) hl
  have hmu := muq_bits I j
  have hmul := ratBits_mul_le (I.probability j) (I.size j)
  refine ⟨?_, ?_⟩
  · simp [meanStep, readSize, readProbability, qMul, qAdd, qOp, muq]; rfl
  · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero] at hacc'
    show ratBits (I.size j) + natBits j.val + (ratBits (I.probability j) + natBits j.val +
      ((ratBits (I.probability j) + ratBits (I.size j) + ratBits (I.probability j * I.size j)) ^ 2 +
      (ratBits ((pre.map (muq I)).sum) + ratBits (I.probability j * I.size j) +
        ratBits ((pre.map (muq I)).sum + I.probability j * I.size j)) ^ 2)) ≤ meanStepCost L
    have hmj : muq I j = I.probability j * I.size j := rfl
    rw [hmj] at hacc' hmu
    unfold meanStepCost
    have e1 : (ratBits (I.probability j) + ratBits (I.size j) + ratBits (I.probability j * I.size j))
        ≤ 2 * L := by omega
    have e2 : (ratBits ((pre.map (muq I)).sum) + ratBits (I.probability j * I.size j) +
        ratBits ((pre.map (muq I)).sum + I.probability j * I.size j)) ≤ 9 * L + 6 := by omega
    have := Nat.pow_le_pow_left e1 2
    have := Nat.pow_le_pow_left e2 2
    nlinarith

theorem meanFold_CLe (I : Instance N m) :
    ∀ (l pre : List (Fin N)), pre ++ l = List.finRange N →
      CLe (l.foldlM (meanStep I) ((pre.map (muq I)).sum)) (((pre ++ l).map (muq I)).sum)
        (l.length * meanStepCost (inputLength I))
  | [], pre, _ => by simpa using CLe.pure' ((pre.map (muq I)).sum)
  | j :: l, pre, h => by
    rw [List.foldlM_cons]
    have h1 := meanStep_CLe I pre j (by rw [← h]; simp)
    have h2 := meanFold_CLe I l (pre ++ [j]) (by rw [← h]; simp)
    have := CLe.bind (f := fun s => l.foldlM (meanStep I) s) h1 h2
    refine ⟨by rw [this.1]; simp, le_trans this.2 (by simp [Nat.succ_mul]; omega)⟩

theorem meanCharged_CLe (I : Instance N m) :
    CLe (meanCharged I) (Pq I) (N * meanStepCost (inputLength I)) := by
  have h := meanFold_CLe I (List.finRange N) [] (by simp)
  have e : meanCharged I = (List.finRange N).foldlM (meanStep I) (([] : List (Fin N)).map (muq I)).sum := rfl
  rw [e]
  refine ⟨?_, by simpa using h.2⟩
  rw [h.1]; simp only [List.nil_append, Pq]
  rw [← List.ofFn_eq_map, List.sum_ofFn]; rfl

theorem Pq_bits (I : Instance N m) : ratBits (Pq I) ≤ 4 * inputLength I + 3 := by
  have := prefix_bits I (List.finRange N) (List.Sublist.refl _)
  have e : ((List.finRange N).map (muq I)).sum = Pq I := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]; rfl
  rwa [e] at this

theorem roundUp_CLe (base p : ℚ) (Rx : ℕ) :
    ∀ (fuel : ℕ) (x : ℚ), ratBits x + fuel * ratBits base ≤ Rx →
      (roundUp base p fuel x).cost ≤ fuel * (5 * (Rx + ratBits base + ratBits p) ^ 2) ∧
      ratBits (roundUp base p fuel x).val ≤ Rx
  | 0, x, h => by
    refine ⟨by simp [roundUp]; rfl, ?_⟩
    show ratBits x ≤ Rx
    omega
  | fuel + 1, x, h => by
    have hm := ratBits_mul_le x base
    by_cases hxp : x < p
    · have ih := roundUp_CLe base p Rx fuel (x * base) (by nlinarith)
      have e : roundUp base p (fuel + 1) x = ⟨(roundUp base p fuel (x * base)).val,
          (ratBits x + ratBits p) ^ 2 + ((ratBits x + ratBits base + ratBits (x * base)) ^ 2 +
            (roundUp base p fuel (x * base)).cost)⟩ := by
        simp only [roundUp, qLt, qMul, qOp, hxp, decide_true]; rfl
      rw [e]
      refine ⟨?_, ih.2⟩
      simp only
      have e1 : ratBits x + ratBits p ≤ Rx + ratBits base + ratBits p := by nlinarith
      have e2 : ratBits x + ratBits base + ratBits (x * base) ≤ 2 * (Rx + ratBits base + ratBits p) := by
        nlinarith
      have := Nat.pow_le_pow_left e1 2
      have := Nat.pow_le_pow_left e2 2
      nlinarith [ih.1]
    · have e : roundUp base p (fuel + 1) x = ⟨x, (ratBits x + ratBits p) ^ 2 + 0⟩ := by
        simp only [roundUp, qLt, hxp, decide_false]; rfl
      rw [e]
      refine ⟨?_, by show ratBits x ≤ Rx; nlinarith⟩
      simp only
      have e1 : ratBits x + ratBits p ≤ Rx + ratBits base + ratBits p := by nlinarith
      have := Nat.pow_le_pow_left e1 2
      nlinarith

theorem ratBits_one : ratBits (1 : ℚ) = 2 := by
  have h := ratBits_natCast 1
  rw [Nat.cast_one] at h
  rw [h]; decide

theorem ratBits_zero : ratBits (0 : ℚ) = 2 := by
  have h := ratBits_natCast 0
  rw [Nat.cast_zero] at h
  rw [h]; decide

theorem qOp_CLe (f : ℚ → ℚ → ℚ) (a b : ℚ) (R : ℕ) (ha : ratBits a ≤ R) (hb : ratBits b ≤ R)
    (hc : ratBits (f a b) ≤ R) : CLe (qOp f a b) (f a b) ((3 * R) ^ 2) :=
  ⟨rfl, Nat.pow_le_pow_left (by omega) 2⟩

theorem tick_CLe (c : ℕ) : CLe (tick c) () c := ⟨rfl, le_refl _⟩

section Red
variable (I : Instance N m) (k : ℕ)

def SS : ℕ := N + m + k + inputLength I + 2

def Bnd : ℕ := 2 ^ 40 * SS I k ^ 24

theorem L_le_SS : inputLength I + 2 ≤ SS I k := by unfold SS; omega
theorem N_le_SS : N ≤ SS I k := by unfold SS; omega
theorem m_le_SS : m ≤ SS I k := by unfold SS; omega
theorem k_le_SS : k + 2 ≤ SS I k := by unfold SS; omega
theorem two_le_SS : 2 ≤ SS I k := by unfold SS; omega
theorem N2_le_SS : N + 2 ≤ SS I k := by unfold SS; omega

theorem le_Bnd (x c e : ℕ) (hc : c ≤ 2 ^ 40) (he : e ≤ 24) (hx : x ≤ c * SS I k ^ e) :
    x ≤ Bnd I k := by
  have h1 : SS I k ^ e ≤ SS I k ^ 24 := Nat.pow_le_pow_right (by have := two_le_SS I k; omega) he
  unfold Bnd
  calc x ≤ c * SS I k ^ e := hx
    _ ≤ 2 ^ 40 * SS I k ^ 24 := Nat.mul_le_mul hc h1

theorem rN : ratBits (N : ℚ) ≤ SS I k := by
  rw [ratBits_natCast]; have := natBits_le_self N; have := N2_le_SS I k; omega

theorem rP : ratBits (Pq I) ≤ 4 * SS I k := by
  have := Pq_bits I; have := L_le_SS I k; omega

theorem rE : ratBits (epsQ k) ≤ 5 * SS I k := by
  unfold epsQ
  have h := ratBits_div_le 1 ((5 * k : ℕ) : ℚ)
  rw [ratBits_one, ratBits_natCast] at h
  have := natBits_le_self (5 * k); have := k_le_SS I k; have := two_le_SS I k; omega

theorem rNP : ratBits ((N : ℚ) * Pq I) ≤ 5 * SS I k := by
  have := ratBits_mul_le (N : ℚ) (Pq I); have := rN I k; have := rP I k; omega

theorem rT : ratBits (TQ I k) ≤ 10 * SS I k := by
  unfold TQ
  have := ratBits_div_le ((N : ℚ) * Pq I) (epsQ k); have := rNP I k; have := rE I k; omega

theorem rEP : ratBits (epsQ k * Pq I) ≤ 9 * SS I k := by
  have := ratBits_mul_le (epsQ k) (Pq I); have := rE I k; have := rP I k; omega

theorem rN2 : ratBits ((N : ℚ) * (N : ℚ)) ≤ 2 * SS I k := by
  have := ratBits_mul_le (N : ℚ) (N : ℚ); have := rN I k; omega

theorem rSig : ratBits (sigmaQ I k) ≤ 11 * SS I k := by
  unfold sigmaQ
  have := ratBits_div_le (epsQ k * Pq I) ((N : ℚ) * (N : ℚ)); have := rEP I k; have := rN2 I k
  omega

theorem rD : ratBits (DQ I k) ≤ 10 * SS I k := by
  unfold DQ
  have := ratBits_div_le (epsQ k * Pq I) (N : ℚ); have := rEP I k; have := rN I k; omega

theorem rBase : ratBits (baseQ k) ≤ 12 * SS I k := by
  unfold baseQ
  have := ratBits_add_le 1 (epsQ k); rw [ratBits_one] at this
  have := rE I k; have := two_le_SS I k; omega

theorem sq_step (R : ℕ) (hR : R ≤ 12 * SS I k) : (3 * R) ^ 2 ≤ Bnd I k := by
  apply le_Bnd I k _ 1296 2 (by norm_num) (by norm_num)
  have : 3 * R ≤ 36 * SS I k := by omega
  calc (3 * R) ^ 2 ≤ (36 * SS I k) ^ 2 := Nat.pow_le_pow_left this 2
    _ = 1296 * SS I k ^ 2 := by ring

end Red

theorem qMul_CLe (a b : ℚ) (R : ℕ) (ha : ratBits a ≤ R) (hb : ratBits b ≤ R)
    (hc : ratBits (a * b) ≤ R) : CLe (qMul a b) (a * b) ((3 * R) ^ 2) :=
  ⟨rfl, Nat.pow_le_pow_left (by simp only; omega) 2⟩

theorem qDiv_CLe (a b : ℚ) (R : ℕ) (ha : ratBits a ≤ R) (hb : ratBits b ≤ R)
    (hc : ratBits (a / b) ≤ R) : CLe (qDiv a b) (a / b) ((3 * R) ^ 2) :=
  ⟨rfl, Nat.pow_le_pow_left (by simp only; omega) 2⟩

theorem qAdd_CLe (a b : ℚ) (R : ℕ) (ha : ratBits a ≤ R) (hb : ratBits b ≤ R)
    (hc : ratBits (a + b) ≤ R) : CLe (qAdd a b) (a + b) ((3 * R) ^ 2) :=
  ⟨rfl, Nat.pow_le_pow_left (by simp only; omega) 2⟩

section Red2
variable (I : Instance N m) (k : ℕ)

theorem SS_pos : 1 ≤ SS I k := by have := two_le_SS I k; omega

theorem SSpow (a b : ℕ) (h : a ≤ b) : SS I k ^ a ≤ SS I k ^ b :=
  Nat.pow_le_pow_right (SS_pos I k) h

theorem SS_le_pow (b : ℕ) (h : 1 ≤ b) : SS I k ≤ SS I k ^ b := by
  have := SSpow I k 1 b h; simpa using this

def cpart : ℕ := 2 * SS I k + (12 * SS I k) ^ 2

theorem cpart_le : cpart I k ≤ 146 * SS I k ^ 2 := by
  unfold cpart
  have h1 := SS_le_pow I k 2 (by norm_num)
  have : (12 * SS I k) ^ 2 = 144 * SS I k ^ 2 := by ring
  omega

def testL (j : Fin N) : Charged Bool := readSize I j >>= fun p => qLe (TQ I k) p
def testS (j : Fin N) : Charged Bool := readSize I j >>= fun p => qLt p (sigmaQ I k)

theorem partLarge_CLe :
    CLe (partitionCharged (testL I k) (List.finRange N)) (largeL I k, restL I k)
      (N * cpart I k) := by
  have h := partition_CLe (testL I k) (cpart I k) (List.finRange N) (by
    intro j _
    show ratBits (I.size j) + natBits j.val + (ratBits (TQ I k) + ratBits (I.size j)) ^ 2 ≤ cpart I k
    have := size_le I j; have := jbits_le I j; have := rT I k; have := L_le_SS I k
    unfold cpart
    have : ratBits (TQ I k) + ratBits (I.size j) ≤ 12 * SS I k := by omega
    have := Nat.pow_le_pow_left this 2
    omega)
  exact ⟨h.1, by simpa using h.2⟩

theorem restL_length_le : (restL I k).length ≤ N := by
  unfold restL; have := List.length_filter_le (fun j => !decide (TQ I k ≤ I.size j)) (List.finRange N)
  simpa using this

theorem mediumL_length_le : (mediumL I k).length ≤ N := by
  unfold mediumL
  have := List.length_filter_le (fun j => !decide (I.size j < sigmaQ I k)) (restL I k)
  have := restL_length_le I k; omega

theorem smallL_length_le : (smallL I k).length ≤ N := by
  unfold smallL
  have := List.length_filter_le (fun j => decide (I.size j < sigmaQ I k)) (restL I k)
  have := restL_length_le I k; omega

theorem largeL_length_le : (largeL I k).length ≤ N := by
  unfold largeL
  have := List.length_filter_le (fun j => decide (TQ I k ≤ I.size j)) (List.finRange N)
  simpa using this

theorem partSmall_CLe :
    CLe (partitionCharged (testS I k) (restL I k)) (smallL I k, mediumL I k)
      (N * cpart I k) := by
  have h := partition_CLe (testS I k) (cpart I k) (restL I k) (by
    intro j _
    show ratBits (I.size j) + natBits j.val + (ratBits (I.size j) + ratBits (sigmaQ I k)) ^ 2 ≤
      cpart I k
    have := size_le I j; have := jbits_le I j; have := rSig I k; have := L_le_SS I k
    unfold cpart
    have : ratBits (I.size j) + ratBits (sigmaQ I k) ≤ 12 * SS I k := by omega
    have := Nat.pow_le_pow_left this 2
    omega)
  exact ⟨h.1, le_trans h.2 (Nat.mul_le_mul_right _ (restL_length_le I k))⟩

theorem fuel_le : roundFuel (N := N) k ≤ 126 * SS I k ^ 6 := by
  unfold roundFuel
  have h1 : N ^ 3 ≤ SS I k ^ 3 := Nat.pow_le_pow_left (N_le_SS I k) 3
  have h2 : (5 * k) ^ 3 ≤ (5 * SS I k) ^ 3 := Nat.pow_le_pow_left (by have := k_le_SS I k; omega) 3
  have h3 : N ^ 3 * (5 * k) ^ 3 ≤ SS I k ^ 3 * (5 * SS I k) ^ 3 := Nat.mul_le_mul h1 h2
  have h4 : SS I k ^ 3 * (5 * SS I k) ^ 3 = 125 * SS I k ^ 6 := by ring
  have h5 : 1 ≤ SS I k ^ 6 := Nat.one_le_pow _ _ (SS_pos I k)
  omega

def Rx : ℕ := 11 * SS I k + roundFuel (N := N) k * (12 * SS I k)

theorem Rx_le : Rx I k + 13 * SS I k ≤ 1536 * SS I k ^ 7 := by
  unfold Rx
  have h1 : roundFuel (N := N) k * (12 * SS I k) ≤ 126 * SS I k ^ 6 * (12 * SS I k) :=
    Nat.mul_le_mul_right _ (fuel_le I k)
  have h2 : 126 * SS I k ^ 6 * (12 * SS I k) = 1512 * SS I k ^ 7 := by ring
  have h3 := SS_le_pow I k 7 (by norm_num)
  omega

theorem rsz_bits (j : Fin N) : ratBits (rsz I k j) ≤ Rx I k := by
  have h := roundUp_CLe (baseQ k) (I.size j) (Rx I k) (roundFuel (N := N) k) (sigmaQ I k) (by
    unfold Rx
    have := rSig I k
    have := Nat.mul_le_mul_left (roundFuel (N := N) k) (rBase I k)
    omega)
  exact h.2

def roundF (j : Fin N) : Charged (ℚ × Fin N) :=
  readSize I j >>= fun p => roundUp (baseQ k) p (roundFuel (N := N) k) (sigmaQ I k) >>=
    fun p' => pure (p', j)

theorem roundF_cost (j : Fin N) : (roundF I k j).cost ≤ 2 ^ 31 * SS I k ^ 20 := by
  have h := roundUp_CLe (baseQ k) (I.size j) (Rx I k) (roundFuel (N := N) k) (sigmaQ I k) (by
    unfold Rx
    have := rSig I k
    have := Nat.mul_le_mul_left (roundFuel (N := N) k) (rBase I k)
    omega)
  show ratBits (I.size j) + natBits j.val +
    ((roundUp (baseQ k) (I.size j) (roundFuel (N := N) k) (sigmaQ I k)).cost + 0) ≤ _
  have hs := size_le I j; have hj := jbits_le I j; have hL := L_le_SS I k
  have hb := rBase I k
  have hX : Rx I k + ratBits (baseQ k) + ratBits (I.size j) ≤ 1536 * SS I k ^ 7 := by
    have := Rx_le I k; omega
  have hX2 : (Rx I k + ratBits (baseQ k) + ratBits (I.size j)) ^ 2 ≤ (1536 * SS I k ^ 7) ^ 2 :=
    Nat.pow_le_pow_left hX 2
  have hc : (roundUp (baseQ k) (I.size j) (roundFuel (N := N) k) (sigmaQ I k)).cost ≤
      126 * SS I k ^ 6 * (5 * (1536 * SS I k ^ 7) ^ 2) := by
    calc _ ≤ roundFuel (N := N) k * (5 * (Rx I k + ratBits (baseQ k) + ratBits (I.size j)) ^ 2) :=
          h.1
      _ ≤ 126 * SS I k ^ 6 * (5 * (1536 * SS I k ^ 7) ^ 2) :=
          Nat.mul_le_mul (fuel_le I k) (Nat.mul_le_mul_left 5 hX2)
  have he : 126 * SS I k ^ 6 * (5 * (1536 * SS I k ^ 7) ^ 2) = 1486356480 * SS I k ^ 20 := by ring
  have h20 := SS_le_pow I k 20 (by norm_num)
  have : (2:ℕ) ^ 31 = 2147483648 := by norm_num
  omega

theorem round_CLe :
    CLe ((mediumL I k).mapM (roundF I k)) (sizedL I k) (Bnd I k) := by
  have h := mapM_CLe (roundF I k) (2 ^ 31 * SS I k ^ 20) (mediumL I k)
    (fun j _ => roundF_cost I k j)
  refine ⟨h.1, le_trans h.2 ?_⟩
  apply le_Bnd I k _ (2 ^ 31) 21 (by norm_num) (by norm_num)
  calc (mediumL I k).length * (2 ^ 31 * SS I k ^ 20) ≤ SS I k * (2 ^ 31 * SS I k ^ 20) :=
        Nat.mul_le_mul_right _ (le_trans (mediumL_length_le I k) (N_le_SS I k))
    _ = 2 ^ 31 * SS I k ^ 21 := by ring

end Red2

theorem groupClasses_length_le : ∀ l : List (ℚ × ℚ × Fin N), (groupClasses l).length ≤ l.length
  | [] => by simp [groupClasses]
  | x :: xs => by
    have ih := groupClasses_length_le xs
    rw [groupClasses]
    split
    · next c cs h =>
      rw [h] at ih
      split <;> simp at ih ⊢ <;> omega
    · simp

theorem natBits_map_sum_le : ∀ l : List ℕ, (l.map natBits).sum ≤ l.sum + l.length
  | [] => by simp
  | x :: xs => by
    have := natBits_map_sum_le xs; have := natBits_le_self x
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

section Red3
variable (I : Instance N m) (k : ℕ)

def tripF (x : ℚ × Fin N) : Charged (ℚ × ℚ × Fin N) :=
  readProbability I x.2 >>= fun q => pure (x.1, q, x.2)

def tripL : List (ℚ × ℚ × Fin N) := (sizedL I k).map fun x => (x.1, I.probability x.2, x.2)

theorem sizedL_length_le : (sizedL I k).length ≤ SS I k := by
  unfold sizedL; rw [List.length_map]
  exact le_trans (mediumL_length_le I k) (N_le_SS I k)

theorem tripL_length_le : (tripL I k).length ≤ SS I k := by
  unfold tripL; rw [List.length_map]; exact sizedL_length_le I k

theorem trip_CLe : CLe ((sizedL I k).mapM (tripF I)) (tripL I k) (Bnd I k) := by
  have h := mapM_CLe (tripF I) (2 * SS I k) (sizedL I k) (by
    intro x _
    show ratBits (I.probability x.2) + natBits x.2.val + 0 ≤ 2 * SS I k
    have := prob_le I x.2; have := jbits_le I x.2; have := L_le_SS I k; omega)
  refine ⟨h.1, le_trans h.2 ?_⟩
  apply le_Bnd I k _ 2 2 (by norm_num) (by norm_num)
  calc (sizedL I k).length * (2 * SS I k) ≤ SS I k * (2 * SS I k) :=
        Nat.mul_le_mul_right _ (sizedL_length_le I k)
    _ = 2 * SS I k ^ 2 := by ring

theorem trip_mem (x : ℚ × ℚ × Fin N) (hx : x ∈ tripL I k) :
    ratBits x.1 + ratBits x.2.1 + natBits x.2.2.val ≤ 1536 * SS I k ^ 7 := by
  unfold tripL sizedL at hx
  simp only [List.map_map, List.mem_map, Function.comp_def] at hx
  obtain ⟨j, _, rfl⟩ := hx
  have := rsz_bits I k j; have := prob_le I j; have := jbits_le I j; have := L_le_SS I k
  have := Rx_le I k
  simp only; omega

theorem classLe_trip (a : ℚ × ℚ × Fin N) (ha : a ∈ tripL I k) (b : ℚ × ℚ × Fin N)
    (hb : b ∈ tripL I k) : (classLe a b).cost ≤ (2 * (1536 * SS I k ^ 7)) ^ 2 := by
  show (ratBits a.1 + ratBits a.2.1 + natBits a.2.2.val +
    ratBits b.1 + ratBits b.2.1 + natBits b.2.2.val) ^ 2 ≤ _
  apply Nat.pow_le_pow_left
  have := trip_mem I k a ha; have := trip_mem I k b hb; omega

theorem sort_CLe :
    CLe (sortBy classLe (tripL I k)) (sortBy classLe (tripL I k)).val (Bnd I k) := by
  have h := sortBy_CLe classLe ((2 * (1536 * SS I k ^ 7)) ^ 2) (tripL I k) (classLe_trip I k)
  refine ⟨rfl, le_trans h.2 ?_⟩
  apply le_Bnd I k _ 9437184 16 (by norm_num) (by norm_num)
  have hl := tripL_length_le I k
  calc (tripL I k).length * (tripL I k).length * (2 * (1536 * SS I k ^ 7)) ^ 2
      ≤ SS I k * SS I k * (2 * (1536 * SS I k ^ 7)) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)
    _ = 9437184 * SS I k ^ 16 := by ring

theorem sorted_perm : (sortBy classLe (tripL I k)).val.Perm (tripL I k) :=
  (sortBy_CLe classLe _ (tripL I k) (classLe_trip I k)).1

theorem tickSum_CLe :
    CLe (tick (((sortBy classLe (tripL I k)).val.map fun x => ratBits x.1 + natBits x.2.2.val).sum))
      () (Bnd I k) := by
  refine ⟨rfl, ?_⟩
  show (((sortBy classLe (tripL I k)).val.map fun x => ratBits x.1 + natBits x.2.2.val).sum) ≤ _
  have hp := sorted_perm I k
  have h1 := List.sum_le_card_nsmul ((sortBy classLe (tripL I k)).val.map
    fun x => ratBits x.1 + natBits x.2.2.val) (1536 * SS I k ^ 7) (by
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := trip_mem I k x (hp.subset hx); omega)
  rw [List.length_map, hp.length_eq, smul_eq_mul] at h1
  apply le_Bnd I k _ 1536 8 (by norm_num) (by norm_num)
  calc _ ≤ _ := h1
    _ ≤ SS I k * (1536 * SS I k ^ 7) := Nat.mul_le_mul_right _ (tripL_length_le I k)
    _ = 1536 * SS I k ^ 8 := by ring

theorem classesL_length_le : (classesL I k).length ≤ SS I k := by
  have h := groupClasses_length_le (sortBy classLe (tripL I k)).val
  rw [(sorted_perm I k).length_eq] at h
  exact le_trans h (tripL_length_le I k)

theorem tickM_CLe : CLe (tick (m + (classesL I k).length)) () (Bnd I k) := by
  refine ⟨rfl, ?_⟩
  show m + (classesL I k).length ≤ _
  apply le_Bnd I k _ 2 1 (by norm_num) (by norm_num)
  have := classesL_length_le I k; have := m_le_SS I k; simp; omega

def solveP (T : Table N) :=
  (solve I (5 * k) (classesL I k) (sizedL I k).length (rel0 (m := m)) (counts0 I k)).run T

theorem buildDP_PLe (T : Table N) :
    PLe (buildDP I (5 * k) (sizedL I k)) T (dpRoot I k) (solveP I k T).val.2
      (4 * Bnd I k + (solveP I k T).cost) := by
  unfold buildDP
  apply PLe.mono
  · apply PLe.bind (PLe.run' (trip_CLe I k) T)
    apply PLe.bind (PLe.run' (sort_CLe I k) T)
    apply PLe.bind (PLe.run' (tickSum_CLe I k) T)
    apply PLe.bind (PLe.run' (tickM_CLe I k) T)
    apply PLe.bind (PLe.self (solve I (5 * k) (classesL I k) (sizedL I k).length (rel0 (m := m))
      (counts0 I k)) T)
    exact PLe.pure' _ _
  · unfold solveP; omega

end Red3

section Red4
variable (I : Instance N m) (k : ℕ)

theorem mean_CLe : CLe (meanCharged I) (Pq I) (Bnd I k) := by
  have h := meanCharged_CLe I
  refine ⟨h.1, le_trans h.2 ?_⟩
  apply le_Bnd I k _ 89 3 (by norm_num) (by norm_num)
  have hL := L_le_SS I k
  have h1 : meanStepCost (inputLength I) ≤ 89 * SS I k ^ 2 := by
    unfold meanStepCost
    have a1 : 4 * inputLength I ≤ 4 * SS I k ^ 2 := by
      have := SS_le_pow I k 2 (by norm_num); omega
    have a2 : 4 * inputLength I ^ 2 ≤ 4 * SS I k ^ 2 := by
      have := Nat.pow_le_pow_left (show inputLength I ≤ SS I k by omega) 2; omega
    have a3 : (9 * inputLength I + 6) ^ 2 ≤ (9 * SS I k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have a4 : (9 * SS I k) ^ 2 = 81 * SS I k ^ 2 := by ring
    omega
  calc N * meanStepCost (inputLength I) ≤ SS I k * (89 * SS I k ^ 2) :=
        Nat.mul_le_mul (N_le_SS I k) h1
    _ = 89 * SS I k ^ 3 := by ring

theorem tick1_CLe : CLe (tick (natBits N + natBits k)) () (Bnd I k) := by
  refine ⟨rfl, ?_⟩
  show natBits N + natBits k ≤ _
  apply le_Bnd I k _ 2 1 (by norm_num) (by norm_num)
  have := natBits_le_self N; have := natBits_le_self k; have := N2_le_SS I k
  have := k_le_SS I k; simp; omega

theorem NP_CLe : CLe (qMul (N : ℚ) (Pq I)) ((N : ℚ) * Pq I) (Bnd I k) := by
  have h := qMul_CLe (N : ℚ) (Pq I) (12 * SS I k) (by have := rN I k; omega)
    (by have := rP I k; omega) (by have := rNP I k; omega)
  exact ⟨h.1, le_trans h.2 (sq_step I k _ le_rfl)⟩

theorem T_CLe : CLe (qDiv ((N : ℚ) * Pq I) (epsQ k)) (TQ I k) (Bnd I k) := by
  have h := qDiv_CLe ((N : ℚ) * Pq I) (epsQ k) (12 * SS I k) (by have := rNP I k; omega)
    (by have := rE I k; omega) (by have := rT I k; unfold TQ at this; omega)
  exact ⟨h.1, le_trans h.2 (sq_step I k _ le_rfl)⟩

theorem EP_CLe : CLe (qMul (epsQ k) (Pq I)) (epsQ k * Pq I) (Bnd I k) := by
  have h := qMul_CLe (epsQ k) (Pq I) (12 * SS I k) (by have := rE I k; omega)
    (by have := rP I k; omega) (by have := rEP I k; omega)
  exact ⟨h.1, le_trans h.2 (sq_step I k _ le_rfl)⟩

theorem NN_CLe : CLe (qMul (N : ℚ) (N : ℚ)) ((N : ℚ) * (N : ℚ)) (Bnd I k) := by
  have h := qMul_CLe (N : ℚ) (N : ℚ) (12 * SS I k) (by have := rN I k; omega)
    (by have := rN I k; omega) (by have := rN2 I k; omega)
  exact ⟨h.1, le_trans h.2 (sq_step I k _ le_rfl)⟩

theorem Sig_CLe : CLe (qDiv (epsQ k * Pq I) ((N : ℚ) * (N : ℚ))) (sigmaQ I k) (Bnd I k) := by
  have h := qDiv_CLe (epsQ k * Pq I) ((N : ℚ) * (N : ℚ)) (12 * SS I k) (by have := rEP I k; omega)
    (by have := rN2 I k; omega) (by have := rSig I k; unfold sigmaQ at this; omega)
  exact ⟨h.1, le_trans h.2 (sq_step I k _ le_rfl)⟩

theorem D_CLe : CLe (qDiv (epsQ k * Pq I) (N : ℚ)) (DQ I k) (Bnd I k) := by
  have h := qDiv_CLe (epsQ k * Pq I) (N : ℚ) (12 * SS I k) (by have := rEP I k; omega)
    (by have := rN I k; omega) (by have := rD I k; unfold DQ at this; omega)
  exact ⟨h.1, le_trans h.2 (sq_step I k _ le_rfl)⟩

theorem base_CLe : CLe (qAdd 1 (epsQ k)) (baseQ k) (Bnd I k) := by
  have h := qAdd_CLe 1 (epsQ k) (12 * SS I k) (by rw [ratBits_one]; have := two_le_SS I k; omega)
    (by have := rE I k; omega) (by have := rBase I k; unfold baseQ at this; omega)
  exact ⟨h.1, le_trans h.2 (sq_step I k _ le_rfl)⟩

theorem part_bound : N * cpart I k ≤ Bnd I k := by
  apply le_Bnd I k _ 146 3 (by norm_num) (by norm_num)
  calc N * cpart I k ≤ SS I k * (146 * SS I k ^ 2) := Nat.mul_le_mul (N_le_SS I k) (cpart_le I k)
    _ = 146 * SS I k ^ 3 := by ring

theorem partLarge_CLe' :
    CLe (partitionCharged (testL I k) (List.finRange N)) (largeL I k, restL I k) (Bnd I k) :=
  CLe.mono (partLarge_CLe I k) (part_bound I k)

theorem partSmall_CLe' :
    CLe (partitionCharged (testS I k) (restL I k)) (smallL I k, mediumL I k) (Bnd I k) :=
  CLe.mono (partSmall_CLe I k) (part_bound I k)

theorem tickF_CLe : CLe (tick (natBits (N ^ 3 * (5 * k) ^ 3 + 1) + N)) () (Bnd I k) := by
  refine ⟨rfl, ?_⟩
  show natBits (N ^ 3 * (5 * k) ^ 3 + 1) + N ≤ _
  apply le_Bnd I k _ 128 6 (by norm_num) (by norm_num)
  have h1 := natBits_le_self (N ^ 3 * (5 * k) ^ 3 + 1)
  have h2 := fuel_le I k; unfold roundFuel at h2
  have h3 := SS_le_pow I k 6 (by norm_num)
  have h4 := N_le_SS I k
  omega

theorem write_bound (l : List (Fin N)) (hl : l.length ≤ N) :
    l.length * (4 * SS I k + 3 * (2 * SS I k)) ≤ Bnd I k := by
  apply le_Bnd I k _ 10 2 (by norm_num) (by norm_num)
  calc l.length * (4 * SS I k + 3 * (2 * SS I k)) ≤ SS I k * (4 * SS I k + 3 * (2 * SS I k)) :=
        Nat.mul_le_mul_right _ (le_trans hl (N_le_SS I k))
    _ = 10 * SS I k ^ 2 := by ring

theorem c1_ok (l : List (Fin N)) : ∀ j ∈ l, 2 * (ratBits (I.size j) + natBits j.val) ≤ 4 * SS I k := by
  intro j _; have := size_le I j; have := jbits_le I j; have := L_le_SS I k; omega

theorem wait_bound :
    addrBits Addr.wait + entryBits (Entry.idleUntil (N := N) (DQ I k) (dpRoot I k)) ≤ Bnd I k := by
  apply le_Bnd I k _ 16 1 (by norm_num) (by norm_num)
  simp only [addrBits, entryBits, dpRoot, rel0, List.map_replicate, List.sum_replicate,
    ratBits_zero, smul_eq_mul]
  have h1 := natBits_map_sum_le (counts0 I k)
  have h2 := counts0_sum I k
  have h3 : (counts0 I k).length ≤ SS I k := by
    unfold counts0; rw [List.length_map]; exact classesL_length_le I k
  have h4 := mediumL_length_le I k
  have := rD I k; have := m_le_SS I k; have := N_le_SS I k
  rw [pow_one]
  have := two_le_SS I k
  omega

def T1 : Table N := (solveP I k (emptyTable N)).val.2

def T5 : Table N :=
  wTests I (afterLarge I k) 0 (largeL I k) (wRun I Addr.list (.list N) 0 (listL I k)
    (wRun I Addr.small .wait 0 (smallL I k)
      (Function.update (T1 I k) .wait (some (.idleUntil (DQ I k) (dpRoot I k))))))

theorem red_chain :
    PLe (reductionProgram I k) (emptyTable N) (rootR I k, DQ I k) (T5 I k)
      (23 * Bnd I k + (solveP I k (emptyTable N)).cost) := by
  have hc2 : ∀ i' : ℕ, i' ≤ N + 1 → natBits i' + 1 ≤ 2 * SS I k := by
    intro i' hi; have := natBits_le_self i'; have := N2_le_SS I k; have := two_le_SS I k; omega
  unfold reductionProgram
  apply PLe.mono
  · apply PLe.bind (PLe.run' (mean_CLe I k) _)
    apply PLe.bind (PLe.run' (tick1_CLe I k) _)
    apply PLe.bind (PLe.run' (NP_CLe I k) _)
    apply PLe.bind (PLe.run' (T_CLe I k) _)
    apply PLe.bind (PLe.run' (EP_CLe I k) _)
    apply PLe.bind (PLe.run' (NN_CLe I k) _)
    apply PLe.bind (PLe.run' (Sig_CLe I k) _)
    apply PLe.bind (PLe.run' (D_CLe I k) _)
    apply PLe.bind (PLe.run' (base_CLe I k) _)
    apply PLe.bind (PLe.run' (partLarge_CLe' I k) _)
    apply PLe.bind (PLe.run' (partSmall_CLe' I k) _)
    apply PLe.bind (PLe.run' (tickF_CLe I k) _)
    apply PLe.bind (PLe.run' (round_CLe I k) _)
    apply PLe.bind (buildDP_PLe I k _)
    apply PLe.bind (PLe.memWrite' _ _ _)
    apply PLe.bind (writeRun_PLe I Addr.small .wait (4 * SS I k) (2 * SS I k)
      (by simp [addrBits]; have := two_le_SS I k; omega) (smallL I k) 0 _ (c1_ok I k _)
      (fun i' _ hi' => by
        have := smallL_length_le I k; exact hc2 i' (by omega)))
    apply PLe.bind (writeRun_PLe I Addr.list (.list N) (4 * SS I k) (2 * SS I k)
      (hc2 N (by omega)) (listL I k) 0 _ (c1_ok I k _)
      (fun i' _ hi' => by
        have := listL_length I k; exact hc2 i' (by omega)))
    apply PLe.bind (writeTests_PLe I (afterLarge I k) (4 * SS I k) (2 * SS I k)
      (by unfold afterLarge; split <;> simp [addrBits] <;>
            (have := two_le_SS I k; have := hc2 0 (by omega); omega))
      (largeL I k) 0 _ (c1_ok I k _)
      (fun i' hi' => by have := largeL_length_le I k; exact hc2 i' (by omega)))
    exact PLe.pure' _ _
  · have w1 := write_bound I k (smallL I k) (smallL_length_le I k)
    have w2 := write_bound I k (listL I k) (le_of_eq (listL_length I k))
    have w3 := write_bound I k (largeL I k) (largeL_length_le I k)
    have w4 := wait_bound I k
    linarith only [w1, w2, w3, w4]

end Red4

section Red5
variable (I : Instance N m) (k : ℕ)

theorem solveP_spec (hN : 1 ≤ N) (hk : 1 ≤ k) :
    DPEntryOK I.probability (5 * k) (classesL I k) (T1 I k) ∧ DPClosed (T1 I k) ∧
    ((counts0 I k).all (· == 0) = true ∨ T1 I k (dpRoot I k) ≠ none) ∧
    (∀ a, (∀ rel' counts', a ≠ .dp rel' counts') → T1 I k a = none) := by
  have hs := solve_spec I (5 * k) (classesL I k) (sizedL I k).length (rel0 (m := m)) (counts0 I k)
    (emptyTable N) (sizedL_length I k).symm (by simp [counts0])
    (by intro rel counts e h; simp [emptyTable] at h)
    (by intro rel counts j p v z q h; simp [emptyTable] at h)
    (classes_ok I k hN hk).nonempty
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, fun a ha => hs.2.2.2.2 a ha⟩

theorem T5_eq_T1 (a : Addr) (h1 : ∀ n, a ≠ .test n) (h2 : ∀ n, a ≠ .list n)
    (h3 : ∀ n, a ≠ .small n) (h4 : a ≠ .wait) : T5 I k a = T1 I k a := by
  unfold T5
  rw [wTests_other _ _ _ _ _ a h1, wRun_other _ _ _ _ _ _ a (fun n _ => h2 _),
    wRun_other _ _ _ _ _ _ a (fun n _ => h3 _), Function.update_of_ne h4]

theorem T5_dp (r : List ℚ) (c : List ℕ) : T5 I k (.dp r c) = T1 I k (.dp r c) :=
  T5_eq_T1 I k _ (by simp) (by simp) (by simp) (by simp)

theorem T5_red (hN : 1 ≤ N) (hk : 1 ≤ k) : RedTable I k (T5 I k) := by
  obtain ⟨hok, hcl, hroot, hnone⟩ := solveP_spec I k hN hk
  have hlen := listL_length I k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    have := wTests_at I (afterLarge I k) (largeL I k) 0
      (wRun I Addr.list (.list N) 0 (listL I k) (wRun I Addr.small .wait 0 (smallL I k)
        (Function.update (T1 I k) .wait (some (.idleUntil (DQ I k) (dpRoot I k)))))) i h
    simp only [Nat.zero_add] at this
    exact this
  · intro i h
    have := wRun_at I Addr.list (.list N) (fun a b h => by injection h) (listL I k) 0
      (wRun I Addr.small .wait 0 (smallL I k)
        (Function.update (T1 I k) .wait (some (.idleUntil (DQ I k) (dpRoot I k))))) i h
    simp only [Nat.zero_add] at this
    have e : (if i + 1 = (listL I k).length then Addr.list N else Addr.list (i + 1)) =
        Addr.list (i + 1) := by
      split_ifs with h' <;> [rw [h', hlen]; rfl]
    rw [e] at this
    unfold T5
    rw [wTests_other _ _ _ _ _ _ (by simp)]
    exact this
  · unfold T5
    rw [wTests_other _ _ _ _ _ _ (by simp), wRun_other _ _ _ _ _ _ _ (fun n hn => by simp; omega),
      wRun_other _ _ _ _ _ _ _ (fun n _ => by simp), Function.update_of_ne (by simp)]
    exact hnone _ (by simp)
  · intro i h
    have := wRun_at I Addr.small .wait (fun a b h => by injection h) (smallL I k) 0
      (Function.update (T1 I k) .wait (some (.idleUntil (DQ I k) (dpRoot I k)))) i h
    simp only [Nat.zero_add] at this
    unfold T5
    rw [wTests_other _ _ _ _ _ _ (by simp), wRun_other _ _ _ _ _ _ _ (fun n _ => by simp)]
    exact this
  · unfold T5
    rw [wTests_other _ _ _ _ _ _ (by simp), wRun_other _ _ _ _ _ _ _ (fun n _ => by simp),
      wRun_other _ _ _ _ _ _ _ (fun n _ => by simp), Function.update_self]
  · intro rel counts e h
    rw [T5_dp] at h
    exact hok rel counts e h
  · intro rel counts j p v z q h
    rw [T5_dp] at h
    intro a ha
    obtain ⟨rel', counts', rfl, h'⟩ := hcl rel counts j p v z q h a ha
    exact ⟨rel', counts', rfl, by rw [T5_dp]; exact h'⟩
  · rcases hroot with h | h
    · exact Or.inl h
    · right; unfold dpRoot at h ⊢; rw [T5_dp]; exact h

end Red5

section Sept
variable (I : Instance N m)

def keyF (j : Fin N) : Charged (ℚ × ℚ × Fin N) :=
  readSize I j >>= fun p => readProbability I j >>= fun q => qMul q p >>= fun μ =>
    pure (μ, (0 : ℚ), j)

def keyL : List (ℚ × ℚ × Fin N) :=
  (List.finRange N).map fun j => (I.probability j * I.size j, (0 : ℚ), j)

theorem key_CLe : CLe ((List.finRange N).mapM (keyF I)) (keyL I) (Bnd I 0) := by
  have h := mapM_CLe (keyF I) (8 * SS I 0 ^ 2) (List.finRange N) (by
    intro j _
    show ratBits (I.size j) + natBits j.val + (ratBits (I.probability j) + natBits j.val +
      ((ratBits (I.probability j) + ratBits (I.size j) + ratBits (I.probability j * I.size j)) ^ 2
        + 0)) ≤ _
    have := sp_le I j; have := jbits_le I j; have := L_le_SS I 0
    have := ratBits_mul_le (I.probability j) (I.size j)
    have h1 : (ratBits (I.probability j) + ratBits (I.size j) +
        ratBits (I.probability j * I.size j)) ^ 2 ≤ (2 * SS I 0) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * SS I 0) ^ 2 = 4 * SS I 0 ^ 2 := by ring
    have h3 := SS_le_pow I 0 2 (by norm_num)
    omega)
  refine ⟨h.1, le_trans h.2 ?_⟩
  apply le_Bnd I 0 _ 8 3 (by norm_num) (by norm_num)
  rw [List.length_finRange]
  calc N * (8 * SS I 0 ^ 2) ≤ SS I 0 * (8 * SS I 0 ^ 2) := Nat.mul_le_mul_right _ (N_le_SS I 0)
    _ = 8 * SS I 0 ^ 3 := by ring

theorem key_mem (x : ℚ × ℚ × Fin N) (hx : x ∈ keyL I) :
    ratBits x.1 + ratBits x.2.1 + natBits x.2.2.val ≤ 3 * SS I 0 := by
  unfold keyL at hx
  simp only [List.mem_map] at hx
  obtain ⟨j, _, rfl⟩ := hx
  have := sp_le I j; have := jbits_le I j; have := L_le_SS I 0
  have := ratBits_mul_le (I.probability j) (I.size j)
  simp only; rw [ratBits_zero]; omega

theorem classLe_key (a : ℚ × ℚ × Fin N) (ha : a ∈ keyL I) (b : ℚ × ℚ × Fin N)
    (hb : b ∈ keyL I) : (classLe a b).cost ≤ (6 * SS I 0) ^ 2 := by
  show (ratBits a.1 + ratBits a.2.1 + natBits a.2.2.val +
    ratBits b.1 + ratBits b.2.1 + natBits b.2.2.val) ^ 2 ≤ _
  apply Nat.pow_le_pow_left
  have := key_mem I a ha; have := key_mem I b hb; omega

theorem sortK_CLe :
    CLe (sortBy classLe (keyL I)) (sortBy classLe (keyL I)).val (Bnd I 0) := by
  have h := sortBy_CLe classLe ((6 * SS I 0) ^ 2) (keyL I) (classLe_key I)
  refine ⟨rfl, le_trans h.2 ?_⟩
  apply le_Bnd I 0 _ 36 4 (by norm_num) (by norm_num)
  have hl : (keyL I).length ≤ SS I 0 := by
    unfold keyL; rw [List.length_map, List.length_finRange]; exact N_le_SS I 0
  calc (keyL I).length * (keyL I).length * (6 * SS I 0) ^ 2
      ≤ SS I 0 * SS I 0 * (6 * SS I 0) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)
    _ = 36 * SS I 0 ^ 4 := by ring

theorem septOrder_length : (septOrder I).length = N := by
  rw [(septOrder_perm I).length_eq, List.length_finRange]

def Tsept : Table N := wRun I Addr.list (.list N) 0 (septOrder I) (emptyTable N)

theorem sept_chain : PLe (septProgram I) (emptyTable N) (.list 0) (Tsept I) (3 * Bnd I 0) := by
  have hc2 : ∀ i' : ℕ, i' ≤ N + 1 → natBits i' + 1 ≤ 2 * SS I 0 := by
    intro i' hi; have := natBits_le_self i'; have := N2_le_SS I 0; have := two_le_SS I 0; omega
  have hlen := septOrder_length I
  unfold septProgram
  apply PLe.mono
  · apply PLe.bind (PLe.run' (key_CLe I) _)
    apply PLe.bind (PLe.run' (sortK_CLe I) _)
    apply PLe.bind (writeRun_PLe I Addr.list (.list N) (4 * SS I 0) (2 * SS I 0)
      (hc2 N (by omega)) (septOrder I) 0 _ (c1_ok I 0 _)
      (fun i' _ hi' => hc2 i' (by omega)))
    exact PLe.pure' _ _
  · have w := write_bound I 0 (septOrder I) (le_of_eq hlen)
    linarith only [w]

end Sept

end P

variable {N m : ℕ}

theorem reduction_val (I : Instance N m) (k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((reductionProgram I k).run (emptyTable N)).val.1 = (rootR I k, DQ I k) ∧
    RedTable I k ((reductionProgram I k).run (emptyTable N)).val.2 := by
  have h := (P.red_chain I k).1
  rw [h]
  exact ⟨rfl, P.T5_red I k hN hk⟩

theorem reduction_cost (I : Instance N m) (k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((reductionProgram I k).run (emptyTable N)).cost ≤
      2 ^ 64 * (N + m + k + inputLength I + 2) ^ 24 +
      ((solve I (5 * k) (classesL I k) (counts0 I k).sum (rel0 (m := m)) (counts0 I k)).run
        (emptyTable N)).cost := by
  have h := (P.red_chain I k).2
  have e : (P.solveP I k (emptyTable N)).cost = ((solve I (5 * k) (classesL I k) (counts0 I k).sum
      (rel0 (m := m)) (counts0 I k)).run (emptyTable N)).cost := by
    unfold P.solveP; rw [sizedL_length]
  rw [e] at h
  refine le_trans h (Nat.add_le_add_right ?_ _)
  unfold P.Bnd P.SS
  generalize (N + m + k + inputLength I + 2) ^ 24 = Y
  omega

theorem sept_val (I : Instance N m) :
    ((septProgram I).run (emptyTable N)).val.1 = .list 0 ∧
    (∀ i (h : i < (septOrder I).length), ((septProgram I).run (emptyTable N)).val.2 (.list i) =
      some (.actual (septOrder I)[i] (I.size (septOrder I)[i]) (.list (i + 1)) (.list (i + 1)))) ∧
    ((septProgram I).run (emptyTable N)).val.2 (.list (septOrder I).length) = none := by
  have h := (P.sept_chain I).1
  have hlen := P.septOrder_length I
  rw [h]
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    have := P.wRun_at I Addr.list (.list N) (fun a b h => by injection h) (septOrder I) 0
      (emptyTable N) i hi
    simp only [Nat.zero_add] at this
    have e : (if i + 1 = (septOrder I).length then Addr.list N else Addr.list (i + 1)) =
        Addr.list (i + 1) := by
      split_ifs with h' <;> [rw [h', hlen]; rfl]
    rw [e] at this
    exact this
  · show P.wRun I Addr.list (.list N) 0 (septOrder I) (emptyTable N) _ = none
    rw [P.wRun_other _ _ _ _ _ _ _ (fun n hn => by simp; omega)]
    rfl

theorem sept_cost (I : Instance N m) :
    ((septProgram I).run (emptyTable N)).cost ≤ 2 ^ 64 * (N + m + inputLength I + 2) ^ 24 := by
  have h := (P.sept_chain I).2
  refine le_trans h ?_
  unfold P.Bnd P.SS
  rw [Nat.add_zero]
  generalize (N + m + inputLength I + 2) ^ 24 = Y
  omega

end QP
end BernoulliQPTAS.Scheduling

end



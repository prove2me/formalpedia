-- Prove2me | Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
-- name    : MSTCuts2027_Parallel_ProgramLogic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:37:43.565398+00:00
-- url     : https://prove2.me/theorems/0cabe2c9-a720-4581-aa15-1d35501924fe
-- title:
--   A program logic for the fork-join CREW machine: Spec rules, frame, word bounds, parFor stores
-- statement:
--   Reasoning principles for the operational semantics `run` of the fork-join CREW machine of Baswana–Roy (Appendix E), on which the analysis of Algorithm 4 rests.
--
--   1. **Fuel.** A run that succeeds with some fuel succeeds with the same outcome with more fuel; hence the outcome of a terminating run is unique (`Runs.det`, `Halts.det`).
--   2. **Weakest preconditions.** `Spec M P s σ vars Q` says that statement $s$, started in memory $\sigma$ with registers `vars`, terminates with an outcome satisfying $Q$. There is one rule per statement: `skip`, register assignment, word write, real copy, sequencing, conditional, procedure call, `parFor` and the external single-pair query.
--   3. **Expressions.** `EvalTo M σ vars e z S` says that $e$ evaluates to the word $z$ reading only locations in $S$, with rules for every expression former.
--   4. **Frame.** A run changes only the memory locations it writes.
--   5. **Word bounds.** If every word cell fits in a machine word before a run, it does afterwards.
--   6. **Concurrent loops.** The memory after a `parFor` agrees with a thread's final memory on that thread's writes when writes are pairwise disjoint, and with the initial memory elsewhere.
--
--   These lemmas are independent of the particular programs and can be reused for any program of this machine.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Appendix E (printed pp. 24–25); machine model of the definition MSTCuts2027_Parallel_Machine

import Mathlib
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine

/-!
# A program logic for the fork-join CREW machine

Reusable reasoning principles for the semantics `run` of the machine of Baswana–Roy (STOC 2027
submission #21, Appendix E): fuel monotonicity and determinism, a weakest-precondition predicate
`Spec` with one rule per statement (sequencing, conditionals, calls, `parFor`, the external query),
expression evaluation with bounded read sets, the frame property (a run changes only the locations
it writes), the preservation of word bounds, and the memory produced by a `parFor` from its threads.
-/

namespace MSTCuts2027.Parallel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {R : Type} [LinearOrder R] {n : ℕ}

/-! ## Fuel -/

theorem mapM_some_mono {α β : Type} (f g : α → Option β) (h : ∀ a b, f a = some b → g a = some b) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → l.mapM g = some r := by
  intro l
  induction l with
  | nil => intro r hr; simpa using hr
  | cons a l ih =>
    intro r hr
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨b, hb, r', hr', he⟩ := hr
    exact ⟨b, h _ _ hb, r', ih _ hr', he⟩

theorem run_succ (M : Machine R n) (P : Program) :
    ∀ fuel s σ vars o, run M P fuel s σ vars = some o → run M P (fuel+1) s σ vars = some o := by
  intro fuel
  induction fuel with
  | zero => intro s σ vars o h; simp [run] at h
  | succ f ih =>
    intro s σ vars o h
    cases s with
    | seq s t =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨o1, h1, o2, h2, he⟩ := h
      exact ⟨o1, ih _ _ _ _ h1, o2, ih _ _ _ _ h2, he⟩
    | ite c s t =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, hx, o1, h1, he⟩ := h
      exact ⟨x, hx, o1, ih _ _ _ _ h1, he⟩
    | call g args =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, hx, b, hb, o1, h1, he⟩ := h
      exact ⟨x, hx, b, hb, o1, ih _ _ _ _ h1, he⟩
    | parFor i lo hi body =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, hx, y, hy, outs, houts, he⟩ := h
      exact ⟨x, hx, y, hy, outs, mapM_some_mono _ _ (fun a b hab => ih _ _ _ _ hab) _ _ houts, he⟩
    | _ => simpa [run] using h

theorem run_mono (M : Machine R n) (P : Program) {fuel fuel' : ℕ} (hf : fuel ≤ fuel') {s σ vars o}
    (h : run M P fuel s σ vars = some o) : run M P fuel' s σ vars = some o := by
  induction hf with
  | refl => exact h
  | step _ ih => exact run_succ M P _ _ _ _ _ ih

/-! ## Runs and Spec -/

/-- The statement `s` run from memory `σ` and registers `vars` terminates with outcome `o`. -/
def Runs (M : Machine R n) (P : Program) (s : Stmt) (σ : Store R) (vars : ℕ → ℤ)
    (o : Outcome R) : Prop :=
  ∃ fuel, run M P fuel s σ vars = some o

/-- Weakest-precondition form: `s` terminates with an outcome satisfying `Q`. -/
def Spec (M : Machine R n) (P : Program) (s : Stmt) (σ : Store R) (vars : ℕ → ℤ)
    (Q : Outcome R → Prop) : Prop :=
  ∃ o, Runs M P s σ vars o ∧ Q o

theorem Runs.det {M : Machine R n} {P : Program} {s σ vars o o'}
    (h : Runs M P s σ vars o) (h' : Runs M P s σ vars o') : o = o' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have h1 := run_mono M P (le_max_left f f') hf
  have h2 := run_mono M P (le_max_right f f') hf'
  rw [h1] at h2
  exact Option.some.inj h2

theorem Spec.mono {M : Machine R n} {P : Program} {s σ vars} {Q Q' : Outcome R → Prop}
    (h : Spec M P s σ vars Q) (hQ : ∀ o, Q o → Q' o) : Spec M P s σ vars Q' := by
  obtain ⟨o, ho, hq⟩ := h
  exact ⟨o, ho, hQ o hq⟩

theorem halts_iff_runs {M : Machine R n} {P : Program} {f : ℕ} {args : List ℤ} {σ : Store R}
    {o : Outcome R} {body : Stmt} (hb : P[f]? = some body) :
    Halts M P f args σ o ↔ Runs M P body σ (frame args) o := by
  constructor
  · rintro ⟨fuel, b, hb', h⟩
    rw [hb] at hb'
    cases hb'
    exact ⟨fuel, h⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, body, hb, h⟩

theorem spec_of_halts {M : Machine R n} {P : Program} {f : ℕ} {args : List ℤ} {σ : Store R}
    {body : Stmt} {Q : Outcome R → Prop} (hb : P[f]? = some body)
    (h : Spec M P body σ (frame args) Q) : ∃ o, Halts M P f args σ o ∧ Q o := by
  obtain ⟨o, ho, hq⟩ := h
  exact ⟨o, (halts_iff_runs hb).2 ho, hq⟩

theorem Halts.det {M : Machine R n} {P : Program} {f : ℕ} {args : List ℤ} {σ : Store R}
    {o o' : Outcome R} (h : Halts M P f args σ o) (h' : Halts M P f args σ o') : o = o' := by
  obtain ⟨fuel, b, hb, hr⟩ := h
  exact ((halts_iff_runs hb).1 h').det ⟨fuel, hr⟩ |>.symm

/-! ## Expressions -/

/-- `e` evaluates to `z`, reading only locations in `S`. -/
def EvalTo (M : Machine R n) (σ : Store R) (vars : ℕ → ℤ) (e : Expr) (z : ℤ) (S : Finset Loc) :
    Prop :=
  ∃ r, eval M σ vars e = some (z, r) ∧ r ⊆ S

def EvalListTo (M : Machine R n) (σ : Store R) (vars : ℕ → ℤ) (es : List Expr) (zs : List ℤ)
    (S : Finset Loc) : Prop :=
  ∃ r, evalList M σ vars es = some (zs, r) ∧ r ⊆ S

variable {M : Machine R n} {σ : Store R} {vars : ℕ → ℤ} {S : Finset Loc}

theorem EvalTo.mono {e z} {S S' : Finset Loc} (h : EvalTo M σ vars e z S) (hS : S ⊆ S') :
    EvalTo M σ vars e z S' := by
  obtain ⟨r, h, hr⟩ := h; exact ⟨r, h, hr.trans hS⟩

theorem evalTo_const (c : ℤ) (h : c.natAbs ≤ M.wordMax) : EvalTo M σ vars (.const c) c S :=
  ⟨∅, by simp [eval, Machine.word, h], by simp⟩

theorem evalTo_var (i : ℕ) (h : (vars i).natAbs ≤ M.wordMax) :
    EvalTo M σ vars (.var i) (vars i) S :=
  ⟨∅, by simp [eval, Machine.word, h], by simp⟩

theorem evalTo_read {a : Expr} {k : ℕ} (ha : EvalTo M σ vars a (k : ℤ) S) (hk : k ≤ M.wordMax)
    (hS : Loc.word k ∈ S) (hm : (σ.mem k).natAbs ≤ M.wordMax) :
    EvalTo M σ vars (.read a) (σ.mem k) S := by
  obtain ⟨r, h, hr⟩ := ha
  refine ⟨insert (Loc.word k) r, ?_, Finset.insert_subset hS hr⟩
  simp [eval, h, Machine.addr, Machine.word, hk, hm]

theorem evalTo_add {a b : Expr} {x y : ℤ} (ha : EvalTo M σ vars a x S) (hb : EvalTo M σ vars b y S)
    (h : (x + y).natAbs ≤ M.wordMax) : EvalTo M σ vars (.add a b) (x + y) S := by
  obtain ⟨r, h1, hr⟩ := ha; obtain ⟨r', h2, hr'⟩ := hb
  exact ⟨r ∪ r', by simp [eval, h1, h2, Machine.word, h], Finset.union_subset hr hr'⟩

theorem evalTo_sub {a b : Expr} {x y : ℤ} (ha : EvalTo M σ vars a x S) (hb : EvalTo M σ vars b y S)
    (h : (x - y).natAbs ≤ M.wordMax) : EvalTo M σ vars (.sub a b) (x - y) S := by
  obtain ⟨r, h1, hr⟩ := ha; obtain ⟨r', h2, hr'⟩ := hb
  exact ⟨r ∪ r', by simp [eval, h1, h2, Machine.word, h], Finset.union_subset hr hr'⟩

theorem evalTo_mul {a b : Expr} {x y : ℤ} (ha : EvalTo M σ vars a x S) (hb : EvalTo M σ vars b y S)
    (h : (x * y).natAbs ≤ M.wordMax) : EvalTo M σ vars (.mul a b) (x * y) S := by
  obtain ⟨r, h1, hr⟩ := ha; obtain ⟨r', h2, hr'⟩ := hb
  exact ⟨r ∪ r', by simp [eval, h1, h2, Machine.word, h], Finset.union_subset hr hr'⟩

theorem evalTo_div {a b : Expr} {x y : ℤ} (ha : EvalTo M σ vars a x S) (hb : EvalTo M σ vars b y S)
    (h : (x / y).natAbs ≤ M.wordMax) : EvalTo M σ vars (.div a b) (x / y) S := by
  obtain ⟨r, h1, hr⟩ := ha; obtain ⟨r', h2, hr'⟩ := hb
  exact ⟨r ∪ r', by simp [eval, h1, h2, Machine.word, h], Finset.union_subset hr hr'⟩

theorem evalTo_lt {a b : Expr} {x y : ℤ} (ha : EvalTo M σ vars a x S) (hb : EvalTo M σ vars b y S) :
    EvalTo M σ vars (.lt a b) (if x < y then 1 else 0) S := by
  obtain ⟨r, h1, hr⟩ := ha; obtain ⟨r', h2, hr'⟩ := hb
  exact ⟨r ∪ r', by simp [eval, h1, h2], Finset.union_subset hr hr'⟩

theorem evalTo_le {a b : Expr} {x y : ℤ} (ha : EvalTo M σ vars a x S) (hb : EvalTo M σ vars b y S) :
    EvalTo M σ vars (.le a b) (if x ≤ y then 1 else 0) S := by
  obtain ⟨r, h1, hr⟩ := ha; obtain ⟨r', h2, hr'⟩ := hb
  exact ⟨r ∪ r', by simp [eval, h1, h2], Finset.union_subset hr hr'⟩

theorem evalTo_eq {a b : Expr} {x y : ℤ} (ha : EvalTo M σ vars a x S) (hb : EvalTo M σ vars b y S) :
    EvalTo M σ vars (.eq a b) (if x = y then 1 else 0) S := by
  obtain ⟨r, h1, hr⟩ := ha; obtain ⟨r', h2, hr'⟩ := hb
  exact ⟨r ∪ r', by simp [eval, h1, h2], Finset.union_subset hr hr'⟩

theorem evalTo_rle {a b : Expr} {ka kb : ℕ} (ha : EvalTo M σ vars a (ka : ℤ) S)
    (hb : EvalTo M σ vars b (kb : ℤ) S) (hka : ka ≤ M.wordMax) (hkb : kb ≤ M.wordMax)
    (hSa : Loc.real ka ∈ S) (hSb : Loc.real kb ∈ S) :
    EvalTo M σ vars (.rle a b) (if σ.rmem ka ≤ σ.rmem kb then 1 else 0) S := by
  obtain ⟨r, h1, hr⟩ := ha; obtain ⟨r', h2, hr'⟩ := hb
  refine ⟨insert (Loc.real ka) (insert (Loc.real kb) (r ∪ r')), ?_, ?_⟩
  · simp [eval, h1, h2, Machine.addr, hka, hkb]
  · exact Finset.insert_subset hSa (Finset.insert_subset hSb (Finset.union_subset hr hr'))

theorem evalListTo_nil : EvalListTo M σ vars [] [] S := ⟨∅, by simp [evalList], by simp⟩

theorem evalListTo_cons {e : Expr} {es : List Expr} {z : ℤ} {zs : List ℤ}
    (h : EvalTo M σ vars e z S) (hs : EvalListTo M σ vars es zs S) :
    EvalListTo M σ vars (e :: es) (z :: zs) S := by
  obtain ⟨r, h1, hr⟩ := h; obtain ⟨r', h2, hr'⟩ := hs
  exact ⟨r ∪ r', by simp [evalList, h1, h2], Finset.union_subset hr hr'⟩


/-! ## Folds of `parFor` -/

theorem mem_foldl_union {α : Type} (f : α → Finset Loc) (l : Loc) :
    ∀ (outs : List α) (w0 : Finset Loc),
      l ∈ outs.foldl (fun w o => w ∪ f o) w0 ↔ l ∈ w0 ∨ ∃ o ∈ outs, l ∈ f o := by
  intro outs
  induction outs with
  | nil => intro w0; simp
  | cons o rest ih =>
    intro w0
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨o', ho', h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨o, Or.inl rfl, h⟩
      · exact Or.inr ⟨o', Or.inr ho', h⟩
    · rintro (h | ⟨o', (rfl | ho'), h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨o', ho', h⟩

/-- The memory produced by a `parFor` from the threads' outcomes. -/
def parStore (σ : Store R) (outs : List (Outcome R)) : Store R :=
  outs.foldl (fun τ o => τ.overlay o.store o.writes) σ

theorem parStore_mem_not (a : ℕ) : ∀ (outs : List (Outcome R)) (σ : Store R),
    (∀ o ∈ outs, Loc.word a ∉ o.writes) → (parStore σ outs).mem a = σ.mem a := by
  intro outs
  induction outs with
  | nil => intro σ _; rfl
  | cons o rest ih =>
    intro σ h
    simp only [parStore, List.foldl_cons] at ih ⊢
    rw [ih _ (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    simp [Store.overlay, h o (List.mem_cons_self)]

theorem parStore_rmem_not (a : ℕ) : ∀ (outs : List (Outcome R)) (σ : Store R),
    (∀ o ∈ outs, Loc.real a ∉ o.writes) → (parStore σ outs).rmem a = σ.rmem a := by
  intro outs
  induction outs with
  | nil => intro σ _; rfl
  | cons o rest ih =>
    intro σ h
    simp only [parStore, List.foldl_cons] at ih ⊢
    rw [ih _ (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    simp [Store.overlay, h o (List.mem_cons_self)]

theorem parStore_mem_of (a : ℕ) : ∀ (outs : List (Outcome R)) (σ : Store R),
    outs.Pairwise (fun o o' => Disjoint o.writes o'.writes) →
    ∀ o ∈ outs, Loc.word a ∈ o.writes → (parStore σ outs).mem a = o.store.mem a := by
  intro outs
  induction outs with
  | nil => intro σ _ o ho; simp at ho
  | cons o1 rest ih =>
    intro σ hp o ho ha
    rw [List.pairwise_cons] at hp
    simp only [parStore, List.foldl_cons] at ih ⊢
    rcases List.mem_cons.1 ho with rfl | ho'
    · rw [show (List.foldl (fun τ o => τ.overlay o.store o.writes) (σ.overlay o.store o.writes)
          rest).mem a = (σ.overlay o.store o.writes).mem a from
        parStore_mem_not a rest _ (fun o' ho' h' =>
          Finset.disjoint_left.1 (hp.1 o' ho') ha h')]
      simp [Store.overlay, ha]
    · exact ih _ hp.2 o ho' ha

theorem parStore_rmem_of (a : ℕ) : ∀ (outs : List (Outcome R)) (σ : Store R),
    outs.Pairwise (fun o o' => Disjoint o.writes o'.writes) →
    ∀ o ∈ outs, Loc.real a ∈ o.writes → (parStore σ outs).rmem a = o.store.rmem a := by
  intro outs
  induction outs with
  | nil => intro σ _ o ho; simp at ho
  | cons o1 rest ih =>
    intro σ hp o ho ha
    rw [List.pairwise_cons] at hp
    simp only [parStore, List.foldl_cons] at ih ⊢
    rcases List.mem_cons.1 ho with rfl | ho'
    · rw [show (List.foldl (fun τ o => τ.overlay o.store o.writes) (σ.overlay o.store o.writes)
          rest).rmem a = (σ.overlay o.store o.writes).rmem a from
        parStore_rmem_not a rest _ (fun o' ho' h' =>
          Finset.disjoint_left.1 (hp.1 o' ho') ha h')]
      simp [Store.overlay, ha]
    · exact ih _ hp.2 o ho' ha

theorem parStore_mem_cases (a : ℕ) : ∀ (outs : List (Outcome R)) (σ : Store R),
    (parStore σ outs).mem a = σ.mem a ∨ ∃ o ∈ outs, (parStore σ outs).mem a = o.store.mem a := by
  intro outs
  induction outs with
  | nil => intro σ; exact Or.inl rfl
  | cons o1 rest ih =>
    intro σ
    simp only [parStore, List.foldl_cons] at ih ⊢
    rcases ih (σ.overlay o1.store o1.writes) with h | ⟨o, ho, h⟩
    · rw [h]
      by_cases ha : Loc.word a ∈ o1.writes
      · exact Or.inr ⟨o1, List.mem_cons_self, by simp [Store.overlay, ha]⟩
      · exact Or.inl (by simp [Store.overlay, ha])
    · exact Or.inr ⟨o, List.mem_cons_of_mem _ ho, h⟩

theorem compatible_pairwise_disjoint {outs : List (Outcome R)} (h : outs.Pairwise Compatible) :
    outs.Pairwise (fun o o' => Disjoint o.writes o'.writes) :=
  h.imp fun h => h.1

/-- The outcome of a `parFor` with initial reads `r0` and thread outcomes `outs`. -/
def parOutcome (σ : Store R) (vars : ℕ → ℤ) (r0 : Finset Loc) (outs : List (Outcome R)) :
    Outcome R :=
  ⟨parStore σ outs, vars, outs.foldl (fun w o => w ∪ o.reads) r0,
    outs.foldl (fun w o => w ∪ o.writes) ∅, (outs.map Outcome.work).sum + 1,
    (outs.map Outcome.depth).foldr max 0 + 1⟩

theorem foldr_max_le {l : List ℕ} {D : ℕ} (h : ∀ x ∈ l, x ≤ D) : l.foldr max 0 ≤ D := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-! ## Statement rules -/

section rules
variable {M : Machine R n} {P : Program} {σ : Store R} {vars : ℕ → ℤ} {S : Finset Loc}
  {Q : Outcome R → Prop}

theorem spec_skip (h : Q ⟨σ, vars, ∅, ∅, 1, 1⟩) : Spec M P .skip σ vars Q :=
  ⟨_, ⟨1, by simp [run]⟩, h⟩

theorem spec_setVar {i : ℕ} {e : Expr} {x : ℤ} (he : EvalTo M σ vars e x S)
    (h : ∀ r ⊆ S, Q ⟨σ, Function.update vars i x, r, ∅, 1, 1⟩) :
    Spec M P (.setVar i e) σ vars Q := by
  obtain ⟨r, hr, hrS⟩ := he
  exact ⟨_, ⟨1, by simp [run, hr]⟩, h r hrS⟩

theorem spec_write {a e : Expr} {k : ℕ} {y : ℤ} (ha : EvalTo M σ vars a (k : ℤ) S)
    (hk : k ≤ M.wordMax) (he : EvalTo M σ vars e y S)
    (h : ∀ r ⊆ S, Q ⟨{ σ with mem := Function.update σ.mem k y }, vars, r, {Loc.word k}, 1, 1⟩) :
    Spec M P (.write a e) σ vars Q := by
  obtain ⟨r, hr, hrS⟩ := ha
  obtain ⟨r', hr', hrS'⟩ := he
  exact ⟨_, ⟨1, by simp [run, hr, hr', Machine.addr, hk]⟩, h _ (Finset.union_subset hrS hrS')⟩

theorem spec_rcopy {a b : Expr} {kd ks : ℕ} (ha : EvalTo M σ vars a (kd : ℤ) S)
    (hb : EvalTo M σ vars b (ks : ℤ) S) (hkd : kd ≤ M.wordMax) (hks : ks ≤ M.wordMax)
    (hS : Loc.real ks ∈ S)
    (h : ∀ r ⊆ S, Q ⟨{ σ with rmem := Function.update σ.rmem kd (σ.rmem ks) }, vars, r,
      {Loc.real kd}, 1, 1⟩) :
    Spec M P (.rcopy a b) σ vars Q := by
  obtain ⟨r, hr, hrS⟩ := ha
  obtain ⟨r', hr', hrS'⟩ := hb
  exact ⟨_, ⟨1, by simp [run, hr, hr', Machine.addr, hkd, hks]⟩,
    h _ (Finset.insert_subset hS (Finset.union_subset hrS hrS'))⟩

theorem spec_seq {s t : Stmt}
    (h : Spec M P s σ vars (fun o => Spec M P t o.store o.vars (fun o' =>
      Q ⟨o'.store, o'.vars, o.reads ∪ o'.reads, o.writes ∪ o'.writes, o.work + o'.work,
        o.depth + o'.depth⟩))) :
    Spec M P (.seq s t) σ vars Q := by
  obtain ⟨o, ⟨f1, h1⟩, o', ⟨f2, h2⟩, hq⟩ := h
  refine ⟨_, ⟨max f1 f2 + 1, ?_⟩, hq⟩
  simp [run, run_mono M P (le_max_left f1 f2) h1, run_mono M P (le_max_right f1 f2) h2]

theorem spec_ite {c : Expr} {x : ℤ} {s t : Stmt} (hc : EvalTo M σ vars c x S)
    (h : Spec M P (if x ≠ 0 then s else t) σ vars (fun o => ∀ r ⊆ S,
      Q ⟨o.store, o.vars, r ∪ o.reads, o.writes, o.work + 1, o.depth + 1⟩)) :
    Spec M P (.ite c s t) σ vars Q := by
  obtain ⟨r, hr, hrS⟩ := hc
  obtain ⟨o, ⟨f, hf⟩, hq⟩ := h
  refine ⟨_, ⟨f + 1, ?_⟩, hq r hrS⟩
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, if_false] at hf; simp [run, hr, hx, hf]
  · simp only [hx, ne_eq, not_false_eq_true, if_true] at hf; simp [run, hr, hx, hf]

theorem spec_call {f : ℕ} {args : List Expr} {xs : List ℤ} {body : Stmt}
    (ha : EvalListTo M σ vars args xs S) (hb : P[f]? = some body)
    (h : Spec M P body σ (frame xs) (fun o => ∀ r ⊆ S,
      Q ⟨o.store, vars, r ∪ o.reads, o.writes, o.work + 1, o.depth + 1⟩)) :
    Spec M P (.call f args) σ vars Q := by
  obtain ⟨r, hr, hrS⟩ := ha
  obtain ⟨o, ⟨fu, hf⟩, hq⟩ := h
  exact ⟨_, ⟨fu + 1, by simp [run, hr, hb, hf]⟩, hq r hrS⟩

/-- The call rule in terms of `Halts`. -/
theorem spec_call_halts {f : ℕ} {args : List Expr} {xs : List ℤ} {Q' : Outcome R → Prop}
    (ha : EvalListTo M σ vars args xs S) (h : ∃ o, Halts M P f xs σ o ∧ Q' o)
    (hQ : ∀ o, Q' o → ∀ r ⊆ S,
      Q ⟨o.store, vars, r ∪ o.reads, o.writes, o.work + 1, o.depth + 1⟩) :
    Spec M P (.call f args) σ vars Q := by
  obtain ⟨o, ⟨fu, body, hb, hf⟩, hq⟩ := h
  exact spec_call ha hb ⟨o, ⟨fu, hf⟩, hQ o hq⟩

theorem mapM_eq_some_map {α β : Type} (F : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, F x = some (g x)) → l.mapM F = some (l.map g) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp [List.mapM_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem spec_parFor {i : ℕ} {lo hi : Expr} {body : Stmt} {a b : ℤ}
    (hlo : EvalTo M σ vars lo a S) (hhi : EvalTo M σ vars hi b S) (g : ℕ → Outcome R)
    (hg : ∀ k < (b - a).toNat, Runs M P body σ (Function.update vars i (a + k)) (g k))
    (hc : ((List.range (b - a).toNat).map g).Pairwise Compatible)
    (h : ∀ r ⊆ S, Q (parOutcome σ vars r ((List.range (b - a).toNat).map g))) :
    Spec M P (.parFor i lo hi body) σ vars Q := by
  obtain ⟨r, hr, hrS⟩ := hlo
  obtain ⟨r', hr', hrS'⟩ := hhi
  classical
  have hg' : ∀ k, ∃ fu, k < (b - a).toNat →
      run M P fu body σ (Function.update vars i (a + k)) = some (g k) := by
    intro k
    by_cases hk : k < (b - a).toNat
    · obtain ⟨fu, hfu⟩ := hg k hk; exact ⟨fu, fun _ => hfu⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose fu hfu using hg'
  obtain ⟨m, hm⟩ : ∃ m, m = (b - a).toNat := ⟨_, rfl⟩
  rw [← hm] at hfu h hc
  set F := (Finset.range m).sup fu
  have hall : ∀ k < m, run M P F body σ (Function.update vars i (a + k)) = some (g k) := by
    intro k hk
    exact run_mono M P (Finset.le_sup (Finset.mem_range.2 hk)) (hfu k hk)
  refine ⟨_, ⟨F + 1, ?_⟩, h _ (Finset.union_subset hrS hrS')⟩
  have hmap : List.mapM (fun k : ℕ => run M P F body σ (Function.update vars i (a + k)))
      (List.range m) = some ((List.range m).map g) := by
    exact mapM_eq_some_map _ _ _ fun k hk => hall k (List.mem_range.1 hk)
  have hfl : ∀ l : List ℕ, List.flatMap (fun a : ℕ => ([(a : ℤ)] : List ℤ)) l =
      List.map (fun k : ℕ => (k : ℤ)) l := by
    intro l; induction l <;> simp_all
  subst hm
  simp only [run, Option.bind_eq_bind]
  simp [hr, hr', hfl, hmap, hc, parOutcome, parStore, Function.comp_def]

theorem spec_oracle {u v d e : Expr} {a b : Fin n} {kd ke : ℕ}
    (hu : EvalTo M σ vars u ((a : ℕ) : ℤ) S) (hv : EvalTo M σ vars v ((b : ℕ) : ℤ) S)
    (hd : EvalTo M σ vars d (kd : ℤ) S) (he : EvalTo M σ vars e (ke : ℤ) S)
    (hab : a ≠ b) (hkd : kd + n ≤ M.wordMax) (hke : ke ≤ M.wordMax)
    (h : ∀ r ⊆ S, Q ⟨storeAnswer σ (M.oracle a b) kd ke, vars, r, answerWrites n kd ke,
      (M.oracle a b).work + 1, (M.oracle a b).depth + 1⟩) :
    Spec M P (.oracle u v d e) σ vars Q := by
  obtain ⟨r1, h1, hS1⟩ := hu
  obtain ⟨r2, h2, hS2⟩ := hv
  obtain ⟨r3, h3, hS3⟩ := hd
  obtain ⟨r4, h4, hS4⟩ := he
  refine ⟨_, ⟨1, ?_⟩, h (r1 ∪ r2 ∪ r3 ∪ r4) (by
    simp only [Finset.union_subset_iff]; exact ⟨⟨⟨hS1, hS2⟩, hS3⟩, hS4⟩)⟩
  have hva : vertexOf n ((a : ℕ) : ℤ) = some a := by
    simp [vertexOf]
  have hvb : vertexOf n ((b : ℕ) : ℤ) = some b := by
    simp [vertexOf]
  have hkd' : kd ≤ M.wordMax := by omega
  simp [run, h1, h2, h3, h4, hva, hvb, Machine.addr, hkd', hke, hab, hkd]

end rules


/-! ## Frame and word bounds -/

section frame
variable {M : Machine R n} {P : Program}

theorem storeAnswer_mem_not {σ : Store R} {ans : OracleAnswer R n} {kd ke a : ℕ}
    (h : Loc.word a ∉ answerWrites n kd ke) : (storeAnswer σ ans kd ke).mem a = σ.mem a := by
  simp only [answerWrites, Finset.mem_insert, Finset.mem_image, Finset.mem_range, reduceCtorEq,
    false_or, not_exists, not_and, Loc.word.injEq] at h
  simp only [storeAnswer]
  rw [dif_neg]
  rintro ⟨h1, h2⟩
  exact h (a - kd) (by omega) (by omega)

theorem storeAnswer_rmem_not {σ : Store R} {ans : OracleAnswer R n} {kd ke a : ℕ}
    (h : Loc.real a ∉ answerWrites n kd ke) : (storeAnswer σ ans kd ke).rmem a = σ.rmem a := by
  simp only [answerWrites, Finset.mem_insert, Loc.real.injEq, Finset.mem_image, Finset.mem_range,
    reduceCtorEq, and_false, exists_false, or_false] at h
  simp [storeAnswer, h]

/-- Frame: a run changes only the locations it writes. -/
theorem run_frame : ∀ fuel s σ vars o, run M P fuel s σ vars = some o →
    (∀ a, Loc.word a ∉ o.writes → o.store.mem a = σ.mem a) ∧
    (∀ a, Loc.real a ∉ o.writes → o.store.rmem a = σ.rmem a) := by
  intro fuel
  induction fuel with
  | zero => intro s σ vars o h; simp [run] at h
  | succ f ih =>
    intro s σ vars o h
    cases s with
    | skip => simp [run] at h; subst h; simp
    | setVar i e =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, he⟩ := h; cases he; simp
    | write a e =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, y, _, k, _, he⟩ := h; cases he
      refine ⟨fun c hc => ?_, fun c _ => rfl⟩
      simp only [Finset.mem_singleton, Loc.word.injEq] at hc
      simp [Function.update, hc]
    | rcopy d s =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, y, _, k, _, k', _, he⟩ := h; cases he
      refine ⟨fun c _ => rfl, fun c hc => ?_⟩
      simp only [Finset.mem_singleton, Loc.real.injEq] at hc
      simp [Function.update, hc]
    | seq s t =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨o1, h1, o2, h2, he⟩ := h; cases he
      obtain ⟨a1, b1⟩ := ih _ _ _ _ h1
      obtain ⟨a2, b2⟩ := ih _ _ _ _ h2
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp only [Finset.mem_union, not_or] at hc
        rw [a2 c hc.2, a1 c hc.1]
      · simp only [Finset.mem_union, not_or] at hc
        rw [b2 c hc.2, b1 c hc.1]
    | ite c s t =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, o1, h1, he⟩ := h; cases he
      have h' := ih _ _ _ _ h1; exact h'
    | call g args =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, b, _, o1, h1, he⟩ := h; cases he
      have h' := ih _ _ _ _ h1; exact h'
    | parFor i lo hi body =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, y, _, outs, _, he⟩ := h
      split_ifs at he with hc
      cases he
      refine ⟨fun c hc' => ?_, fun c hc' => ?_⟩
      · rw [mem_foldl_union] at hc'
        exact parStore_mem_not c outs σ fun o ho h' => hc' (Or.inr ⟨o, ho, h'⟩)
      · rw [mem_foldl_union] at hc'
        exact parStore_rmem_not c outs σ fun o ho h' => hc' (Or.inr ⟨o, ho, h'⟩)
    | oracle u v d e =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, y, _, z, _, w, _, a, _, b, _, kd, _, ke, _, he⟩ := h
      split_ifs at he with hc
      cases he
      exact ⟨fun c hc => storeAnswer_mem_not hc, fun c hc => storeAnswer_rmem_not hc⟩

theorem Runs.frame_mem {s σ vars o} (h : Runs M P s σ vars o) {a : ℕ} (ha : Loc.word a ∉ o.writes) :
    o.store.mem a = σ.mem a := by
  obtain ⟨f, hf⟩ := h; exact (run_frame f s σ vars o hf).1 a ha

theorem Runs.frame_rmem {s σ vars o} (h : Runs M P s σ vars o) {a : ℕ}
    (ha : Loc.real a ∉ o.writes) : o.store.rmem a = σ.rmem a := by
  obtain ⟨f, hf⟩ := h; exact (run_frame f s σ vars o hf).2 a ha

theorem Halts.frame_mem {g : ℕ} {args : List ℤ} {σ o} (h : Halts M P g args σ o) {a : ℕ}
    (ha : Loc.word a ∉ o.writes) : o.store.mem a = σ.mem a := by
  obtain ⟨f, b, _, hf⟩ := h; exact (run_frame f _ σ _ o hf).1 a ha

theorem Halts.frame_rmem {g : ℕ} {args : List ℤ} {σ o} (h : Halts M P g args σ o) {a : ℕ}
    (ha : Loc.real a ∉ o.writes) : o.store.rmem a = σ.rmem a := by
  obtain ⟨f, b, _, hf⟩ := h; exact (run_frame f _ σ _ o hf).2 a ha

/-- Every word cell fits in a machine word. -/
def WordsOK (M : Machine R n) (σ : Store R) : Prop := ∀ a, (σ.mem a).natAbs ≤ M.wordMax

theorem eval_bound (hW : 1 ≤ M.wordMax) {σ : Store R} {vars : ℕ → ℤ} :
    ∀ (e : Expr) (z : ℤ) (r : Finset Loc), eval M σ vars e = some (z, r) → z.natAbs ≤ M.wordMax := by
  intro e
  cases e <;> intro z r h <;>
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Machine.word, Machine.addr,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h <;>
    grind

theorem mem_of_mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (outs : List β), l.mapM f = some outs → ∀ o ∈ outs, ∃ k ∈ l, f k = some o := by
  intro l
  induction l with
  | nil => intro outs h o ho; simp at h; subst h; simp at ho
  | cons a l ih =>
    intro outs h o ho
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, r', hr', he⟩ := h
    simp at he; subst he
    rcases List.mem_cons.1 ho with rfl | ho
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨k, hk, hk'⟩ := ih r' hr' o ho
      exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩

theorem run_wordsOK (hW : 1 ≤ M.wordMax) : ∀ fuel s σ vars o, run M P fuel s σ vars = some o →
    WordsOK M σ → WordsOK M o.store := by
  intro fuel
  induction fuel with
  | zero => intro s σ vars o h; simp [run] at h
  | succ f ih =>
    intro s σ vars o h hσ
    cases s with
    | skip => simp [run] at h; subst h; exact hσ
    | setVar i e =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, he⟩ := h; cases he; exact hσ
    | write a e =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, y, hy, k, _, he⟩ := h; cases he
      intro c
      simp only [Function.update]
      split_ifs
      · subst_vars; exact eval_bound hW e y.1 y.2 hy
      · exact hσ c
    | rcopy d s =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, y, _, k, _, k', _, he⟩ := h; cases he; exact hσ
    | seq s t =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨o1, h1, o2, h2, he⟩ := h; cases he
      have h' := ih _ _ _ _ h2 (ih _ _ _ _ h1 hσ); exact h'
    | ite c s t =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, o1, h1, he⟩ := h; cases he
      have h' := ih _ _ _ _ h1 hσ; exact h'
    | call g args =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, b, _, o1, h1, he⟩ := h; cases he
      have h' := ih _ _ _ _ h1 hσ; exact h'
    | parFor i lo hi body =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, y, _, outs, houts, he⟩ := h
      split_ifs at he with hc
      cases he
      intro c
      rcases parStore_mem_cases c outs σ with h1 | ⟨o, ho, h1⟩
      · simp only [parStore] at h1; simp only; rw [h1]; exact hσ c
      · simp only [parStore] at h1; simp only; rw [h1]
        obtain ⟨k, -, hk⟩ := mem_of_mapM_some _ _ _ houts o ho
        exact ih _ _ _ _ hk hσ c
    | oracle u v d e =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, _, y, _, z, _, w, _, a, _, b, _, kd, _, ke, _, he⟩ := h
      split_ifs at he with hc
      cases he
      intro c
      simp only [storeAnswer]
      split_ifs
      · simp [hW]
      · simp [hW]
      · exact hσ c

end frame

end
end MSTCuts2027.Parallel



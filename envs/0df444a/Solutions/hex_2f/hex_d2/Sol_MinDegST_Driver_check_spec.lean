-- Prove2me | solution 1 for MinDegST.Driver.check_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:35:06.215556+00:00
-- url     : https://prove2.me/submissions/0eabf4ae-bb30-4e72-84ca-b34fd6aaa636

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Group.Action.Defs
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_mul {d a b : ℕ} (hv : (σ a * σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a * σ b))) :
    Runs V (.mul d a b) σ Q := ⟨1, _, .mul d a b σ hv, h⟩

theorem r_div {d a b : ℕ} (hv : (σ a / σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a / σ b))) :
    Runs V (.div d a b) σ Q := ⟨1, _, .div d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-- **While rule** with an invariant `I` and a potential `Φ` that pays for every iteration
(body cost plus the two jumps). Amortized loop bounds are expressed through `Φ`. -/
theorem r_while {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : Regs → Prop) (Φ : Regs → ℕ) (h0 : I σ)
    (hstep : ∀ σ, I σ → σ x < σ y →
      Runs V body σ (fun k σ' => I σ' ∧ k + 2 + Φ σ' ≤ Φ σ))
    (hQ : ∀ k σ', I σ' → ¬ σ' x < σ' y → k + Φ σ' ≤ Φ σ + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ n σ, Φ σ = n → I σ → ∃ k σ', Exec V (.whilelt x y body) σ k σ' ∧
      I σ' ∧ ¬ σ' x < σ' y ∧ k + Φ σ' ≤ Φ σ + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hn hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, hI1, hk1⟩ := hstep σ hI hc
        obtain ⟨k2, σ2, h2, hI2, hc2, hk2⟩ := ih (Φ σ1) (by omega) σ1 rfl hI1
        exact ⟨k1 + k2 + 2, σ2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', h1, h2, h3, h4⟩ := key _ σ rfl h0
  exact ⟨k, σ', h1, hQ k σ' h2 h3 h4⟩

/-- **Counted loop rule**: register `x` holds the iteration number `m`, register `y` holds `N`,
the body (cost at most `c`) advances `x` by one and keeps `y`. -/
theorem r_count {V x y N c : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (h0 : I 0 σ) (hx : σ x = 0) (hy : σ y = N)
    (hstep : ∀ m < N, ∀ σ, I m σ → σ x = m → σ y = N →
      Runs V body σ (fun k σ' => k ≤ c ∧ I (m + 1) σ' ∧ σ' x = (m + 1 : ℕ) ∧ σ' y = N))
    (hQ : ∀ k σ', k ≤ N * (c + 2) + 1 → I N σ' → σ' x = N → σ' y = N → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  refine r_while (fun σ => ∃ m ≤ N, I m σ ∧ σ x = (m : ℕ) ∧ σ y = N)
    (fun σ => (N - (σ x).toNat) * (c + 2)) ⟨0, by omega, h0, by simpa using hx, hy⟩ ?_ ?_
  · rintro τ ⟨m, hm, hI, hxm, hyN⟩ hlt
    have hmN : m < N := by rw [hxm, hyN] at hlt; exact_mod_cast hlt
    refine r_mono (hstep m hmN τ hI hxm hyN) ?_
    rintro k τ' ⟨hk, hI', hx', hy'⟩
    refine ⟨⟨m + 1, by omega, hI', hx', hy'⟩, ?_⟩
    simp only [hx', hxm, Int.toNat_natCast]
    have e : N - m = (N - (m + 1)) + 1 := by omega
    rw [e, add_mul, one_mul]
    omega
  · rintro k τ ⟨m, hm, hI, hxm, hyN⟩ hnlt hk
    have hmN : m = N := by
      rw [hxm, hyN] at hnlt
      have : ¬ m < N := by exact_mod_cast hnlt
      omega
    subst hmN
    refine hQ k τ ?_ hI hxm hyN
    simp only [hx, Int.toNat_zero, Nat.sub_zero] at hk
    omega

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_constN {d : ℕ} (c : ℕ) (hV : c ≤ V) (h : Q 1 (update σ d (c : ℤ))) :
    Runs V (.const d (c : ℤ)) σ Q := r_const (by simpa using hV) h

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

theorem r_subN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hyx : y ≤ x) (hV : x ≤ V)
    (h : Q 1 (update σ d ((x - y : ℕ) : ℤ))) : Runs V (.sub d a b) σ Q := by
  have e : σ a - σ b = ((x - y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_sub hyx]
  refine r_sub ?_ (by rw [e]; exact h)
  rw [e, Int.natAbs_natCast]
  exact le_trans (Nat.sub_le _ _) hV

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

/-- Store register `s` at the (natural) address held in register `a`. -/
theorem r_storeN {a s : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ s = v)
    (h : Q 1 (update σ x v)) : Runs V (.store a s) σ Q := by
  refine r_store ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
end

section
/-! Pure facts: connectivity of edge lists, the union-find state, degrees. -/

set_option autoImplicit false

namespace MinDegST.Driver

open Function

lemma pairs_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) : pairs (e :: l) = e.1 :: e.2 :: pairs l := rfl

lemma pairs_length (l : List (ℕ × ℕ)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [pairs_cons]; simp only [List.length_cons, ih]; omega

lemma pairs_getD (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length) :
    (pairs l).getD (2 * i) 0 = l[i].1 ∧ (pairs l).getD (2 * i + 1) 0 = l[i].2 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons e l ih =>
    cases i with
    | zero => simp [pairs_cons]
    | succ i =>
      have := ih i (by simpa using hi)
      rw [pairs_cons, show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      simpa only [List.getD_cons_succ, List.getElem_cons_succ] using this

lemma pairs_append (l l' : List (ℕ × ℕ)) : pairs (l ++ l') = pairs l ++ pairs l' :=
  List.flatMap_append

lemma conn_refl (p : List (ℕ × ℕ)) (u : ℕ) : Conn p u u := Relation.EqvGen.refl u

lemma conn_symm {p : List (ℕ × ℕ)} {u v : ℕ} (h : Conn p u v) : Conn p v u :=
  Relation.EqvGen.symm _ _ h

lemma conn_trans {p : List (ℕ × ℕ)} {u v w : ℕ} (h : Conn p u v) (h' : Conn p v w) : Conn p u w :=
  Relation.EqvGen.trans _ _ _ h h'

lemma conn_mem {p : List (ℕ × ℕ)} {u v : ℕ} (h : (u, v) ∈ p) : Conn p u v :=
  Relation.EqvGen.rel _ _ h

lemma conn_nil {u v : ℕ} (h : Conn [] u v) : u = v := by
  unfold Conn at h
  induction h with
  | rel _ _ h => simp at h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

lemma conn_mono {p p' : List (ℕ × ℕ)} (hp : ∀ e ∈ p, e ∈ p') {u v : ℕ} (h : Conn p u v) :
    Conn p' u v := by
  unfold Conn at h
  induction h with
  | rel x y h => exact conn_mem (hp _ h)
  | refl x => exact conn_refl _ _
  | symm x y _ ih => exact conn_symm ih
  | trans x y z _ _ ih ih' => exact conn_trans ih ih'

lemma conn_snoc {p : List (ℕ × ℕ)} {a b u v : ℕ} :
    Conn (p ++ [(a, b)]) u v ↔
      Conn p u v ∨ (Conn p u a ∧ Conn p b v) ∨ (Conn p u b ∧ Conn p a v) := by
  constructor
  · intro h
    unfold Conn at h
    induction h with
    | rel x y h =>
      rcases List.mem_append.1 h with h | h
      · exact Or.inl (conn_mem h)
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Or.inl ⟨conn_refl _ _, conn_refl _ _⟩)
    | refl x => exact Or.inl (conn_refl _ _)
    | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (conn_symm h)
      · exact Or.inr (Or.inr ⟨conn_symm h2, conn_symm h1⟩)
      · exact Or.inr (Or.inl ⟨conn_symm h2, conn_symm h1⟩)
    | trans x y z _ _ ih ih' =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih' with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl (conn_trans h k)
      · exact Or.inr (Or.inl ⟨conn_trans h k1, k2⟩)
      · exact Or.inr (Or.inr ⟨conn_trans h k1, k2⟩)
      · exact Or.inr (Or.inl ⟨h1, conn_trans h2 k⟩)
      · exact Or.inr (Or.inl ⟨h1, k2⟩)
      · exact Or.inl (conn_trans h1 k2)
      · exact Or.inr (Or.inr ⟨h1, conn_trans h2 k⟩)
      · exact Or.inl (conn_trans h1 k2)
      · exact Or.inr (Or.inr ⟨h1, k2⟩)
  · have mono : ∀ x y, Conn p x y → Conn (p ++ [(a, b)]) x y := fun x y h =>
      conn_mono (fun e he => List.mem_append_left _ he) h
    have ab : Conn (p ++ [(a, b)]) a b := conn_mem (by simp)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mono _ _ h
    · exact conn_trans (mono _ _ h1) (conn_trans ab (mono _ _ h2))
    · exact conn_trans (mono _ _ h1) (conn_trans (conn_symm ab) (mono _ _ h2))

lemma forestL_nil : ForestL [] := fun p e s h => by simp at h

lemma forestL_snoc {p : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    ForestL (p ++ [e]) ↔ ForestL p ∧ ¬ Conn p e.1 e.2 := by
  constructor
  · intro h
    refine ⟨fun p' e' s hp => h p' e' (s ++ [e]) (by rw [hp]; simp), h p e [] (by simp)⟩
  · rintro ⟨h, hne⟩ p' e' s hp
    rcases List.eq_nil_or_concat s with rfl | ⟨s', x, rfl⟩
    · obtain ⟨h1, h2⟩ := List.append_inj' hp rfl
      simp only [List.cons.injEq, and_true] at h2
      subst h1 h2
      exact hne
    · have hp' : p ++ [e] = (p' ++ e' :: s') ++ [x] := by simpa using hp
      exact h p' e' s' (List.append_inj' hp' rfl).1

lemma degL_nil (v : ℕ) : degL [] v = 0 := rfl

lemma degL_snoc (p : List (ℕ × ℕ)) (a b v : ℕ) :
    degL (p ++ [(a, b)]) v = degL p v + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  unfold degL
  simp only [List.countP_append, List.countP_singleton, beq_iff_eq]
  omega

lemma degL_le_of_prefix (p s : List (ℕ × ℕ)) (v : ℕ) : degL p v ≤ degL (p ++ s) v := by
  unfold degL
  simp only [List.countP_append]
  omega

lemma degL_le (p : List (ℕ × ℕ)) (v : ℕ) : degL p v ≤ 2 * p.length := by
  unfold degL
  have := List.countP_le_length (p := fun e : ℕ × ℕ => e.1 == v) (l := p)
  have := List.countP_le_length (p := fun e : ℕ × ℕ => e.2 == v) (l := p)
  omega

lemma good_nil (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : Good n E k [] :=
  ⟨fun e he => by simp at he, forestL_nil, fun v => by simp [degL_nil]⟩

lemma good_prefix {n : ℕ} {E : List (ℕ × ℕ)} {k : ℕ} {p s : List (ℕ × ℕ)}
    (h : Good n E k (p ++ s)) : Good n E k p := by
  refine ⟨fun e he => h.edge e (List.mem_append_left _ he), ?_,
    fun v => le_trans (degL_le_of_prefix p s v) (h.deg v)⟩
  intro p' e s' hp
  exact h.forest p' e (s' ++ s) (by rw [hp]; simp)

/-! ## Union-find -/

def cls (n : ℕ) (rep : ℕ → ℕ) (r : ℕ) : Finset ℕ := (Finset.range n).filter fun u => rep u = r

structure UF (n : ℕ) (p : List (ℕ × ℕ)) (pa sz rep : ℕ → ℕ) : Prop where
  rep_lt : ∀ v < n, rep v < n
  rep_rep : ∀ v < n, rep (rep v) = rep v
  root : ∀ v < n, pa v = 0 ↔ rep v = v
  par : ∀ v < n, pa v ≠ 0 → pa v - 1 < n ∧ rep (pa v - 1) = rep v ∧ 2 * sz v ≤ sz (pa v - 1)
  sz_pos : ∀ v < n, 1 ≤ sz v
  sz_le : ∀ v < n, sz v ≤ n
  sz_root : ∀ v < n, pa v = 0 → sz v = (cls n rep v).card
  conn : ∀ u < n, ∀ v < n, rep u = rep v ↔ Conn p u v

lemma uf_nil (n : ℕ) : UF n [] (fun _ => 0) (fun _ => 1) id := by
  refine ⟨fun v h => h, fun _ _ => rfl, fun _ _ => by simp, fun _ _ h => absurd rfl h,
    fun _ _ => le_rfl, fun v h => by omega, fun v h _ => ?_, fun u _ v _ => ?_⟩
  · have : cls n id v = {v} := by
      ext u
      simp only [cls, id_eq, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [this]; rfl
  · refine ⟨fun h => ?_, conn_nil⟩
    simp only [id_eq] at h
    subst h
    exact conn_refl _ _

lemma uf_card_two {n : ℕ} {p : List (ℕ × ℕ)} {pa sz rep : ℕ → ℕ} (h : UF n p pa sz rep)
    {x y : ℕ} (hx : x < n) (hy : y < n) (hpx : pa x = 0) (hpy : pa y = 0) (hxy : x ≠ y) :
    sz x + sz y ≤ n ∧ (cls n rep x ∪ cls n rep y).card = sz x + sz y := by
  have hd : Disjoint (cls n rep x) (cls n rep y) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [cls, Finset.mem_filter] at hu hu'
    exact hxy (hu.2.symm.trans hu'.2)
  have hc : (cls n rep x ∪ cls n rep y).card = sz x + sz y := by
    rw [Finset.card_union_of_disjoint hd, h.sz_root x hx hpx, h.sz_root y hy hpy]
  refine ⟨?_, hc⟩
  rw [← hc]
  refine le_trans (Finset.card_le_card (t := Finset.range n) ?_) (by simp)
  exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Link the root `x` below the root `y`. -/
lemma uf_union {n : ℕ} {p : List (ℕ × ℕ)} {pa sz rep : ℕ → ℕ} (h : UF n p pa sz rep)
    {a b x y : ℕ} (ha : a < n) (hb : b < n) (hab : rep a ≠ rep b)
    (hxy : x = rep a ∧ y = rep b ∨ x = rep b ∧ y = rep a) (hs : sz x ≤ sz y) :
    UF n (p ++ [(a, b)]) (update pa x (y + 1)) (update sz y (sz x + sz y))
      (fun v => if rep v = x then y else rep v) := by
  have hxn : x < n := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.rep_lt _ ‹_›
  have hyn : y < n := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.rep_lt _ ‹_›
  have hrx : rep x = x := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.rep_rep _ ‹_›
  have hry : rep y = y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.rep_rep _ ‹_›
  have hne : x ≠ y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab, hab.symm]
  have hpx : pa x = 0 := (h.root x hxn).2 hrx
  have hpy : pa y = 0 := (h.root y hyn).2 hry
  obtain ⟨hsum, hcard⟩ := uf_card_two h hxn hyn hpx hpy hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    show (if rep v = x then y else rep v) < n
    split_ifs
    exacts [hyn, h.rep_lt v hv]
  · intro v hv
    by_cases c : rep v = x
    · simp [c, hry, hne.symm]
    · simp [c, h.rep_rep v hv]
  · intro v hv
    show _ ↔ (if rep v = x then y else rep v) = v
    by_cases e : v = x
    · subst e
      rw [update_self, if_pos hrx]
      exact ⟨fun c => by omega, fun c => absurd c.symm hne⟩
    · rw [update_of_ne e]
      by_cases c : rep v = x
      · rw [if_pos c]
        constructor
        · intro hp
          exact absurd (((h.root v hv).1 hp).symm.trans c) e
        · intro c'
          subst c'
          exact absurd (hry.symm.trans c) hne.symm
      · rw [if_neg c]; exact h.root v hv
  · intro v hv hp
    by_cases e : v = x
    · subst e
      rw [update_self, Nat.add_sub_cancel]
      refine ⟨hyn, ?_, ?_⟩
      · simp [hry, hne.symm, hrx]
      · rw [update_of_ne hne, update_self]; omega
    · rw [update_of_ne e] at hp ⊢
      obtain ⟨h1, h2, h3⟩ := h.par v hv hp
      refine ⟨h1, by simp only [h2], ?_⟩
      have vy : v ≠ y := fun c => hp (c ▸ hpy)
      rw [update_of_ne vy]
      by_cases c : pa v - 1 = y
      · rw [c, update_self]; rw [c] at h3; omega
      · rw [update_of_ne c]; exact h3
  · intro v hv
    rw [update_apply]
    split_ifs
    · have := h.sz_pos y hyn; omega
    · exact h.sz_pos v hv
  · intro v hv
    rw [update_apply]
    split_ifs
    exacts [hsum, h.sz_le v hv]
  · intro v hv hp
    have vx : v ≠ x := fun c => by rw [c, update_self] at hp; omega
    rw [update_of_ne vx] at hp
    have hrv : rep v = v := (h.root v hv).1 hp
    by_cases vy : v = y
    · subst vy
      rw [update_self, ← hcard]
      congr 1
      ext u
      simp only [cls, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      by_cases c : rep u = x
      · simp only [c, ↓reduceIte, and_true]
        exact ⟨fun h => h.elim id And.left, fun h => Or.inl h⟩
      · simp only [c, ↓reduceIte, and_false, false_or]
    · rw [update_of_ne vy, h.sz_root v hv hp]
      congr 1
      ext u
      simp only [cls, Finset.mem_filter, Finset.mem_range]
      by_cases c : rep u = x
      · rw [if_pos c, c]
        constructor
        · rintro ⟨_, e⟩; exact absurd e.symm vx
        · rintro ⟨_, e⟩; exact absurd e.symm vy
      · rw [if_neg c]
  · intro u hu v hv
    rw [conn_snoc, ← h.conn u hu v hv, ← h.conn u hu a ha, ← h.conn b hb v hv,
      ← h.conn u hu b hb, ← h.conn a ha v hv]
    show (if rep u = x then y else rep u) = (if rep v = x then y else rep v) ↔ _
    rcases hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 e2 <;> split_ifs <;> grind

end MinDegST.Driver
end

section
/-! Small lemmas shared by the phase proofs. -/

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

lemma lay (q : Par) : q.B + 2 * q.m + 102 = q.HA ∧ q.HA + q.n * q.n = q.PA ∧ q.PA + q.n = q.SZ ∧
    q.SZ + q.n = q.DG ∧ q.DG + q.n = q.FC ∧ q.FC + 2 * q.n = q.BS ∧ q.BS + 2 * q.n + 8 = q.BL := by
  unfold Par.BL Par.BS Par.FC Par.DG Par.SZ Par.PA Par.HA
  omega

lemma static_congr {q : Par} {σ σ' : Regs} (h : Static q σ) (e : ∀ a, IsStatic q a → σ' a = σ a) :
    Static q σ' := by
  have L := lay q
  have r : ∀ a, 2 ≤ a → a < 20 → σ' a = σ a := fun a h1 h2 => e a (Or.inl ⟨h1, h2⟩)
  have mat : ∀ u < q.n, ∀ v < q.n, σ' (q.HA + (u * q.n + v)) = σ (q.HA + (u * q.n + v)) := by
    intro u hu v hv
    have : u * q.n + v < q.n * q.n := by
      calc u * q.n + v < u * q.n + q.n := by omega
        _ = (u + 1) * q.n := by ring
        _ ≤ q.n * q.n := Nat.mul_le_mul_right _ hu
    exact e _ (Or.inr ⟨by omega, by omega⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 17
    · rw [r _ (by omega) (by omega)]
      first
        | exact h.r2 | exact h.r3 | exact h.r4 | exact h.r5 | exact h.r7 | exact h.r8
        | exact h.r9 | exact h.r10 | exact h.r11 | exact h.r12 | exact h.r13 | exact h.r14
        | exact h.r15 | exact h.r16 | exact h.r17 | exact h.r18 | exact h.r19
  · intro j hj
    have hm : q.E.length = q.m := rfl
    rw [e _ (Or.inr ⟨by omega, by omega⟩)]
    exact h.edges j hj
  · intro u hu v hv ha
    rw [mat u hu v hv]; exact h.mat1 u hu v hv ha
  · intro u hu v hv ha
    rw [mat u hu v hv]; exact h.mat0 u hu v hv ha

lemma copy_spec {Vo s d c S D N : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}
    (hs : σ s = S) (hd : σ d = D) (hc : σ c = N) (h3 : σ 3 = ((1 : ℕ) : ℤ))
    (hs' : s < 128 ∧ s ≠ 30 ∧ s ≠ 31 ∧ s ≠ 32) (hd' : d < 128 ∧ d ≠ 30 ∧ d ≠ 31 ∧ d ≠ 32)
    (hc' : c < 128 ∧ c ≠ 30 ∧ c ≠ 31 ∧ c ≠ 32)
    (hS : 128 ≤ S) (hD : 128 ≤ D) (hdis : S + N ≤ D ∨ D + N ≤ S)
    (hSV : S + N ≤ Vo) (hDV : D + N ≤ Vo) (h1 : 1 ≤ Vo)
    (hQ : ∀ k σ', k ≤ 7 * N + 3 → (∀ i < N, σ' (D + i) = σ (S + i)) →
      (∀ a, a ≠ 30 → a ≠ 31 → a ≠ 32 → (a < D ∨ D + N ≤ a) → σ' a = σ a) → Q k σ') :
    Runs Vo (copyBlk s d c) σ Q := by
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_count (N := N) (c := 5)
    (fun i τ => (∀ j < i, τ (D + j) = σ (S + j)) ∧
      ∀ a, a ≠ 30 → a ≠ 31 → a ≠ 32 → (a < D ∨ D + i ≤ a) → τ a = σ a) ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun j hj => by omega, fun a ha _ _ _ => update_of_ne ha _ _⟩
  · simp
  · rw [update_of_ne (by omega)]; exact hc
  · rintro i hi τ ⟨hI, hfr⟩ h30 hcτ
    have es : τ s = (S : ℤ) := by
      rw [hfr s hs'.2.1 hs'.2.2.1 hs'.2.2.2 (Or.inl (by omega))]; exact hs
    have ed : τ d = (D : ℤ) := by
      rw [hfr d hd'.2.1 hd'.2.2.1 hd'.2.2.2 (Or.inl (by omega))]; exact hd
    have e3 : τ 3 = ((1 : ℕ) : ℤ) := by
      rw [hfr 3 (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact h3
    refine r_seq (r_addN S i es h30 (by omega) ?_)
    refine r_seq (r_loadN (S + i) (σ (S + i)) (by simp) ?_ ?_)
    · rw [update_of_ne (by omega)]
      exact hfr _ (by omega) (by omega) (by omega) (by omega)
    refine r_seq (r_addN D i ?_ ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact ed
    · simp (disch := omega) only [update_of_ne]; exact h30
    refine r_seq (r_storeN (D + i) (σ (S + i)) (by simp) ?_ ?_)
    · simp (disch := omega) only [update_of_ne, update_self]
    refine r_addN i 1 ?_ ?_ (by omega) ?_
    · simp (disch := omega) only [update_of_ne]; exact h30
    · simp (disch := omega) only [update_of_ne]; exact e3
    refine ⟨by omega, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro j hj
      rw [update_of_ne (by omega)]
      by_cases e : j = i
      · subst e; rw [update_self]
      · simp (disch := omega) only [update_of_ne]
        exact hI j (by omega)
    · intro a h30' h31 h32 ha
      simp (disch := omega) only [update_of_ne]
      exact hfr a h30' h31 h32 (by omega)
    · simp
    · simp (disch := omega) only [update_of_ne]; exact hcτ
  · rintro k τ hk ⟨hI, hfr⟩ _ _
    exact hQ _ _ (by omega) hI hfr

lemma getD_app_l (l l' : List ℕ) (i : ℕ) (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_r (l l' : List ℕ) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

lemma emem_get {σ : Regs} {a : ℕ} {F : List (ℕ × ℕ)} (h : EMem σ a F) (i : ℕ) (hi : i < F.length) :
    σ (a + 2 * i) = (F[i].1 : ℕ) ∧ σ (a + (2 * i + 1)) = (F[i].2 : ℕ) := by
  refine ⟨?_, ?_⟩
  · rw [h _ (by omega), (pairs_getD F i hi).1]
  · rw [h _ (by omega), (pairs_getD F i hi).2]

lemma emem_nil (σ : Regs) (a : ℕ) : EMem σ a [] := fun j hj => by simp at hj

lemma emem_take {σ : Regs} {a : ℕ} {p F : List (ℕ × ℕ)} (hF : EMem σ a F) (hp : EMem σ a p)
    (h : p.length ≤ F.length) : p = F.take p.length := by
  refine List.ext_getElem (by simp [h]) (fun i h1 h2 => ?_)
  rw [List.getElem_take]
  have x := emem_get hp i h1
  have y := emem_get hF i (by omega)
  refine Prod.ext ?_ ?_
  · exact_mod_cast x.1.symm.trans y.1
  · exact_mod_cast x.2.symm.trans y.2

lemma emem_snoc {σ : Regs} {a x y : ℕ} {p : List (ℕ × ℕ)} (hp : EMem σ a p)
    (hx : σ (a + 2 * p.length) = x) (hy : σ (a + (2 * p.length + 1)) = y) :
    EMem σ a (p ++ [(x, y)]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rw [pairs_append]
  have hl := pairs_length p
  by_cases c : j < 2 * p.length
  · rw [getD_app_l _ _ _ (by omega)]; exact hp j c
  · rw [getD_app_r _ _ _ (by omega), hl]
    have : j = 2 * p.length ∨ j = 2 * p.length + 1 := by omega
    rcases this with rfl | rfl
    · rw [Nat.sub_self]; exact hx
    · rw [show 2 * p.length + 1 - 2 * p.length = 1 by omega]; exact hy

end MinDegST.Driver
end

section
set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

/-- Union-find and degree arrays for the edges `p`. -/
def UMem (q : Par) (σ : Regs) (p : List (ℕ × ℕ)) : Prop :=
  ∃ pa sz rep : ℕ → ℕ, UF q.n p pa sz rep ∧ ∀ v < q.n,
    σ (q.PA + v) = pa v ∧ σ (q.SZ + v) = sz v ∧ σ (q.DG + v) = degL p v

lemma find_spec {Vo x : ℕ} {q : Par} {σ : Regs} {p : List (ℕ × ℕ)} {pa sz rep : ℕ → ℕ}
    {Q : ℕ → Regs → Prop} (U : UF q.n p pa sz rep) (hmem : ∀ v < q.n, σ (q.PA + v) = pa v)
    (h8 : σ 8 = q.PA) (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h5 : σ 5 = ((0 : ℕ) : ℤ))
    (hPA : 128 ≤ q.PA) (hVo : q.PA + q.n + 1 ≤ Vo) (h60 : σ 60 = x) (hx : x < q.n)
    (hQ : ∀ t σ', t ≤ 8 * Nat.size q.n + 20 → σ' 60 = (rep x : ℤ) →
      (∀ a, a ≠ 60 → a ≠ 69 → a ≠ 70 → σ' a = σ a) → Q t σ') :
    Runs Vo find σ Q := by
  refine r_seq (r_addN q.PA x h8 h60 (by omega) ?_)
  refine r_seq (r_loadN (q.PA + x) (pa x) (by simp) ?_ ?_)
  · rw [update_of_ne (by omega)]; exact hmem x hx
  have hsize : ∀ v < q.n, Nat.log2 (sz v) < Nat.size q.n := by
    intro v hv
    have h1 := U.sz_pos v hv
    rw [Nat.log2_lt (by omega)]
    exact lt_of_le_of_lt (U.sz_le v hv) (Nat.lt_size_self _)
  refine r_while
    (fun τ => ∃ c < q.n, rep c = rep x ∧ τ 60 = c ∧ τ 70 = pa c ∧
      ∀ a, a ≠ 60 → a ≠ 69 → a ≠ 70 → τ a = σ a)
    (fun τ => 8 * (Nat.size q.n - Nat.log2 (sz (τ 60).toNat))) ?_ ?_ ?_
  · refine ⟨x, hx, rfl, ?_, by simp, fun a _ h69 h70 => ?_⟩
    · simp (disch := omega) only [update_of_ne]; exact h60
    · simp (disch := omega) only [update_of_ne]
  · rintro τ ⟨c, hc, hr, c60, c70, hfr⟩ hlt
    have e5 : τ 5 = ((0 : ℕ) : ℤ) := by rw [hfr 5 (by omega) (by omega) (by omega)]; exact h5
    have e3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [hfr 3 (by omega) (by omega) (by omega)]; exact h3
    have e8 : τ 8 = (q.PA : ℤ) := by rw [hfr 8 (by omega) (by omega) (by omega)]; exact h8
    rw [e5, c70] at hlt
    have hpa : pa c ≠ 0 := by omega
    obtain ⟨hlt', hrep, h2⟩ := U.par c hc hpa
    have hn : pa c ≤ q.n := by omega
    refine r_seq (r_subN (pa c) 1 c70 e3 (by omega) (by omega) ?_)
    refine r_seq (r_addN q.PA (pa c - 1) ?_ ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact e8
    · rw [update_self]
    refine r_loadN (q.PA + (pa c - 1)) (pa (pa c - 1)) (by simp) ?_ ?_
    · simp (disch := omega) only [update_of_ne]
      rw [hfr _ (by omega) (by omega) (by omega)]
      exact hmem _ hlt'
    refine ⟨⟨pa c - 1, hlt', hrep.trans hr, ?_, by simp, ?_⟩, ?_⟩
    · simp (disch := omega) only [update_of_ne, update_self]
    · intro a h60' h69 h70
      simp (disch := omega) only [update_of_ne]
      exact hfr a h60' h69 h70
    · simp (disch := omega) only [update_of_ne, update_self]
      rw [c60]
      simp only [Int.toNat_natCast]
      have hp := U.sz_pos c hc
      have hl : Nat.log2 (sz c) + 1 ≤ Nat.log2 (sz (pa c - 1)) := by
        rw [Nat.le_log2 (by omega), pow_succ]
        have := Nat.log2_self_le (n := sz c) (by omega)
        omega
      have := hsize _ hlt'
      omega
  · rintro t τ ⟨c, hc, hr, c60, c70, hfr⟩ hnlt ht
    have e5 : τ 5 = ((0 : ℕ) : ℤ) := by rw [hfr 5 (by omega) (by omega) (by omega)]; exact h5
    rw [e5, c70] at hnlt
    have hpa : pa c = 0 := by omega
    have : rep c = c := (U.root c hc).1 hpa
    refine hQ _ _ ?_ (by rw [c60, ← hr, this]) hfr
    have : 8 * (Nat.size q.n -
        Nat.log2 (sz (update (update σ 69 ((q.PA + x : ℕ) : ℤ)) 70 (pa x : ℤ) 60).toNat))
        ≤ 8 * Nat.size q.n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega

lemma good_snoc_iff {n k a b : ℕ} {E p : List (ℕ × ℕ)} (hp : Good n E k p) :
    Good n E k (p ++ [(a, b)]) ↔
      a < n ∧ b < n ∧ Adj E a b ∧ ¬ Conn p a b ∧ degL p a ≤ k ∧ degL p b ≤ k := by
  constructor
  · intro h
    have he := h.edge (a, b) (by simp)
    have hc := (forestL_snoc.1 h.forest).2
    have hab : a ≠ b := fun e => hc (by subst e; exact conn_refl _ _)
    have da := h.deg a
    have db := h.deg b
    rw [degL_snoc, if_pos rfl, if_neg hab.symm] at da
    rw [degL_snoc, if_pos rfl, if_neg hab] at db
    exact ⟨he.1, he.2.1, he.2.2, hc, by omega, by omega⟩
  · rintro ⟨ha, hb, hadj, hc, da, db⟩
    have hab : a ≠ b := fun e => hc (by subst e; exact conn_refl _ _)
    refine ⟨fun e he => ?_, forestL_snoc.2 ⟨hp.forest, hc⟩, fun v => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · exact hp.edge e he
      · rw [List.mem_singleton.1 he]; exact ⟨ha, hb, hadj⟩
    · rw [degL_snoc]
      have := hp.deg v
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hab
      · subst h1; omega
      · subst h2; omega
      · omega

/-- What happens to one edge `(u, v)` read from a returned forest. -/
def EdgeOut (q : Par) (k : ℕ) (p : List (ℕ × ℕ)) (u v : ℤ) (σ σ' : Regs) : Prop :=
  (∀ a, a ≠ 22 → (a < 50 ∨ 71 ≤ a) → (a < q.PA ∨ q.FC ≤ a) → σ' a = σ a) ∧
  ((σ' 22 = 1 ∧ ∃ a b : ℕ, u = a ∧ v = b ∧ Good q.n q.E k (p ++ [(a, b)]) ∧
      UMem q σ' (p ++ [(a, b)])) ∨
   (σ' 22 = 0 ∧ ¬ ∃ a b : ℕ, u = a ∧ v = b ∧ Good q.n q.E k (p ++ [(a, b)])))

lemma fail_spec {Vo : ℕ} {q : Par} {k : ℕ} {p : List (ℕ × ℕ)} {u v : ℤ} {σ τ : Regs}
    {Q : ℕ → Regs → Prop}
    (hfr : ∀ a, a ≠ 22 → (a < 50 ∨ 71 ≤ a) → (a < q.PA ∨ q.FC ≤ a) → τ a = σ a)
    (hno : ¬ ∃ a b : ℕ, u = a ∧ v = b ∧ Good q.n q.E k (p ++ [(a, b)]))
    (hQ : ∀ σ', EdgeOut q k p u v σ σ' → Q 1 σ') : Runs Vo fail τ Q := by
  refine r_const (show (0:ℤ).natAbs ≤ Vo by simp) (hQ _ ⟨?_, Or.inr ⟨by simp, hno⟩⟩)
  intro a h22 h1 h2
  rw [update_of_ne h22]; exact hfr a h22 h1 h2

/-- The union step on the parent and size arrays. -/
lemma union_spec {Vo ra rb : ℕ} {q : Par} {σ : Regs} {pa sz : ℕ → ℕ} {Q : ℕ → Regs → Prop}
    (mpa : ∀ x < q.n, σ (q.PA + x) = pa x) (msz : ∀ x < q.n, σ (q.SZ + x) = sz x)
    (h8 : σ 8 = q.PA) (h9 : σ 9 = q.SZ) (h3 : σ 3 = ((1 : ℕ) : ℤ))
    (h55 : σ 55 = ra) (h56 : σ 56 = rb) (hra : ra < q.n) (hrb : rb < q.n) (hne : ra ≠ rb)
    (hsum : sz ra + sz rb ≤ q.n) (hPA : 128 ≤ q.PA) (hSZ : q.PA + q.n = q.SZ)
    (hVo : q.SZ + 2 * q.n + 2 ≤ Vo)
    (hQ : ∀ t σ' x y, t ≤ 12 → (x = ra ∧ y = rb ∨ x = rb ∧ y = ra) → sz x ≤ sz y →
      (∀ z < q.n, σ' (q.PA + z) = ((update pa x (y + 1) z : ℕ) : ℤ)) →
      (∀ z < q.n, σ' (q.SZ + z) = ((update sz y (sz x + sz y) z : ℕ) : ℤ)) →
      (∀ z, (z < 62 ∨ 69 ≤ z) → (z < q.PA ∨ q.SZ + q.n ≤ z) → σ' z = σ z) → Q t σ') :
    Runs Vo union σ Q := by
  refine r_seq (r_addN q.SZ ra h9 h55 (by omega) ?_)
  refine r_seq (r_loadN (q.SZ + ra) (sz ra : ℤ) (by simp) ?_ ?_)
  · rw [update_of_ne (by omega)]; exact msz _ hra
  refine r_seq (r_addN q.SZ rb ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne]; exact h9
  · simp (disch := omega) only [update_of_ne]; exact h56
  refine r_seq (r_loadN (q.SZ + rb) (sz rb : ℤ) (by simp) ?_ ?_)
  · simp (disch := omega) only [update_of_ne]; exact msz _ hrb
  refine r_seq (r_addN (sz ra) (sz rb) ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update σ 62 ((q.SZ + ra : ℕ) : ℤ)) 63
      (sz ra : ℤ)) 64 ((q.SZ + rb : ℕ) : ℤ)) 65 (sz rb : ℤ)) 66 ((sz ra + sz rb : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ z, z < 62 ∨ 67 ≤ z → τ z = σ z := by
    intro z hz
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have z62 : τ 62 = ((q.SZ + ra : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have z63 : τ 63 = (sz ra : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have z64 : τ 64 = ((q.SZ + rb : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have z65 : τ 65 = (sz rb : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have z66 : τ 66 = ((sz ra + sz rb : ℕ) : ℤ) := by rw [hτ, update_self]
  have t8 : τ 8 = (q.PA : ℤ) := (g 8 (by omega)).trans h8
  have t3 : τ 3 = ((1 : ℕ) : ℤ) := (g 3 (by omega)).trans h3
  have t55 : τ 55 = (ra : ℤ) := (g 55 (by omega)).trans h55
  have t56 : τ 56 = (rb : ℤ) := (g 56 (by omega)).trans h56
  have fin : ∀ (x y sy : ℕ), x < q.n → y < q.n → sy = q.SZ + y → ∀ σ' : Regs,
      σ' = update (update (update (update τ 67 ((q.PA + x : ℕ) : ℤ)) 68 ((y + 1 : ℕ) : ℤ))
        (q.PA + x) ((y + 1 : ℕ) : ℤ)) sy ((sz ra + sz rb : ℕ) : ℤ) →
      sz x + sz y = sz ra + sz rb →
      (∀ z < q.n, σ' (q.PA + z) = ((update pa x (y + 1) z : ℕ) : ℤ)) ∧
      (∀ z < q.n, σ' (q.SZ + z) = ((update sz y (sz x + sz y) z : ℕ) : ℤ)) ∧
      (∀ z, (z < 62 ∨ 69 ≤ z) → (z < q.PA ∨ q.SZ + q.n ≤ z) → σ' z = σ z) := by
    intro x y sy hx hy hsy σ' e hs
    subst e hsy
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z h1 h2 => ?_⟩
    · rw [update_of_ne (by omega)]
      by_cases e : z = x
      · subst e; simp
      · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
          update_of_ne e, g _ (by omega)]
        exact mpa z hz
    · by_cases e : z = y
      · subst e; rw [update_self, update_self, hs]
      · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
          update_of_ne (by omega), update_of_ne e, g _ (by omega)]
        exact msz z hz
    · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega),
        update_of_ne (by omega), g _ (by omega)]
  refine r_ifle (fun c => ?_) (fun c => ?_)
  · rw [z63, z65] at c
    have hs : sz ra ≤ sz rb := by exact_mod_cast c
    refine r_seq (r_addN q.PA ra t8 t55 (by omega) ?_)
    refine r_seq (r_addN rb 1 ?_ ?_ (by omega) ?_)
    · rw [update_of_ne (by omega)]; exact t56
    · rw [update_of_ne (by omega)]; exact t3
    refine r_seq (r_storeN (q.PA + ra) ((rb + 1 : ℕ) : ℤ) ?_ (by simp) ?_)
    · rw [update_of_ne (by omega), update_self]
    refine r_storeN (q.SZ + rb) ((sz ra + sz rb : ℕ) : ℤ) ?_ ?_ ?_
    · simp (disch := omega) only [update_of_ne]; exact z64
    · simp (disch := omega) only [update_of_ne]; exact z66
    obtain ⟨a1, a2, a3⟩ := fin ra rb _ hra hrb rfl _ rfl rfl
    exact hQ _ _ ra rb (by omega) (Or.inl ⟨rfl, rfl⟩) hs a1 a2 a3
  · rw [z63, z65] at c
    have hs : sz rb ≤ sz ra := by
      have : ¬ sz ra ≤ sz rb := by exact_mod_cast c
      omega
    refine r_seq (r_addN q.PA rb t8 t56 (by omega) ?_)
    refine r_seq (r_addN ra 1 ?_ ?_ (by omega) ?_)
    · rw [update_of_ne (by omega)]; exact t55
    · rw [update_of_ne (by omega)]; exact t3
    refine r_seq (r_storeN (q.PA + rb) ((ra + 1 : ℕ) : ℤ) ?_ (by simp) ?_)
    · rw [update_of_ne (by omega), update_self]
    refine r_storeN (q.SZ + ra) ((sz ra + sz rb : ℕ) : ℤ) ?_ ?_ ?_
    · simp (disch := omega) only [update_of_ne]; exact z62
    · simp (disch := omega) only [update_of_ne]; exact z66
    obtain ⟨a1, a2, a3⟩ := fin rb ra _ hrb hra rfl _ rfl (Nat.add_comm _ _)
    exact hQ _ _ rb ra (by omega) (Or.inr ⟨rfl, rfl⟩) hs a1 a2 a3

/-- Union, then the two degree updates. -/
lemma link_spec {Vo a b : ℕ} {q : Par} {σ : Regs} {p : List (ℕ × ℕ)} {pa sz rep : ℕ → ℕ}
    {Q : ℕ → Regs → Prop} (U : UF q.n p pa sz rep)
    (mem : ∀ v < q.n, σ (q.PA + v) = pa v ∧ σ (q.SZ + v) = sz v ∧ σ (q.DG + v) = degL p v)
    (ha : a < q.n) (hb : b < q.n) (hne : rep a ≠ rep b) (hpn : p.length ≤ q.n)
    (h8 : σ 8 = q.PA) (h9 : σ 9 = q.SZ) (h3 : σ 3 = ((1 : ℕ) : ℤ))
    (h55 : σ 55 = rep a) (h56 : σ 56 = rep b)
    (h57 : σ 57 = (q.DG + a : ℕ)) (h58 : σ 58 = degL p a)
    (h59 : σ 59 = (q.DG + b : ℕ)) (h61 : σ 61 = degL p b)
    (hPA : 128 ≤ q.PA) (hVo : q.DG + 3 * q.n + 2 ≤ Vo)
    (hQ : ∀ t σ', t ≤ 20 → UMem q σ' (p ++ [(a, b)]) →
      (∀ z, (z < 57 ∨ 69 ≤ z) → (z < q.PA ∨ q.DG + q.n ≤ z) → σ' z = σ z) → Q t σ') :
    Runs Vo link σ Q := by
  have L := lay q
  have hab : a ≠ b := fun e => hne (by rw [e])
  have hda : degL p a ≤ 2 * q.n := le_trans (degL_le _ _) (by omega)
  have hdb : degL p b ≤ 2 * q.n := le_trans (degL_le _ _) (by omega)
  have hra : rep a < q.n := U.rep_lt a ha
  have hrb : rep b < q.n := U.rep_lt b hb
  have hpa : pa (rep a) = 0 := (U.root _ hra).2 (U.rep_rep a ha)
  have hpb : pa (rep b) = 0 := (U.root _ hrb).2 (U.rep_rep b hb)
  have hsum := (uf_card_two U hra hrb hpa hpb hne).1
  refine r_seq (union_spec (pa := pa) (sz := sz) (ra := rep a) (rb := rep b)
    (fun x hx => (mem x hx).1) (fun x hx => (mem x hx).2.1) h8 h9 h3 h55 h56 hra hrb hne hsum hPA
    (by omega) (by omega) (fun t σ1 x y ht hxy hs m1 m2 fr => ?_))
  have c58 : σ1 58 = (degL p a : ℤ) := (fr 58 (by omega) (by omega)).trans h58
  have c57 : σ1 57 = ((q.DG + a : ℕ) : ℤ) := (fr 57 (by omega) (by omega)).trans h57
  have c59 : σ1 59 = ((q.DG + b : ℕ) : ℤ) := (fr 59 (by omega) (by omega)).trans h59
  have c61 : σ1 61 = (degL p b : ℤ) := (fr 61 (by omega) (by omega)).trans h61
  have c3 : σ1 3 = ((1 : ℕ) : ℤ) := (fr 3 (by omega) (by omega)).trans h3
  refine r_seq (r_addN (degL p a) 1 c58 c3 (by omega) ?_)
  refine r_seq (r_storeN (q.DG + a) ((degL p a + 1 : ℕ) : ℤ) ?_ (by simp) ?_)
  · rw [update_of_ne (by omega)]; exact c57
  refine r_seq (r_addN (degL p b) 1 ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne]; exact c61
  · simp (disch := omega) only [update_of_ne]; exact c3
  refine r_storeN (q.DG + b) ((degL p b + 1 : ℕ) : ℤ) ?_ (by simp) ?_
  · simp (disch := omega) only [update_of_ne]; exact c59
  refine hQ _ _ (by omega) ?_ ?_
  · refine ⟨_, _, _, uf_union U ha hb hne hxy hs, fun z hz => ⟨?_, ?_, ?_⟩⟩
    · simp (disch := omega) only [update_of_ne]
      rw [m1 z hz]
    · simp (disch := omega) only [update_of_ne]
      rw [m2 z hz]
    · rw [degL_snoc]
      by_cases eb : z = b
      · subst eb
        rw [update_self, if_neg hab, if_pos rfl]
      rw [update_of_ne (by omega), update_of_ne (by omega)]
      by_cases ea : z = a
      · subst ea
        rw [update_self, if_pos rfl, if_neg (Ne.symm eb)]
      rw [update_of_ne (by omega), update_of_ne (by omega), fr _ (by omega) (by omega),
        if_neg (Ne.symm ea), if_neg (Ne.symm eb)]
      simpa using (mem z hz).2.2
  · intro z h1 h2
    simp (disch := omega) only [update_of_ne]
    exact fr z (by omega) (by omega)

/-- The degree test and the update, once the roots are known to differ. -/
lemma degTest_spec {Vo k a b : ℕ} {q : Par} {σ τ : Regs} {p : List (ℕ × ℕ)} {pa sz rep : ℕ → ℕ}
    {u v : ℤ} {Q : ℕ → Regs → Prop} (U : UF q.n p pa sz rep)
    (mem : ∀ v < q.n, τ (q.PA + v) = pa v ∧ τ (q.SZ + v) = sz v ∧ τ (q.DG + v) = degL p v)
    (ha : a < q.n) (hb : b < q.n) (hne : rep a ≠ rep b) (hpn : p.length ≤ q.n)
    (h8 : τ 8 = q.PA) (h9 : τ 9 = q.SZ) (h10 : τ 10 = q.DG) (h3 : τ 3 = ((1 : ℕ) : ℤ))
    (h20 : τ 20 = k) (h22 : τ 22 = 1) (h50 : τ 50 = a) (h51 : τ 51 = b)
    (h55 : τ 55 = rep a) (h56 : τ 56 = rep b)
    (hu : u = a) (hv : v = b) (hp : Good q.n q.E k p) (hadj : Adj q.E a b)
    (hfr : ∀ z, (z < 50 ∨ 71 ≤ z) → τ z = σ z)
    (hPA : 128 ≤ q.PA) (hVo : q.DG + 3 * q.n + 2 ≤ Vo)
    (hQ : ∀ t σ', t ≤ 30 → EdgeOut q k p u v σ σ' → Q t σ') :
    Runs Vo degTest τ Q := by
  have L := lay q
  have hab : a ≠ b := fun e => hne (by rw [e])
  have hda : degL p a ≤ 2 * q.n := le_trans (degL_le _ _) (by omega)
  have hdb : degL p b ≤ 2 * q.n := le_trans (degL_le _ _) (by omega)
  refine r_seq (r_addN q.DG a h10 h50 (by omega) ?_)
  refine r_seq (r_loadN (q.DG + a) (degL p a : ℤ) (by simp) ?_ ?_)
  · rw [update_of_ne (by omega)]; exact (mem a ha).2.2
  refine r_seq (r_addN q.DG b ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne]; exact h10
  · simp (disch := omega) only [update_of_ne]; exact h51
  refine r_seq (r_loadN (q.DG + b) (degL p b : ℤ) (by simp) ?_ ?_)
  · simp (disch := omega) only [update_of_ne]; exact (mem b hb).2.2
  obtain ⟨τ4, hτ4⟩ : ∃ τ4, τ4 = update (update (update (update τ 57 ((q.DG + a : ℕ) : ℤ)) 58
      (degL p a : ℤ)) 59 ((q.DG + b : ℕ) : ℤ)) 61 (degL p b : ℤ) := ⟨_, rfl⟩
  rw [← hτ4]
  have g4 : ∀ x, x < 57 ∨ 62 ≤ x → τ4 x = τ x := by
    intro x hx
    rw [hτ4]; simp (disch := omega) only [update_of_ne]
  have y57 : τ4 57 = ((q.DG + a : ℕ) : ℤ) := by
    rw [hτ4]; simp (disch := omega) only [update_of_ne, update_self]
  have y58 : τ4 58 = (degL p a : ℤ) := by
    rw [hτ4]; simp (disch := omega) only [update_of_ne, update_self]
  have y59 : τ4 59 = ((q.DG + b : ℕ) : ℤ) := by
    rw [hτ4]; simp (disch := omega) only [update_of_ne, update_self]
  have y61 : τ4 61 = (degL p b : ℤ) := by rw [hτ4, update_self]
  have y20 : τ4 20 = (k : ℤ) := (g4 20 (by omega)).trans h20
  have gfr4 : ∀ x, x ≠ 22 → (x < 50 ∨ 71 ≤ x) → (x < q.PA ∨ q.FC ≤ x) → τ4 x = σ x := by
    intro x _ h1 _
    rw [g4 x (by omega), hfr x h1]
  have no2 : ¬ (degL p a ≤ k ∧ degL p b ≤ k) →
      ¬ ∃ a' b' : ℕ, u = a' ∧ v = b' ∧ Good q.n q.E k (p ++ [(a', b')]) := by
    rintro h ⟨a', b', ea', eb', hg⟩
    have e1 : a' = a := by omega
    have e2 : b' = b := by omega
    subst e1 e2
    have := (good_snoc_iff hp).1 hg
    exact h ⟨this.2.2.2.2.1, this.2.2.2.2.2⟩
  refine r_ifle (fun c6 => ?_) (fun c6 => fail_spec gfr4 (no2 fun h => c6 (by
    rw [y58, y20]; exact_mod_cast h.1)) (fun σ' h => hQ _ _ (by omega) h))
  rw [y58, y20] at c6
  have da : degL p a ≤ k := by exact_mod_cast c6
  refine r_ifle (fun c7 => ?_) (fun c7 => fail_spec gfr4 (no2 fun h => c7 (by
    rw [y61, y20]; exact_mod_cast h.2)) (fun σ' h => hQ _ _ (by omega) h))
  rw [y61, y20] at c7
  have db : degL p b ≤ k := by exact_mod_cast c7
  have hgood : Good q.n q.E k (p ++ [(a, b)]) :=
    (good_snoc_iff hp).2 ⟨ha, hb, hadj, fun h => hne ((U.conn a ha b hb).2 h), da, db⟩
  refine link_spec (a := a) (b := b) U (fun x hx => ?_) ha hb hne hpn
    ((g4 8 (by omega)).trans h8) ((g4 9 (by omega)).trans h9) ((g4 3 (by omega)).trans h3)
    ((g4 55 (by omega)).trans h55) ((g4 56 (by omega)).trans h56) y57 y58 y59 y61 hPA hVo
    (fun t σ' ht hU fr => ?_)
  · rw [g4 _ (by omega), g4 _ (by omega), g4 _ (by omega)]; exact mem x hx
  refine hQ _ _ (by omega) ⟨fun z h22' h1 h2 => ?_, Or.inl ⟨?_, a, b, hu, hv, hgood, hU⟩⟩
  · rw [fr z (by omega) (by omega)]; exact gfr4 z h22' h1 h2
  · rw [fr 22 (by omega) (by omega), g4 22 (by omega)]; exact h22

set_option maxHeartbeats 2000000 in
lemma edge_spec {Vo k i0 : ℕ} {q : Par} {σ : Regs} {p : List (ℕ × ℕ)} {u v : ℤ}
    {Q : ℕ → Regs → Prop}
    (hq : Static q σ) (hB : 128 ≤ q.B) (hVin : 4 + 2 * q.m + 2 * q.n ≤ q.V)
    (hVo : q.BL + q.V + 2 ≤ Vo) (hnn : q.n * q.n ≤ Vo)
    (h20 : σ 20 = k) (h22 : σ 22 = 1) (hp : Good q.n q.E k p) (hpn : p.length ≤ q.n) (U : UMem q σ p)
    (h49 : σ 49 = i0) (hi0 : 128 ≤ i0) (hi1 : i0 + 1 ≤ Vo) (hu : σ i0 = u) (hv : σ (i0 + 1) = v)
    (huV : u.natAbs ≤ q.V) (hvV : v.natAbs ≤ q.V)
    (hQ : ∀ t σ', t ≤ 16 * Nat.size q.n + 100 → EdgeOut q k p u v σ σ' → Q t σ') :
    Runs Vo edgeStmt σ Q := by
  have L := lay q
  have h3 := hq.r3
  have h5 := hq.r5
  have h2 := hq.r2
  refine r_seq (r_loadN i0 u h49 hu ?_)
  refine r_seq (r_addN i0 1 ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne]; exact h49
  · simp (disch := omega) only [update_of_ne]; exact h3
  refine r_seq (r_loadN (i0 + 1) v (by simp) ?_ ?_)
  · simp (disch := omega) only [update_of_ne]; exact hv
  set τ := update (update (update σ 50 u) 51 ((i0 + 1 : ℕ) : ℤ)) 51 v with hτ
  have g : ∀ a, a ≠ 50 → a ≠ 51 → τ a = σ a := by
    intro a h1 h2'
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have t50 : τ 50 = u := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t51 : τ 51 = v := by rw [hτ, update_self]
  have gfr : ∀ a, a ≠ 22 → (a < 50 ∨ 71 ≤ a) → (a < q.PA ∨ q.FC ≤ a) → τ a = σ a :=
    fun a _ h1 _ => g a (by omega) (by omega)
  have bad : ∀ (x : ℕ) (hx : ¬ (0 ≤ u ∧ 0 ≤ v ∧ u + 1 ≤ q.n ∧ v + 1 ≤ q.n)),
      ¬ ∃ a b : ℕ, u = a ∧ v = b ∧ Good q.n q.E k (p ++ [(a, b)]) := by
    rintro _ hx ⟨a, b, ea, eb, hg⟩
    have := (good_snoc_iff hp).1 hg
    exact hx (by omega)
  have F : ∀ (τ' : Regs), (∀ a, a ≠ 52 → τ' a = τ a) →
      ¬ (0 ≤ u ∧ 0 ≤ v ∧ u + 1 ≤ q.n ∧ v + 1 ≤ q.n) → ∀ Q' : ℕ → Regs → Prop,
      (∀ σ', EdgeOut q k p u v σ σ' → Q' 1 σ') → Runs Vo fail τ' Q' := by
    intro τ' hτ' hx Q' hQ'
    refine fail_spec (fun a h22 h1 h2' => ?_) (bad 0 hx) hQ'
    rw [hτ' a (by omega)]; exact gfr a h22 h1 h2'
  have t5 : τ 5 = ((0 : ℕ) : ℤ) := (g 5 (by omega) (by omega)).trans h5
  refine r_ifle (fun c1 => ?_) (fun c1 => F τ (fun _ _ => rfl)
    (by rw [t5, t50] at c1; omega) _ (fun σ' h => hQ _ _ (by omega) h))
  rw [t5, t50] at c1
  refine r_ifle (fun c2 => ?_) (fun c2 => F τ (fun _ _ => rfl)
    (by rw [t5, t51] at c2; omega) _ (fun σ' h => hQ _ _ (by omega) h))
  rw [t5, t51] at c2
  obtain ⟨a, ea⟩ : ∃ a : ℕ, u = a := ⟨u.toNat, by omega⟩
  obtain ⟨b, eb⟩ : ∃ b : ℕ, v = b := ⟨v.toNat, by omega⟩
  have haV : a ≤ q.V := by omega
  have hbV : b ≤ q.V := by omega
  refine r_seq (r_addN a 1 (t50.trans ea) ((g 3 (by omega) (by omega)).trans h3) (by omega) ?_)
  refine r_ifle (fun c3 => ?_) (fun c3 => F _ (fun x hx => update_of_ne hx _ _)
    (by simp (disch := omega) only [update_of_ne, update_self] at c3
        rw [g 2 (by omega) (by omega), h2] at c3; omega) _
    (fun σ' h => hQ _ _ (by omega) h))
  simp (disch := omega) only [update_of_ne, update_self] at c3
  rw [g 2 (by omega) (by omega), h2] at c3
  have han : a < q.n := by omega
  refine r_seq (r_addN b 1 ?_ ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne]; exact t51.trans eb
  · simp (disch := omega) only [update_of_ne]; exact (g 3 (by omega) (by omega)).trans h3
  refine r_ifle (fun c4 => ?_) (fun c4 => F _ (fun x hx => by
      simp (disch := omega) only [update_of_ne])
    (by simp (disch := omega) only [update_of_ne, update_self] at c4
        rw [g 2 (by omega) (by omega), h2] at c4; omega) _
    (fun σ' h => hQ _ _ (by omega) h))
  simp (disch := omega) only [update_of_ne, update_self] at c4
  rw [g 2 (by omega) (by omega), h2] at c4
  have hbn : b < q.n := by omega
  simp only [update_idem]
  set τ1 := update τ 52 ((b + 1 : ℕ) : ℤ) with hτ1
  have g1 : ∀ x, x ≠ 50 → x ≠ 51 → x ≠ 52 → τ1 x = σ x := by
    intro x h1 h2' h3'
    rw [hτ1, update_of_ne h3']; exact g x h1 h2'
  have s50 : τ1 50 = a := by rw [hτ1, update_of_ne (by omega)]; exact t50.trans ea
  have s51 : τ1 51 = b := by rw [hτ1, update_of_ne (by omega)]; exact t51.trans eb
  -- adjacency test
  have hidx : a * q.n + b < q.n * q.n := by
    calc a * q.n + b < a * q.n + q.n := by omega
      _ = (a + 1) * q.n := by ring
      _ ≤ q.n * q.n := Nat.mul_le_mul_right _ han
  refine r_seq (r_mul (by rw [s50, g1 2 (by omega) (by omega) (by omega), h2]
                          simp only [Int.natAbs_mul, Int.natAbs_natCast]; omega) ?_)
  rw [s50, g1 2 (by omega) (by omega) (by omega), h2, ← Nat.cast_mul]
  refine r_seq (r_addN (a * q.n) b (by simp) ?_ (by omega) ?_)
  · simp (disch := omega) only [update_of_ne]; exact s51
  refine r_seq (r_addN q.HA (a * q.n + b) ?_ (by simp) (by omega) ?_)
  · simp (disch := omega) only [update_of_ne]
    exact (g1 7 (by omega) (by omega) (by omega)).trans hq.r7
  obtain ⟨w, hw⟩ : ∃ w, w = σ (q.HA + (a * q.n + b)) := ⟨_, rfl⟩
  refine r_seq (r_loadN (q.HA + (a * q.n + b)) w (by simp) ?_ ?_)
  · simp (disch := omega) only [update_of_ne]
    rw [g1 _ (by omega) (by omega) (by omega), hw]
  simp only [update_idem]
  set τ2 := update (update τ1 53 ((q.HA + (a * q.n + b) : ℕ) : ℤ)) 54 w with hτ2
  have g2 : ∀ x, x < 50 ∨ 55 ≤ x → τ2 x = σ x := by
    intro x hx
    rw [hτ2]; simp (disch := omega) only [update_of_ne]
    exact g1 x (by omega) (by omega) (by omega)
  have u50 : τ2 50 = a := by rw [hτ2]; simp (disch := omega) only [update_of_ne]; exact s50
  have u51 : τ2 51 = b := by rw [hτ2]; simp (disch := omega) only [update_of_ne]; exact s51
  have u54 : τ2 54 = w := by rw [hτ2, update_self]
  have good_iff : Good q.n q.E k (p ++ [(a, b)]) ↔
      Adj q.E a b ∧ ¬ Conn p a b ∧ degL p a ≤ k ∧ degL p b ≤ k := by
    rw [good_snoc_iff hp]; simp [han, hbn]
  have nogood : ¬ (Adj q.E a b ∧ ¬ Conn p a b ∧ degL p a ≤ k ∧ degL p b ≤ k) →
      ¬ ∃ a' b' : ℕ, u = a' ∧ v = b' ∧ Good q.n q.E k (p ++ [(a', b')]) := by
    rintro h ⟨a', b', ea', eb', hg⟩
    have e1 : a' = a := by omega
    have e2 : b' = b := by omega
    subst e1 e2
    exact h (good_iff.1 hg)
  refine r_ifle (fun c5 => ?_) (fun c5 => ?_)
  swap
  · refine fail_spec (fun x _ h1 _ => g2 x (by omega)) (nogood fun h => c5 ?_)
      (fun σ' h => hQ _ _ (by omega) h)
    rw [g2 3 (by omega), h3, u54, hw, hq.mat1 a han b hbn h.1]
    norm_num
  have hadj : Adj q.E a b := by
    by_contra h
    rw [g2 3 (by omega), h3, u54, hw, hq.mat0 a han b hbn h] at c5
    norm_num at c5
  -- the two roots
  obtain ⟨pa, sz, rep, hU, hmem⟩ := U
  have hPA : 128 ≤ q.PA := by omega
  have hPAV : q.PA + q.n + 1 ≤ Vo := by omega
  refine r_seq (r_copy ?_)
  rw [u50]
  refine r_seq (find_spec (x := a) hU (fun x hx => ?_) ?_ ?_ ?_ hPA hPAV (by simp) han
    (fun t1 σ1 ht1 f1 fr1 => ?_))
  · simp (disch := omega) only [update_of_ne]; rw [g2 _ (by omega)]; exact (hmem x hx).1
  · simp (disch := omega) only [update_of_ne]; rw [g2 _ (by omega)]; exact hq.r8
  · simp (disch := omega) only [update_of_ne]; rw [g2 _ (by omega)]; exact h3
  · simp (disch := omega) only [update_of_ne]; rw [g2 _ (by omega)]; exact h5
  have k1 : ∀ x, x ≠ 60 → x ≠ 69 → x ≠ 70 → σ1 x = τ2 x := by
    intro x e1 e2 e3
    rw [fr1 x e1 e2 e3, update_of_ne e1]
  refine r_seq (r_copy ?_)
  rw [f1]
  refine r_seq (r_copy ?_)
  have e51 : (update σ1 55 (rep a : ℤ)) 51 = b := by
    simp (disch := omega) only [update_of_ne]
    rw [k1 _ (by omega) (by omega) (by omega)]; exact u51
  rw [e51]
  refine r_seq (find_spec (x := b) hU (fun x hx => ?_) ?_ ?_ ?_ hPA hPAV (by simp) hbn
    (fun t2 σ2 ht2 f2 fr2 => ?_))
  · simp (disch := omega) only [update_of_ne]
    rw [k1 _ (by omega) (by omega) (by omega), g2 _ (by omega)]; exact (hmem x hx).1
  · simp (disch := omega) only [update_of_ne]
    rw [k1 _ (by omega) (by omega) (by omega), g2 _ (by omega)]; exact hq.r8
  · simp (disch := omega) only [update_of_ne]
    rw [k1 _ (by omega) (by omega) (by omega), g2 _ (by omega)]; exact h3
  · simp (disch := omega) only [update_of_ne]
    rw [k1 _ (by omega) (by omega) (by omega), g2 _ (by omega)]; exact h5
  refine r_seq (r_copy ?_)
  rw [f2]
  set τ3 := update σ2 56 (rep b : ℤ) with hτ3
  have g3 : ∀ x, x < 50 ∨ 71 ≤ x → τ3 x = σ x := by
    intro x hx
    rw [hτ3, update_of_ne (by omega), fr2 x (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne]
    rw [k1 x (by omega) (by omega) (by omega), g2 x (by omega)]
  have w55 : τ3 55 = (rep a : ℤ) := by
    rw [hτ3, update_of_ne (by omega), fr2 55 (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne, update_self]
  have w56 : τ3 56 = (rep b : ℤ) := by rw [hτ3, update_self]
  have w50 : τ3 50 = a := by
    rw [hτ3, update_of_ne (by omega), fr2 50 (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne]
    rw [k1 50 (by omega) (by omega) (by omega)]; exact u50
  have w51 : τ3 51 = b := by
    rw [hτ3, update_of_ne (by omega), fr2 51 (by omega) (by omega) (by omega)]
    simp (disch := omega) only [update_of_ne]
    rw [k1 51 (by omega) (by omega) (by omega)]; exact u51
  have conn_iff : rep a = rep b ↔ Conn p a b := hU.conn a han b hbn
  -- compare the roots
  have m3 : ∀ x < q.n, τ3 (q.PA + x) = pa x ∧ τ3 (q.SZ + x) = sz x ∧ τ3 (q.DG + x) = degL p x := by
    intro x hx
    rw [g3 _ (by omega), g3 _ (by omega), g3 _ (by omega)]
    exact hmem x hx
  have next : rep a ≠ rep b → ∀ Q' : ℕ → Regs → Prop,
      (∀ t σ', t ≤ 30 → EdgeOut q k p u v σ σ' → Q' t σ') → Runs Vo degTest τ3 Q' := by
    intro hne Q' hQ'
    exact degTest_spec (k := k) (a := a) (b := b) (σ := σ) (u := u) (v := v) hU m3 han hbn hne hpn
      ((g3 8 (by omega)).trans hq.r8) ((g3 9 (by omega)).trans hq.r9)
      ((g3 10 (by omega)).trans hq.r10) ((g3 3 (by omega)).trans h3) ((g3 20 (by omega)).trans h20)
      ((g3 22 (by omega)).trans h22) w50 w51 w55 w56 ea eb hp hadj g3 hPA (by omega) hQ'
  refine r_ifle (fun c6 => ?_) (fun c6 => ?_)
  · rw [w55, w56] at c6
    refine r_ifle (fun c7 => ?_) (fun c7 => ?_)
    · rw [w55, w56] at c7
      have e : rep a = rep b := by omega
      refine fail_spec (fun x _ h1 _ => g3 x h1) (nogood fun h => h.2.1 (conn_iff.1 e))
        (fun σ' h => hQ _ _ (by omega) h)
    · rw [w55, w56] at c7
      have e : rep a ≠ rep b := fun e => c7 (by rw [e])
      exact next e _ (fun t σ' ht h => hQ _ _ (by omega) h)
  · rw [w55, w56] at c6
    have e : rep a ≠ rep b := fun e => c6 (by rw [e])
    exact next e _ (fun t σ' ht h => hQ _ _ (by omega) h)

lemma reset_spec {Vo : ℕ} {q : Par} {σ : Regs} {Q : ℕ → Regs → Prop} (hq : Static q σ)
    (hB : 128 ≤ q.B) (hVo : q.BL + 1 ≤ Vo)
    (hQ : ∀ t σ', t ≤ 10 * q.n + 3 → UMem q σ' [] →
      (∀ a, a ≠ 47 → a ≠ 48 → (a < q.PA ∨ q.FC ≤ a) → σ' a = σ a) → Q t σ') :
    Runs Vo reset σ Q := by
  have L := lay q
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_count (N := q.n) (c := 7)
    (fun i τ => (∀ v < i, τ (q.PA + v) = 0 ∧ τ (q.SZ + v) = 1 ∧ τ (q.DG + v) = 0) ∧
      ∀ a, a ≠ 47 → a ≠ 48 → (a < q.PA ∨ q.FC ≤ a) → τ a = σ a) ?_ ?_ ?_ ?_ ?_
  · exact ⟨fun v hv => by omega, fun a h _ _ => update_of_ne h _ _⟩
  · simp
  · rw [update_of_ne (by omega)]; exact hq.r2
  · rintro i hi τ ⟨hI, hfr⟩ h47 h2
    have g : ∀ a, a < 47 → τ a = σ a := fun a ha => hfr a (by omega) (by omega) (by omega)
    have e8 : τ 8 = (q.PA : ℤ) := (g 8 (by omega)).trans hq.r8
    have e9 : τ 9 = (q.SZ : ℤ) := (g 9 (by omega)).trans hq.r9
    have e10 : τ 10 = (q.DG : ℤ) := (g 10 (by omega)).trans hq.r10
    have e3 : τ 3 = ((1 : ℕ) : ℤ) := (g 3 (by omega)).trans hq.r3
    have e5 : τ 5 = ((0 : ℕ) : ℤ) := (g 5 (by omega)).trans hq.r5
    refine r_seq (r_addN q.PA i e8 h47 (by omega) ?_)
    refine r_seq (r_storeN (q.PA + i) ((0 : ℕ) : ℤ) (by simp) ?_ ?_)
    · rw [update_of_ne (by omega)]; exact e5
    refine r_seq (r_addN q.SZ i ?_ ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact e9
    · simp (disch := omega) only [update_of_ne]; exact h47
    refine r_seq (r_storeN (q.SZ + i) ((1 : ℕ) : ℤ) (by simp) ?_ ?_)
    · simp (disch := omega) only [update_of_ne]; exact e3
    refine r_seq (r_addN q.DG i ?_ ?_ (by omega) ?_)
    · simp (disch := omega) only [update_of_ne]; exact e10
    · simp (disch := omega) only [update_of_ne]; exact h47
    refine r_seq (r_storeN (q.DG + i) ((0 : ℕ) : ℤ) (by simp) ?_ ?_)
    · simp (disch := omega) only [update_of_ne]; exact e5
    refine r_addN i 1 ?_ ?_ (by omega) ?_
    · simp (disch := omega) only [update_of_ne]; exact h47
    · simp (disch := omega) only [update_of_ne]; exact e3
    refine ⟨by omega, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro v hv
      by_cases e : v = i
      · subst e
        refine ⟨?_, ?_, ?_⟩
        all_goals simp (disch := omega) only [update_of_ne, update_self, Nat.cast_zero,
          Nat.cast_one]
      · have := hI v (by omega)
        refine ⟨?_, ?_, ?_⟩
        all_goals simp (disch := omega) only [update_of_ne]
        exacts [this.1, this.2.1, this.2.2]
    · intro a h1 h2' h3'
      simp (disch := omega) only [update_of_ne]
      exact hfr a h1 h2' h3'
    · simp
    · simp (disch := omega) only [update_of_ne]; exact h2
  · rintro t τ ht ⟨hI, hfr⟩ _ _
    refine hQ _ _ (by omega) ⟨_, _, _, uf_nil q.n, fun v hv => ?_⟩ hfr
    have := hI v hv
    simpa [degL_nil] using this

/-- The result of the edge loop. -/
def Edges (q : Par) (k b N : ℕ) (σ σ' : Regs) (i : ℕ) : Prop :=
  (σ' 22 = 1 ∧ ∃ p : List (ℕ × ℕ), p.length = i ∧ Good q.n q.E k p ∧ EMem σ (b + 1) p ∧
      UMem q σ' p) ∨
  (σ' 22 = 0 ∧ ¬ ∃ F' : List (ℕ × ℕ), Good q.n q.E k F' ∧ F'.length = N ∧ EMem σ (b + 1) F')

lemma umem_congr {q : Par} {σ σ' : Regs} {p : List (ℕ × ℕ)} (h : UMem q σ p)
    (e : ∀ a, q.PA ≤ a → a < q.FC → σ' a = σ a) : UMem q σ' p := by
  have L := lay q
  obtain ⟨pa, sz, rep, hU, hm⟩ := h
  refine ⟨pa, sz, rep, hU, fun v hv => ?_⟩
  rw [e _ (by omega) (by omega), e _ (by omega) (by omega), e _ (by omega) (by omega)]
  exact hm v hv

set_option maxHeartbeats 2000000 in
lemma edges_spec {Vo k b N : ℕ} {q : Par} {σ : Regs} {Q : ℕ → Regs → Prop}
    (hq : Static q σ) (hB : 128 ≤ q.B) (hVin : 4 + 2 * q.m + 2 * q.n ≤ q.V)
    (hb : q.BL ≤ b) (hVo : b + q.V + 4 ≤ Vo) (hnn : q.n * q.n ≤ Vo)
    (h20 : σ 20 = k) (h22 : σ 22 = 1) (h23 : σ 23 = b) (h41 : σ 41 = ((2 : ℕ) : ℤ)) (h42 : σ 42 = N) (hN : N ≤ q.n)
    (U : UMem q σ [])
    (hcells : ∀ j < 2 * N, (σ (b + 1 + j)).natAbs ≤ q.V)
    (hQ : ∀ t σ', t ≤ N * (16 * Nat.size q.n + 120) + 10 → Edges q k b N σ σ' N →
      (∀ a, a ≠ 22 → a ≠ 47 → a ≠ 49 → (a < 50 ∨ 71 ≤ a) → (a < q.PA ∨ q.FC ≤ a) → σ' a = σ a) →
      Q t σ') :
    Runs Vo edgesLoop σ Q := by
  have L := lay q
  refine r_seq (r_const (show (0:ℤ).natAbs ≤ Vo by simp) ?_)
  refine r_seq (r_addN b 1 ?_ ?_ (by omega) ?_)
  · rw [update_of_ne (by omega)]; exact h23
  · rw [update_of_ne (by omega)]; exact hq.r3
  refine r_count (N := N) (c := 16 * Nat.size q.n + 112)
    (fun i τ => τ 49 = ((b + 1 + 2 * i : ℕ) : ℤ) ∧ Edges q k b N σ τ i ∧
      ∀ a, a ≠ 22 → a ≠ 47 → a ≠ 49 → (a < 50 ∨ 71 ≤ a) → (a < q.PA ∨ q.FC ≤ a) → τ a = σ a)
    ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, Or.inl ⟨?_, [], rfl, good_nil _ _ _, emem_nil _ _, ?_⟩, ?_⟩
    · simp (disch := omega) only [update_of_ne]; exact h22
    · exact umem_congr U (fun a h1 h2 => by simp (disch := omega) only [update_of_ne])
    · intro a _ h2 h3 _ _
      simp (disch := omega) only [update_of_ne]
  · simp
  · simp (disch := omega) only [update_of_ne]; exact h42
  · rintro i hi τ ⟨h49, hE, hfr⟩ h47 h42'
    have g : ∀ a, a < 47 → a ≠ 22 → τ a = σ a := fun a h1 h2 =>
      hfr a h2 (by omega) (by omega) (by omega) (by omega)
    have hqτ : Static q τ := static_congr hq (fun a ha => by
      unfold IsStatic at ha
      exact hfr a (by omega) (by omega) (by omega) (by omega) (by omega))
    have hcell : ∀ j < 2 * N, τ (b + 1 + j) = σ (b + 1 + j) := fun j _ =>
      hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have e3 : τ 3 = ((1 : ℕ) : ℤ) := hqτ.r3
    -- the increments
    have step : ∀ (τ1 : Regs) (t1 : ℕ), t1 ≤ 16 * Nat.size q.n + 102 →
        Edges q k b N σ τ1 (i + 1) →
        (∀ a, a ≠ 22 → (a < 50 ∨ 71 ≤ a) → (a < q.PA ∨ q.FC ≤ a) → τ1 a = τ a) →
        Runs Vo (.seq (.add 49 49 41) (.add 47 47 3)) τ1 (fun t σ' =>
          t1 + t ≤ 16 * Nat.size q.n + 112 ∧
          (σ' 49 = ((b + 1 + 2 * (i + 1) : ℕ) : ℤ) ∧ Edges q k b N σ σ' (i + 1) ∧
            ∀ a, a ≠ 22 → a ≠ 47 → a ≠ 49 → (a < 50 ∨ 71 ≤ a) → (a < q.PA ∨ q.FC ≤ a) →
              σ' a = σ a) ∧ σ' 47 = ((i + 1 : ℕ) : ℤ) ∧ σ' 42 = (N : ℤ)) := by
      intro τ1 t1 ht1 hE1 fr1
      have x49 : τ1 49 = ((b + 1 + 2 * i : ℕ) : ℤ) :=
        (fr1 49 (by omega) (by omega) (by omega)).trans h49
      have x47 : τ1 47 = (i : ℤ) := (fr1 47 (by omega) (by omega) (by omega)).trans h47
      have x3 : τ1 3 = ((1 : ℕ) : ℤ) := (fr1 3 (by omega) (by omega) (by omega)).trans e3
      have x42 : τ1 42 = (N : ℤ) := (fr1 42 (by omega) (by omega) (by omega)).trans h42'
      have x41 : τ1 41 = ((2 : ℕ) : ℤ) :=
        (fr1 41 (by omega) (by omega) (by omega)).trans ((g 41 (by omega) (by omega)).trans h41)
      refine r_seq (r_addN (b + 1 + 2 * i) 2 x49 x41 (by omega) ?_)
      refine r_addN i 1 ?_ ?_ (by omega) ?_
      · rw [update_of_ne (by omega)]; exact x47
      · rw [update_of_ne (by omega)]; exact x3
      refine ⟨by omega, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simp (disch := omega) only [update_of_ne, update_self]
        congr 1
      · rcases hE1 with ⟨h1, p, hp1, hp2, hp3, hp4⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨?_, p, hp1, hp2, hp3, umem_congr hp4 (fun a h1' h2' => ?_)⟩
          · simp (disch := omega) only [update_of_ne]; exact h1
          · simp (disch := omega) only [update_of_ne]
        · refine Or.inr ⟨?_, h2⟩
          simp (disch := omega) only [update_of_ne]; exact h1
      · intro a h1 h2 h3 h4 h5
        simp (disch := omega) only [update_of_ne]
        rw [fr1 a h1 h4 h5]; exact hfr a h1 h2 h3 h4 h5
      · simp
      · simp (disch := omega) only [update_of_ne]; exact x42
    have e5 : τ 5 = ((0 : ℕ) : ℤ) := hqτ.r5
    rcases hE with ⟨h1, p, hp1, hp2, hp3, hp4⟩ | ⟨h1, h2⟩
    swap
    · refine r_seq (r_ifle (fun _ => ?_) (fun c => absurd (by rw [h1, e5]; simp) c))
      refine r_skip (r_mono (step τ 1 (by omega) (Or.inr ⟨h1, h2⟩) (fun _ _ _ _ => rfl)) ?_)
      rintro t σ' h
      exact ⟨by omega, h.2⟩
    · refine r_seq (r_ifle (fun c => absurd c (by rw [h1, e5]; simp)) (fun _ => ?_))
      have hc0 : 2 * i < 2 * N := by omega
      have hc1 : 2 * i + 1 < 2 * N := by omega
      have ec0 := hcell _ hc0
      have ec1 := hcell _ hc1
      refine edge_spec (k := k) (i0 := b + 1 + 2 * i) (p := p) (u := σ (b + 1 + 2 * i))
        (v := σ (b + 1 + (2 * i + 1))) hqτ hB hVin (by omega) hnn
        ((g 20 (by omega) (by omega)).trans h20) h1 hp2 (by omega) hp4 h49 (by omega) (by omega)
        ec0 (by rw [← ec1]; congr 1) (hcells _ hc0) (hcells _ hc1) (fun t1 σ1 ht1 hout => ?_)
      obtain ⟨fr1, hres⟩ := hout
      refine r_mono (step σ1 (t1 + 2) (by omega) ?_ fr1) (fun t σ' h => ⟨by omega, h.2⟩)
      rcases hres with ⟨h1', x, y, hx, hy, hg, hU⟩ | ⟨h1', hno⟩
      · refine Or.inl ⟨h1', p ++ [(x, y)], by simp [hp1], hg, ?_, hU⟩
        exact emem_snoc hp3 (hp1 ▸ hx) (hp1 ▸ hy)
      · refine Or.inr ⟨h1', fun ⟨F', hF1, hF2, hF3⟩ => hno ?_⟩
        have hiF : i < F'.length := by omega
        have htake := emem_take hF3 hp3 (by omega)
        have eg := emem_get hF3 i hiF
        refine ⟨F'[i].1, F'[i].2, eg.1, eg.2, ?_⟩
        have hpre : F'.take (i + 1) ++ F'.drop (i + 1) = p ++ [(F'[i].1, F'[i].2)] ++ F'.drop (i + 1) := by
          have et : F'.take i = p := by rw [← hp1, ← htake]
          rw [List.take_succ_eq_append_getElem hiF, et]
        rw [List.take_append_drop] at hpre
        exact good_prefix (hpre ▸ hF1)
  · rintro t τ ht ⟨h49, hE, hfr⟩ _ _
    refine hQ _ _ ?_ hE hfr
    have : N * (16 * Nat.size q.n + 112 + 2) ≤ N * (16 * Nat.size q.n + 120) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

set_option maxHeartbeats 2000000 in
theorem chk_check_spec {Vo k b : ℕ} {q : Par} {σ : Regs} {F : List (ℕ × ℕ)} {s : ℕ → ℤ}
    {Q : ℕ → Regs → Prop}
    (hq : Static q σ) (hB : 128 ≤ q.B) (hVin : 4 + 2 * q.m + 2 * q.n ≤ q.V)
    (hb : q.BL ≤ b) (hVo : b + q.V + 4 ≤ Vo) (hbig : q.C * q.n * q.n + q.n * q.n + 100 ≤ Vo)
    (h20 : σ 20 = k) (h21 : σ 21 = F.length) (h22 : σ 22 = 1) (h23 : σ 23 = b)
    (h24 : σ 24 = (q.n - F.length : ℕ)) (hF : F.length + 2 ≤ q.n)
    (hs : ∀ j ≤ q.V, σ (b + j) = s j) (hsV : ∀ j, (s j).natAbs ≤ q.V)
    (hQ : ∀ t σ', t ≤ vcost q → Verified q k F s σ σ' →
      (∀ a, a ≠ 21 → a ≠ 22 → (a < 30 ∨ 100 ≤ a) → (a < q.PA ∨ q.BS ≤ a) → σ' a = σ a) →
      Q t σ') :
    Runs Vo check σ Q := by
  have L := lay q
  have h3 := hq.r3
  have h2 := hq.r2
  have s0 : σ b = s 0 := by simpa using hs 0 (Nat.zero_le _)
  have s0V := hsV 0
  obtain ⟨l, hl⟩ : ∃ l, l = s 0 := ⟨_, rfl⟩
  rw [← hl] at s0 s0V
  refine r_seq (r_loadN b l h23 s0 ?_)
  refine r_seq (r_constN 2 (by omega) ?_)
  have hdiv : (l / 2).natAbs ≤ Vo := by omega
  refine r_seq (r_div (by simp (disch := omega) only [update_of_ne, update_self]
                          exact hdiv) ?_)
  have ed : update (update σ 40 l) 41 ((2 : ℕ) : ℤ) 40 / update (update σ 40 l) 41 ((2 : ℕ) : ℤ) 41
      = l / 2 := by
    simp (disch := omega) only [update_of_ne, update_self, Nat.cast_ofNat]
  rw [ed]
  have e2 : (l / 2 * 2).natAbs ≤ Vo := by omega
  refine r_seq (r_mul (by simp (disch := omega) only [update_of_ne, update_self]
                          exact e2) ?_)
  have em : (update (update (update σ 40 l) 41 ((2 : ℕ) : ℤ)) 42 (l / 2)) 42 *
      (update (update (update σ 40 l) 41 ((2 : ℕ) : ℤ)) 42 (l / 2)) 41 = l / 2 * 2 := by
    simp (disch := omega) only [update_of_ne, update_self, Nat.cast_ofNat]
  rw [em]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update σ 40 l) 41 ((2 : ℕ) : ℤ)) 42 (l / 2)) 43
    (l / 2 * 2) := ⟨_, rfl⟩
  rw [← hτ]
  have g : ∀ a, a < 40 ∨ 44 ≤ a → τ a = σ a := by
    intro a ha
    rw [hτ]; simp (disch := omega) only [update_of_ne]
  have t40 : τ 40 = l := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t41 : τ 41 = ((2 : ℕ) : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t42 : τ 42 = l / 2 := by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t43 : τ 43 = l / 2 * 2 := by rw [hτ, update_self]
  -- failure
  have shows_len : ∀ F', Shows s F' → l = ((2 * F'.length : ℕ) : ℤ) := fun F' h => hl.trans h.1
  have bad : ∀ (τ' : Regs), (∀ a, a ≠ 22 → (a < 40 ∨ 47 ≤ a) → τ' a = σ a) →
      (¬ ∃ F', Good q.n q.E k F' ∧ Progress q F F' ∧ Shows s F') → ∀ Q' : ℕ → Regs → Prop,
      (∀ σ', Verified q k F s σ σ' →
        (∀ a, a ≠ 21 → a ≠ 22 → (a < 30 ∨ 100 ≤ a) → (a < q.PA ∨ q.BS ≤ a) → σ' a = σ a) →
        Q' 1 σ') → Runs Vo fail τ' Q' := by
    intro τ' hfr hno Q' hQ'
    refine r_const (show (0:ℤ).natAbs ≤ Vo by simp) (hQ' _ (Or.inr ⟨by simp, ?_, ?_, hno⟩) ?_)
    · rw [update_of_ne (by omega)]; exact hfr 21 (by omega) (by omega)
    · intro j hj
      rw [update_of_ne (by omega)]; exact hfr _ (by omega) (by omega)
    · intro a _ h2' h3' _
      rw [update_of_ne h2']; exact hfr a h2' (by omega)
  have hvc : 40 ≤ vcost q := by unfold vcost; omega
  have gτ : ∀ a, a ≠ 22 → (a < 40 ∨ 47 ≤ a) → τ a = σ a := fun a _ h => g a (by omega)
  refine r_ifle (fun c1 => ?_) (fun c1 => bad τ gτ (fun ⟨F', _, _, hS⟩ => c1 (by
      rw [t40, t43, shows_len F' hS]; omega)) _ (fun σ' hv hf => hQ _ _ (by omega) hv hf))
  rw [t40, t43] at c1
  have hle : l = l / 2 * 2 := by omega
  refine r_seq (r_addN F.length 1 ((g 21 (by omega)).trans h21) ((g 3 (by omega)).trans h3)
    (by omega) ?_)
  have g1 : ∀ a, a ≠ 22 → (a < 40 ∨ 47 ≤ a) → update τ 44 ((F.length + 1 : ℕ) : ℤ) a = σ a := by
    intro a _ h
    rw [update_of_ne (by omega)]; exact g a (by omega)
  have progbad : ∀ (P : Prop), (∀ F' : List (ℕ × ℕ), Progress q F F' → l = ((2 * F'.length : ℕ) : ℤ) → P) →
      ¬ P → ¬ ∃ F', Good q.n q.E k F' ∧ Progress q F F' ∧ Shows s F' :=
    fun P h hn ⟨F', _, hP, hS⟩ => hn (h F' hP (shows_len F' hS))
  refine r_ifle (fun c2 => ?_) (fun c2 => bad _ g1 (progbad _ (fun F' hP e => by
      have := hP.1
      show update τ 44 ((F.length + 1 : ℕ) : ℤ) 44 ≤ update τ 44 ((F.length + 1 : ℕ) : ℤ) 42
      rw [update_self, update_of_ne (by omega), t42, e]; omega) c2) _
    (fun σ' hv hf => hQ _ _ (by omega) hv hf))
  rw [update_self, update_of_ne (by omega), t42] at c2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, l / 2 = N := ⟨(l / 2).toNat, by omega⟩
  have hlN : l = ((2 * N : ℕ) : ℤ) := by omega
  have hNF : F.length + 1 ≤ N := by omega
  have hNV : 2 * N ≤ q.V := by omega
  refine r_seq (r_addN N 1 ?_ ?_ (by omega) ?_)
  · rw [update_of_ne (by omega), t42]; exact hN
  · rw [update_of_ne (by omega), g 3 (by omega)]; exact h3
  simp only [update_idem]
  have g2 : ∀ a, a ≠ 22 → (a < 40 ∨ 47 ≤ a) → update τ 44 ((N + 1 : ℕ) : ℤ) a = σ a := by
    intro a _ h
    rw [update_of_ne (by omega)]; exact g a (by omega)
  have sameN : ∀ F' : List (ℕ × ℕ), l = ((2 * F'.length : ℕ) : ℤ) → F'.length = N := by
    intro F' e; omega
  refine r_ifle (fun c3 => ?_) (fun c3 => bad _ g2 (progbad _ (fun F' hP e => by
      have := hP.2.1
      have := sameN F' e
      show update τ 44 ((N + 1 : ℕ) : ℤ) 44 ≤ update τ 44 ((N + 1 : ℕ) : ℤ) 2
      rw [update_self, update_of_ne (by omega), g 2 (by omega), h2]; omega) c3) _
    (fun σ' hv hf => hQ _ _ (by omega) hv hf))
  rw [update_self, update_of_ne (by omega), g 2 (by omega), h2] at c3
  have hNn : N + 1 ≤ q.n := by omega
  have hCn : q.C * q.n * (N - F.length) ≤ q.C * q.n * q.n := Nat.mul_le_mul_left _ (by omega)
  have hff : (q.n - F.length) * (q.n - F.length) ≤ q.n * q.n :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  refine r_seq (r_subN N F.length ?_ ?_ (by omega) (by omega) ?_)
  · rw [update_of_ne (by omega), t42]; exact hN
  · rw [update_of_ne (by omega), g 21 (by omega)]; exact h21
  refine r_seq (r_mul (by
    simp (disch := omega) only [update_of_ne, update_self]
    rw [g 16 (by omega), hq.r16, ← Nat.cast_mul, Int.natAbs_natCast]; omega) ?_)
  have em1 : ∀ w : ℤ, update (update τ 44 w) 45 ((N - F.length : ℕ) : ℤ) 16 *
      update (update τ 44 w) 45 ((N - F.length : ℕ) : ℤ) 45
      = ((q.C * q.n * (N - F.length) : ℕ) : ℤ) := by
    intro w
    simp (disch := omega) only [update_of_ne, update_self]
    rw [g 16 (by omega), hq.r16, ← Nat.cast_mul]
  rw [em1]
  simp only [update_idem]
  refine r_seq (r_mul (by
    simp (disch := omega) only [update_of_ne]
    rw [g 24 (by omega), h24, ← Nat.cast_mul, Int.natAbs_natCast]; omega) ?_)
  have em2 : ∀ w w' : ℤ, update (update τ 44 w) 45 w' 24 * update (update τ 44 w) 45 w' 24
      = (((q.n - F.length) * (q.n - F.length) : ℕ) : ℤ) := by
    intro w w'
    simp (disch := omega) only [update_of_ne]
    rw [g 24 (by omega), h24, ← Nat.cast_mul]
  rw [em2]
  obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update (update (update τ 44 ((N + 1 : ℕ) : ℤ)) 45
      ((q.C * q.n * (N - F.length) : ℕ) : ℤ)) 46
      (((q.n - F.length) * (q.n - F.length) : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ2]
  have g3 : ∀ a, a ≠ 22 → (a < 40 ∨ 47 ≤ a) → τ2 a = σ a := by
    intro a _ h
    rw [hτ2]; simp (disch := omega) only [update_of_ne]
    exact g a (by omega)
  have u45 : τ2 45 = ((q.C * q.n * (N - F.length) : ℕ) : ℤ) := by
    rw [hτ2]; simp (disch := omega) only [update_of_ne, update_self]
  have u46 : τ2 46 = (((q.n - F.length) * (q.n - F.length) : ℕ) : ℤ) := by rw [hτ2, update_self]
  have u41 : τ2 41 = ((2 : ℕ) : ℤ) := by
    rw [hτ2]; simp (disch := omega) only [update_of_ne]; exact t41
  have u42 : τ2 42 = N := by
    rw [hτ2]; simp (disch := omega) only [update_of_ne]; rw [t42]; exact hN
  have u43 : τ2 43 = ((2 * N : ℕ) : ℤ) := by
    rw [hτ2]; simp (disch := omega) only [update_of_ne]; rw [t43, ← hle]; exact hlN
  refine r_ifle (fun c4 => ?_) (fun c4 => bad _ g3 (progbad _ (fun F' hP e => by
      have := hP.2.2
      rw [sameN F' e] at this
      show τ2 46 ≤ τ2 45
      rw [u45, u46]; exact_mod_cast this) c4) _
    (fun σ' hv hf => hQ _ _ (by omega) hv hf))
  rw [u45, u46] at c4
  have hprog : (q.n - F.length) * (q.n - F.length) ≤ q.C * q.n * (N - F.length) := by
    exact_mod_cast c4
  -- check the edges
  have hq2 : Static q τ2 := static_congr hq (fun a ha => by
    unfold IsStatic at ha
    exact g3 a (by omega) (by omega))
  refine r_seq (reset_spec hq2 hB (by omega) (fun t1 σ1 ht1 U1 fr1 => ?_))
  have k1 : ∀ a, a ≠ 22 → (a < 40 ∨ 49 ≤ a) → (a < q.PA ∨ q.FC ≤ a) → σ1 a = σ a := by
    intro a h1 h2' h3'
    rw [fr1 a (by omega) (by omega) h3']; exact g3 a h1 (by omega)
  have hq1 : Static q σ1 := static_congr hq2 (fun a ha => by
    unfold IsStatic at ha
    exact fr1 a (by omega) (by omega) (by omega))
  have hcell1 : ∀ j, j < 2 * N → σ1 (b + 1 + j) = s (1 + j) := by
    intro j hj
    rw [k1 _ (by omega) (by omega) (by omega), Nat.add_assoc]; exact hs _ (by omega)
  have x41 : σ1 41 = ((2 : ℕ) : ℤ) := (fr1 41 (by omega) (by omega) (by omega)).trans u41
  have x42 : σ1 42 = N := (fr1 42 (by omega) (by omega) (by omega)).trans u42
  have x43 : σ1 43 = ((2 * N : ℕ) : ℤ) := (fr1 43 (by omega) (by omega) (by omega)).trans u43
  refine r_seq (edges_spec (k := k) (b := b) (N := N) hq1 hB hVin hb hVo (by omega)
    ((k1 20 (by omega) (by omega) (by omega)).trans h20)
    (by rw [fr1 22 (by omega) (by omega) (by omega), hτ2]
        simp (disch := omega) only [update_of_ne]; rw [g 22 (by omega)]; exact h22)
    ((k1 23 (by omega) (by omega) (by omega)).trans h23) x41 x42 (by omega) U1
    (fun j hj => by rw [hcell1 j hj]; exact hsV _) (fun t2 σ2 ht2 hE fr2 => ?_))
  have k2 : ∀ a, a ≠ 21 → a ≠ 22 → (a < 40 ∨ 100 ≤ a) → (a < q.PA ∨ q.FC ≤ a) → σ2 a = σ a := by
    intro a _ h1 h2' h3'
    rw [fr2 a h1 (by omega) (by omega) (by omega) h3']
    exact k1 a h1 (by omega) h3'
  have hcost : t1 + t2 ≤ q.n * (16 * Nat.size q.n + 130) + 13 := by
    have h1 : N * (16 * Nat.size q.n + 120) ≤ q.n * (16 * Nat.size q.n + 120) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2' : q.n * (16 * Nat.size q.n + 130)
        = q.n * (16 * Nat.size q.n + 120) + 10 * q.n := by ring
    omega
  have hvc2 : q.n * (16 * Nat.size q.n + 150) + 80
      = q.n * (16 * Nat.size q.n + 130) + 20 * q.n + 80 := by ring
  have e5 : σ2 5 = ((0 : ℕ) : ℤ) :=
    (k2 5 (by omega) (by omega) (by omega) (by omega)).trans hq.r5
  have sig1 : ∀ j < 2 * N, σ1 (b + 1 + j) = σ2 (b + 1 + j) := fun j _ =>
    (fr2 _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have FCsame : ∀ j < 2 * q.n, σ2 (q.FC + j) = σ (q.FC + j) := fun j hj =>
    k2 _ (by omega) (by omega) (by omega) (by omega)
  rcases hE with ⟨h22', p, hp1, hp2, hp3, _⟩ | ⟨h22', hno⟩
  swap
  · refine r_ifle (fun _ => r_skip (hQ _ _ (by unfold vcost; omega) (Or.inr ⟨h22', ?_, FCsame, ?_⟩)
      (fun a h1 h2' h3' h4 => k2 a h1 h2' (by omega) (by omega))))
      (fun c => absurd (by rw [h22', e5]; simp) c)
    · rw [fr2 21 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact k1 21 (by omega) (by omega) (by omega)
    · rintro ⟨F', hG, hP, hS⟩
      have hlen : F'.length = N := sameN F' (shows_len F' hS)
      refine hno ⟨F', hG, hlen, fun j hj => ?_⟩
      rw [hcell1 j (by omega), Nat.add_comm 1 j]; exact hS.2 j hj
  · refine r_ifle (fun c => absurd c (by rw [h22', e5]; simp)) (fun _ => ?_)
    have x2 : ∀ a, 40 ≤ a → a < 47 → σ2 a = σ1 a := fun a h1 h2' =>
      fr2 a (by omega) (by omega) (by omega) (by omega) (by omega)
    have y23 : σ2 23 = b :=
      (k2 23 (by omega) (by omega) (by omega) (by omega)).trans h23
    have y3 : σ2 3 = ((1 : ℕ) : ℤ) :=
      (k2 3 (by omega) (by omega) (by omega) (by omega)).trans h3
    have y11 : σ2 11 = (q.FC : ℤ) :=
      (k2 11 (by omega) (by omega) (by omega) (by omega)).trans hq.r11
    refine r_seq (r_addN b 1 y23 y3 (by omega) ?_)
    refine r_seq (copy_spec (S := b + 1) (D := q.FC) (N := 2 * N) (update_self _ _ _) ?_ ?_ ?_
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun t3 σ3 ht3 c3' f3 => ?_))
    · rw [update_of_ne (by omega)]; exact y11
    · rw [update_of_ne (by omega), x2 43 (by omega) (by omega)]; exact x43
    · rw [update_of_ne (by omega)]; exact y3
    have z42 : σ3 42 = N := by
      rw [f3 42 (by omega) (by omega) (by omega) (by omega), update_of_ne (by omega),
        x2 42 (by omega) (by omega)]; exact x42
    have z22 : σ3 22 = 1 := by
      rw [f3 22 (by omega) (by omega) (by omega) (by omega), update_of_ne (by omega)]; exact h22'
    refine r_copy ?_
    rw [z42]
    refine hQ _ _ (by unfold vcost; omega) (Or.inl ⟨?_, p, hp2, ?_, ?_, ?_⟩) ?_
    · rw [update_of_ne (by omega)]; exact z22
    · refine ⟨?_, ?_, ?_⟩
      · omega
      · omega
      · rw [hp1]; exact hprog
    · rw [update_self, hp1]
    · intro j hj
      rw [hp1] at hj
      rw [update_of_ne (by omega), c3' j hj, update_of_ne (by omega),
        ← sig1 j hj]
      exact hp3 j (by omega)
    · intro a h1 h2' h3' h4
      rw [update_of_ne h1, f3 a (by omega) (by omega) (by omega) (by omega),
        update_of_ne (by omega)]
      exact k2 a h1 h2' (by omega) (by omega)

end MinDegST.Driver
end

theorem solution : type_of% @MinDegST.Driver.chk_check_spec := @MinDegST.Driver.chk_check_spec

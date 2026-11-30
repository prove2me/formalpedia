-- Prove2me | Definitions.hex_04.hex_83.Def_PlanarHC_part1
-- name    : PlanarHC_part1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T08:51:25.866294+00:00
-- url     : https://prove2.me/theorems/0483e96c-5260-40a9-a7b9-f5736e501487
-- title:
--   Planar Hamiltonian cycle reduction, part 1 of 6
-- statement:
--   Part 1 of 6 of a self-contained, sorry-free formalization of the NP-hardness of Hamiltonian Cycle on planar graphs (Garey–Johnson–Tarjan 1976, Plesník 1979). This part contains XOR-instances (multigraph with exclusive arc pairs), the padded-CNF base instance and its tour/assignment correspondence, ladder realization, threading, subdivision, and the name universe of the construction.
--
--   The parts are compiled separately only to respect the per-file compilation time limit; part 6 proves the statement of `TermCycDich.planar_hamiltonian_np_hard`.
--
--   **Formalization Note** The declaration `PlanarHC_part1` is a marker; the content lives in the namespaces `PlanarHC`, `PlanarHC.PCNF`, `PlanarHC.Comp`, `PlanarHC.Parse`, `PlanarHC.Conv` and `PlanarHC.Final`.
-- source:
--   M. R. Garey, D. S. Johnson, R. E. Tarjan, The planar Hamiltonian circuit problem is NP-complete, SIAM J. Comput. 5(4) (1976) 704-714; J. Plesník, The NP-completeness of the Hamiltonian cycle problem in planar digraphs with degree bound two, Inform. Process. Lett. 8 (1979) 199-201; cited in Bentert-Cavallaro-Wiederrecht, A Dichotomy for Terminal Cyclability, arXiv:2611.06234, p.67.

import Mathlib

-- ===== Inst =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
open Classical

section Generic
variable {V : Type} [Fintype V] [DecidableEq V]
theorem closed_all (σ : Equiv.Perm V) (horb : ∀ v w, ∃ k : ℕ, (σ ^ k) v = w) (S : Set V)
    (hS : ∀ s ∈ S, σ s ∈ S) {s : V} (hs : s ∈ S) (t : V) : t ∈ S := by
  obtain ⟨k, rfl⟩ := horb s t
  induction k with
  | zero => simpa using hs
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hS _ ih

/-- **Ladder lemma.** The 8 ladder vertices `x₁..x₄, y₁..y₄` with external `u, v, w, z`:
arcs `u→x₁, x₄→v, w→y₄, y₁→z`, top `x₂→x₁, x₂→x₃, x₄→x₃`, bottom `y₁→y₂, y₃→y₂, y₃→y₄`,
rungs `x₁→y₁, y₂→x₂, x₃→y₃, y₄→x₄`. Any single-orbit successor permutation traverses the
ladder either along `u ⇝ v` (mode 1) or along `w ⇝ z` (mode 2). -/
theorem ladder (σ : Equiv.Perm V) (horb : ∀ v w, ∃ k : ℕ, (σ ^ k) v = w)
    (x1 x2 x3 x4 y1 y2 y3 y4 u v w z : V)
    (hu : u ∉ ({x1, x2, x3, x4, y1, y2, y3, y4} : Set V))
    (hd : [x1, x2, x3, x4, y1, y2, y3, y4].Nodup) (hv : v ≠ x3) (hz : z ≠ y2) (hw : w ≠ y3)
    (hx1 : σ x1 = y1) (hx3 : σ x3 = y3) (hy2 : σ y2 = x2) (hy4 : σ y4 = x4)
    (hx2 : σ x2 = x1 ∨ σ x2 = x3) (hx4 : σ x4 = x3 ∨ σ x4 = v)
    (hy1 : σ y1 = y2 ∨ σ y1 = z) (hy3 : σ y3 = y2 ∨ σ y3 = y4)
    (px1 : ∀ p, σ p = x1 → p = x2 ∨ p = u) (px3 : ∀ p, σ p = x3 → p = x2 ∨ p = x4)
    (py2 : ∀ p, σ p = y2 → p = y1 ∨ p = y3) (py4 : ∀ p, σ p = y4 → p = y3 ∨ p = w) :
    (σ u = x1 ∧ σ y1 = y2 ∧ σ x2 = x3 ∧ σ y3 = y4 ∧ σ x4 = v ∧ σ w ≠ y4 ∧ σ y1 ≠ z) ∨
    (σ w = y4 ∧ σ x4 = x3 ∧ σ y3 = y2 ∧ σ x2 = x1 ∧ σ y1 = z ∧ σ u ≠ x1 ∧ σ x4 ≠ v) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hd
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
  obtain ⟨⟨a12, a13, a14, a15, a16, a17, a18⟩, ⟨a23, a24, a25, a26, a27, a28⟩, ⟨a34, a35, a36, a37, a38⟩,
    ⟨a45, a46, a47, a48⟩, ⟨a56, a57, a58⟩, ⟨a67, a68⟩, a78⟩ := hd
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := hu
  have inj := σ.injective
  -- a closed small set contradicts the single orbit (`u` is outside it)
  have small : ∀ S : Set V, (∀ s ∈ S, σ s ∈ S) → x2 ∈ S → u ∉ S → False := fun S hS hx hu' =>
    hu' (closed_all σ horb S hS hx u)
  have pre : ∀ q, ∃ p, σ p = q := fun q => σ.surjective q
  rcases hx2 with h2 | h2
  · -- mode 2
    right
    have h4 : σ x4 = x3 := by
      obtain ⟨p, hp⟩ := pre x3
      rcases px3 p hp with rfl | rfl
      · rw [h2] at hp; exact absurd hp a13
      · exact hp
    have hy1ne : σ y1 ≠ y2 := by
      intro h
      refine small {x1, y1, y2, x2} ?_ (by simp) (by simp [u1, u5, u6, u2])
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [hx1, h, hy2, h2]
    have hy1' : σ y1 = z := hy1.resolve_left hy1ne
    have h3' : σ y3 = y2 := by
      obtain ⟨p, hp⟩ := pre y2
      rcases py2 p hp with rfl | rfl
      · exact absurd hp hy1ne
      · exact hp
    have hw : σ w = y4 := by
      obtain ⟨p, hp⟩ := pre y4
      rcases py4 p hp with rfl | rfl
      · rw [h3'] at hp; exact absurd hp a68
      · exact hp
    refine ⟨hw, h4, h3', h2, hy1', fun h => ?_, fun h => ?_⟩
    · exact u2 (inj (h.trans h2.symm))
    · exact hv (h.symm.trans h4)
  · -- mode 1
    left
    have h4 : σ x4 = v := by
      rcases hx4 with h | h
      · exact absurd (inj (h.trans h2.symm)) (Ne.symm a24)
      · exact h
    have hu1 : σ u = x1 := by
      obtain ⟨p, hp⟩ := pre x1
      rcases px1 p hp with rfl | rfl
      · rw [h2] at hp; exact absurd hp.symm a13
      · exact hp
    have hy3ne : σ y3 ≠ y2 := by
      intro h
      refine small {x2, x3, y3, y2} ?_ (by simp) (by simp [u2, u3, u7, u6])
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [h2, hx3, h, hy2]
    have hy3' : σ y3 = y4 := hy3.resolve_left hy3ne
    have hy1' : σ y1 = y2 := by
      obtain ⟨p, hp⟩ := pre y2
      rcases py2 p hp with rfl | rfl
      · exact hp
      · exact absurd hp hy3ne
    refine ⟨hu1, hy1', h2, hy3', h4, fun h => ?_, fun h => ?_⟩
    · exact hw (inj (h.trans hy3'.symm))
    · exact hz (h.symm.trans hy1')


theorem exists_return (σ : Equiv.Perm V) (B : Set V) (b : V) (hb : b ∈ B) :
    ∃ k, 0 < k ∧ (σ ^ k) b ∈ B :=
  ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; exact hb⟩

/-- first-return time to `B` (for `b ∈ B`; junk otherwise) -/
noncomputable def rtime (σ : Equiv.Perm V) (B : Set V) (b : V) : ℕ :=
  if h : ∃ k, 0 < k ∧ (σ ^ k) b ∈ B then Nat.find h else 1

noncomputable def ret (σ : Equiv.Perm V) (B : Set V) (b : V) : V := (σ ^ rtime σ B b) b

theorem rtime_spec (σ : Equiv.Perm V) (B : Set V) {b : V} (hb : b ∈ B) :
    0 < rtime σ B b ∧ ret σ B b ∈ B ∧ ∀ j, 0 < j → j < rtime σ B b → (σ ^ j) b ∉ B := by
  have h := exists_return σ B b hb
  simp only [ret, rtime, dif_pos h]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj hjk hjB => Nat.find_min h hjk ⟨hj, hjB⟩⟩

/-- characterisation: if `σ^k b = c ∈ B` with no visit to `B` strictly between, then `ret b = c` -/
theorem ret_eq (σ : Equiv.Perm V) (B : Set V) {b c : V} (hb : b ∈ B) {k : ℕ} (hk : 0 < k)
    (hc : (σ ^ k) b = c) (hcB : c ∈ B) (hmid : ∀ j, 0 < j → j < k → (σ ^ j) b ∉ B) :
    ret σ B b = c := by
  obtain ⟨h0, h1, h2⟩ := rtime_spec σ B hb
  have : rtime σ B b = k := by
    rcases lt_trichotomy (rtime σ B b) k with h | h | h
    · exact absurd h1 (hmid _ h0 h)
    · exact h
    · exact absurd (hc ▸ hcB) (h2 k hk h)
  rw [ret, this, hc]

/-- the returns along the orbit: every visit of the `σ`-orbit of `b` to `B` is an iterate of `ret` -/
theorem visits_are_returns (σ : Equiv.Perm V) (B : Set V) {b : V} (hb : b ∈ B) :
    ∀ k, (σ ^ k) b ∈ B → ∃ j, (ret σ B)^[j] b = (σ ^ k) b := by
  intro k
  induction k using Nat.strong_induction_on generalizing b with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact ⟨0, by simp⟩
    obtain ⟨h0, h1, h2⟩ := rtime_spec σ B hb
    set r := rtime σ B b
    have hrk : r ≤ k := by
      by_contra h; push Not at h; exact h2 k hpos h hk
    -- continue from `ret b`
    have hrest : (σ ^ (k - r)) (ret σ B b) = (σ ^ k) b := by
      rw [ret, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hrk]
    have hlt : k - r < k := by omega
    obtain ⟨j, hj⟩ := ih (k - r) hlt h1 (by rw [hrest]; exact hk)
    exact ⟨j + 1, by rw [Function.iterate_succ_apply, hj, hrest]⟩

theorem ret_single_orbit (σ : Equiv.Perm V) (horb : ∀ v w, ∃ k : ℕ, (σ ^ k) v = w) (B : Set V)
    {b c : V} (hb : b ∈ B) (hc : c ∈ B) : ∃ j, (ret σ B)^[j] b = c := by
  obtain ⟨k, hk⟩ := horb b c
  obtain ⟨j, hj⟩ := visits_are_returns σ B hb k (hk ▸ hc)
  exact ⟨j, hj.trans hk⟩

theorem ret_injOn (σ : Equiv.Perm V) (B : Set V) {b b' : V} (hb : b ∈ B) (hb' : b' ∈ B)
    (h : ret σ B b = ret σ B b') : b = b' := by
  obtain ⟨h0, h1, h2⟩ := rtime_spec σ B hb
  obtain ⟨h0', h1', h2'⟩ := rtime_spec σ B hb'
  simp only [ret] at h h1 h1'
  set r := rtime σ B b; set r' := rtime σ B b'
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · exfalso
    have : (σ ^ (r' - r)) b' = b := by
      apply (σ ^ r).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact h.symm
    exact h2' (r' - r) (by omega) (by omega) (this ▸ hb)
  · rw [heq] at h; exact (σ ^ r').injective h
  · exfalso
    have : (σ ^ (r - r')) b = b' := by
      apply (σ ^ r').injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact h
    exact h2 (r - r') (by omega) (by omega) (this ▸ hb')

/-- **Exit lemma.** If from `b ∈ B` the trajectory can only move inside a set `S` disjoint from `B`
until it reaches `c ∈ B`, then the first return of `b` is `c`. -/
theorem ret_exit (σ : Equiv.Perm V) (B S : Set V) {b c : V} (hb : b ∈ B) (hc : c ∈ B)
    (hSB : ∀ s ∈ S, s ∉ B) (hstart : σ b ∈ S ∨ σ b = c) (hS : ∀ s ∈ S, σ s ∈ S ∨ σ s = c) :
    ret σ B b = c := by
  obtain ⟨h0, h1, h2⟩ := rtime_spec σ B hb
  -- all intermediate points lie in `S`, and the first point not in `S` is `c`
  have key : ∀ j, 0 < j → j ≤ rtime σ B b → (σ ^ j) b ∈ S ∨ (σ ^ j) b = c := by
    intro j hj hjr
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · simpa using hstart
      · rcases ih hj' (by omega) with h | h
        · rw [pow_succ', Equiv.Perm.mul_apply]; exact hS _ h
        · exfalso; exact h2 j hj' (by omega) (h ▸ hc)
  rcases key _ h0 le_rfl with h | h
  · exact absurd h1 (hSB _ h)
  · exact h

/-- **Lifting.** If every point reaches `B` and the first-return map is a single orbit on `B`,
then `σ` is a single orbit. -/
theorem orbit_of_ret (σ : Equiv.Perm V) (B : Set V)
    (hreach : ∀ v, ∃ k : ℕ, (σ ^ k) v ∈ B)
    (hret : ∀ b c, b ∈ B → c ∈ B → ∃ j, (ret σ B)^[j] b = c) :
    ∀ v w, ∃ k : ℕ, (σ ^ k) v = w := by
  -- every iterate of `ret` is an iterate of `σ`
  have hiter : ∀ j b, ∃ k : ℕ, (ret σ B)^[j] b = (σ ^ k) b := by
    intro j; induction j with
    | zero => intro b; exact ⟨0, by simp⟩
    | succ j ih =>
      intro b
      obtain ⟨k, hk⟩ := ih (ret σ B b)
      exact ⟨k + rtime σ B b, by
        rw [Function.iterate_succ_apply, hk, ret, ← Equiv.Perm.mul_apply, ← pow_add]⟩
  have hper : ∀ v, ∃ m, 0 < m ∧ (σ ^ m) v = v :=
    fun v => ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; rfl⟩
  intro v w
  obtain ⟨a, ha⟩ := hreach v
  -- `w` is reached backwards from some point of `B`: take `c := σ^b w ∈ B`, then go around
  obtain ⟨b, hb⟩ := hreach w
  obtain ⟨j, hj⟩ := hret _ _ ha hb
  obtain ⟨k, hk⟩ := hiter j ((σ ^ a) v)
  rw [hk] at hj
  -- now `σ^(k+a) v = σ^b w`; undo `σ^b` using the order
  refine ⟨(k + a) + (orderOf σ * (b + 1) - b), ?_⟩
  have hb' : b ≤ orderOf σ * (b + 1) := by nlinarith [orderOf_pos σ]
  have e : (σ ^ ((k + a) + (orderOf σ * (b + 1) - b))) v =
      (σ ^ (orderOf σ * (b + 1) - b)) ((σ ^ b) w) := by
    rw [← hj, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add]; ring_nf
  rw [e, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hb', pow_mul, pow_orderOf_eq_one,
    one_pow]; rfl


end Generic

/-- A directed multigraph with XOR constraints between pairs of arcs. -/
structure Inst where
  V : Type
  E : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fE : Fintype E]
  [dE : DecidableEq E]
  tl : E → V
  hd : E → V
  X : List (E × E)

attribute [instance] Inst.fV Inst.dV Inst.fE Inst.dE

namespace Inst
variable (I : Inst)

/-- an arc is used by the tour `τ` (which picks one outgoing arc per vertex) -/
def Used (τ : I.V → I.E) (e : I.E) : Prop := τ (I.tl e) = e

/-- a valid tour: one outgoing arc per vertex, successor map is a single-orbit bijection, and every
XOR pair has exactly one used arc -/
def Valid (τ : I.V → I.E) : Prop :=
  (∀ v, I.tl (τ v) = v) ∧ Function.Bijective (I.hd ∘ τ) ∧
    (∀ v w, ∃ k : ℕ, (I.hd ∘ τ)^[k] v = w) ∧ ∀ p ∈ I.X, (I.Used τ p.1 ↔ ¬ I.Used τ p.2)

def HasTour : Prop := ∃ τ, I.Valid τ

/-- ladder arc table: index → (tail, head) with `none` = external endpoint
(0: u→x1, 1: x4→v, 2: w→y4, 3: y1→z, then internal arcs). Vertices: 0..3 = x1..x4, 4..7 = y1..y4. -/
def ladTl : Fin 14 → Option (Fin 8) :=
  ![none, some 3, none, some 4, some 1, some 1, some 3, some 4, some 6, some 6, some 0, some 5, some 2, some 7]
def ladHd : Fin 14 → Option (Fin 8) :=
  ![some 0, none, some 7, none, some 0, some 2, some 2, some 5, some 5, some 7, some 4, some 1, some 6, some 3]

/-- redirection of arcs into the realization: `a` ↦ rail arc `x₂→x₃` (5), `b` ↦ rail arc `y₃→y₂` (8) -/
def rd (a b e : I.E) : {e : I.E // e ≠ a ∧ e ≠ b} ⊕ Fin 14 :=
  if h : e ≠ a ∧ e ≠ b then .inl ⟨e, h⟩ else if e = a then .inr 5 else .inr 8

/-- the endpoints of external ladder arcs: arcs 0,1 belong to `a`, arcs 2,3 to `b` -/
abbrev realize (a b : I.E) : Inst where
  V := I.V ⊕ Fin 8
  E := {e : I.E // e ≠ a ∧ e ≠ b} ⊕ Fin 14
  tl := fun e => match e with
    | .inl e => .inl (I.tl e.1)
    | .inr k => match ladTl k with
      | some i => .inr i
      | none => .inl (if k = 0 then I.tl a else I.tl b)
  hd := fun e => match e with
    | .inl e => .inl (I.hd e.1)
    | .inr k => match ladHd k with
      | some i => .inr i
      | none => .inl (if k = 1 then I.hd a else I.hd b)
  X := (I.X.filter (fun p => p ≠ (a, b))).map (fun p => (I.rd a b p.1, I.rd a b p.2))

variable {I} (a b : I.E)

theorem r_tl_inr (e : (I.realize a b).E) (i : Fin 8) :
    (I.realize a b).tl e = .inr i ↔ ∃ k, e = .inr k ∧ ladTl k = some i := by
  rcases e with e | k
  · simp [realize]
  · simp only [realize, Sum.inr.injEq, exists_eq_left']
    rcases h : ladTl k with _ | j
    · simp
    · simp

theorem r_hd_inr (e : (I.realize a b).E) (i : Fin 8) :
    (I.realize a b).hd e = .inr i ↔ ∃ k, e = .inr k ∧ ladHd k = some i := by
  rcases e with e | k
  · simp [realize]
  · simp only [realize, Sum.inr.injEq, exists_eq_left']
    rcases h : ladHd k with _ | j
    · simp
    · simp

theorem r_tl_inr' (k : Fin 14) (i : Fin 8) (h : ladTl k = some i) :
    (I.realize a b).tl (.inr k) = .inr i := (r_tl_inr a b _ i).2 ⟨k, rfl, h⟩

theorem r_hd_inr' (k : Fin 14) (i : Fin 8) (h : ladHd k = some i) :
    (I.realize a b).hd (.inr k) = .inr i := (r_hd_inr a b _ i).2 ⟨k, rfl, h⟩

theorem r_tl_ext (k : Fin 14) (h : ladTl k = none) :
    (I.realize a b).tl (.inr k) = .inl (if k = 0 then I.tl a else I.tl b) := by
  simp [realize, h]

theorem r_hd_ext (k : Fin 14) (h : ladHd k = none) :
    (I.realize a b).hd (.inr k) = .inl (if k = 1 then I.hd a else I.hd b) := by
  simp [realize, h]


theorem out_facts : (∀ k, ladTl k = some 0 → k = 10) ∧ (∀ k, ladTl k = some 1 → k = 4 ∨ k = 5) ∧
    (∀ k, ladTl k = some 2 → k = 12) ∧ (∀ k, ladTl k = some 3 → k = 1 ∨ k = 6) ∧
    (∀ k, ladTl k = some 4 → k = 3 ∨ k = 7) ∧ (∀ k, ladTl k = some 5 → k = 11) ∧
    (∀ k, ladTl k = some 6 → k = 8 ∨ k = 9) ∧ (∀ k, ladTl k = some 7 → k = 13) := by decide

theorem in_facts : (∀ k, ladHd k = some 0 → k = 0 ∨ k = 4) ∧ (∀ k, ladHd k = some 1 → k = 11) ∧
    (∀ k, ladHd k = some 2 → k = 5 ∨ k = 6) ∧ (∀ k, ladHd k = some 3 → k = 13) ∧
    (∀ k, ladHd k = some 4 → k = 10) ∧ (∀ k, ladHd k = some 5 → k = 7 ∨ k = 8) ∧
    (∀ k, ladHd k = some 6 → k = 12) ∧ (∀ k, ladHd k = some 7 → k = 2 ∨ k = 9) := by decide

theorem ext_tl_facts : ∀ k, ladTl k = none → k = 0 ∨ k = 2 := by decide
theorem ext_hd_facts : ∀ k, ladHd k = none → k = 1 ∨ k = 3 := by decide

/-- the successor of a ladder vertex in a tour of the realization: the chosen arc is a ladder arc -/
theorem out_arc (τ : (I.realize a b).V → (I.realize a b).E) (htl : ∀ v, (I.realize a b).tl (τ v) = v)
    (i : Fin 8) : ∃ k, τ (.inr i) = .inr k ∧ ladTl k = some i :=
  (r_tl_inr a b _ i).1 (htl _)

theorem in_arc (τ : (I.realize a b).V → (I.realize a b).E) (htl : ∀ v, (I.realize a b).tl (τ v) = v)
    (p : (I.realize a b).V) (i : Fin 8) (h : (I.realize a b).hd (τ p) = .inr i) :
    ∃ k, τ p = .inr k ∧ ladHd k = some i ∧ p = (I.realize a b).tl (.inr k) := by
  obtain ⟨k, hk, hk'⟩ := (r_hd_inr a b _ i).1 h
  exact ⟨k, hk, hk', by rw [← hk, htl]⟩

theorem tour_of_realize (hab : a ≠ b) (τ' : (I.realize a b).V → (I.realize a b).E) (hτ : (I.realize a b).Valid τ') : I.HasTour := by
  obtain ⟨htl, hbij, horb, hxor⟩ := hτ
  let σ : Equiv.Perm (I.realize a b).V := Equiv.ofBijective _ hbij
  have hσ : ∀ v, σ v = (I.realize a b).hd (τ' v) := fun v => Equiv.ofBijective_apply _ _ _
  have hpow : ∀ (k : ℕ) v, (σ ^ k) v = ((I.realize a b).hd ∘ τ')^[k] v := by
    intro k v; rw [Equiv.Perm.coe_pow]; rfl
  have horb' : ∀ v w, ∃ k : ℕ, (σ ^ k) v = w := fun v w => by
    obtain ⟨k, hk⟩ := horb v w; exact ⟨k, by rw [hpow]; exact hk⟩
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩ := out_facts
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩ := in_facts
  -- successors of ladder vertices
  have sx1 : σ (.inr 0) = .inr 4 := by
    obtain ⟨k, hk, hk'⟩ := out_arc a b τ' htl 0
    refine (hσ (.inr 0)).trans ?_
    rw [hk, o0 k hk']; exact r_hd_inr' a b 10 4 rfl
  have sx3 : σ (.inr 2) = .inr 6 := by
    obtain ⟨k, hk, hk'⟩ := out_arc a b τ' htl 2
    refine (hσ _).trans ?_
    rw [hk, o2 k hk']; exact r_hd_inr' a b 12 6 rfl
  have sy2 : σ (.inr 5) = .inr 1 := by
    obtain ⟨k, hk, hk'⟩ := out_arc a b τ' htl 5
    refine (hσ _).trans ?_
    rw [hk, o5 k hk']; exact r_hd_inr' a b 11 1 rfl
  have sy4 : σ (.inr 7) = .inr 3 := by
    obtain ⟨k, hk, hk'⟩ := out_arc a b τ' htl 7
    refine (hσ _).trans ?_
    rw [hk, o7 k hk']; exact r_hd_inr' a b 13 3 rfl
  have sx2 : σ (.inr 1) = .inr 0 ∨ σ (.inr 1) = .inr 2 := by
    obtain ⟨k, hk, hk'⟩ := out_arc a b τ' htl 1
    rcases o1 k hk' with rfl | rfl
    · left; refine (hσ _).trans ?_; rw [hk]; exact r_hd_inr' a b 4 0 rfl
    · right; refine (hσ _).trans ?_; rw [hk]; exact r_hd_inr' a b 5 2 rfl
  have sx4 : σ (.inr 3) = .inr 2 ∨ σ (.inr 3) = .inl (I.hd a) := by
    obtain ⟨k, hk, hk'⟩ := out_arc a b τ' htl 3
    rcases o3 k hk' with rfl | rfl
    · right; refine (hσ _).trans ?_; rw [hk, r_hd_ext a b 1 rfl]; simp only [if_true]
    · left; refine (hσ _).trans ?_; rw [hk]; exact r_hd_inr' a b 6 2 rfl
  have sy1 : σ (.inr 4) = .inr 5 ∨ σ (.inr 4) = .inl (I.hd b) := by
    obtain ⟨k, hk, hk'⟩ := out_arc a b τ' htl 4
    rcases o4 k hk' with rfl | rfl
    · right; refine (hσ _).trans ?_; rw [hk, r_hd_ext a b 3 rfl]; simp only [show (3 : Fin 14) ≠ 1 by decide, if_false]
    · left; refine (hσ _).trans ?_; rw [hk]; exact r_hd_inr' a b 7 5 rfl
  have sy3 : σ (.inr 6) = .inr 5 ∨ σ (.inr 6) = .inr 7 := by
    obtain ⟨k, hk, hk'⟩ := out_arc a b τ' htl 6
    rcases o6 k hk' with rfl | rfl
    · left; refine (hσ _).trans ?_; rw [hk]; exact r_hd_inr' a b 8 5 rfl
    · right; refine (hσ _).trans ?_; rw [hk]; exact r_hd_inr' a b 9 7 rfl
  have px1 : ∀ p, σ p = .inr 0 → p = .inr 1 ∨ p = .inl (I.tl a) := by
    intro p hp
    obtain ⟨k, hk, hk', hpk⟩ := in_arc a b τ' htl p 0 ((hσ p).symm.trans hp)
    rcases i0 k hk' with rfl | rfl
    · right; rw [hpk, r_tl_ext a b 0 rfl]; simp only [if_true]
    · left; rw [hpk]; exact r_tl_inr' a b 4 1 rfl
  have px3 : ∀ p, σ p = .inr 2 → p = .inr 1 ∨ p = .inr 3 := by
    intro p hp
    obtain ⟨k, hk, hk', hpk⟩ := in_arc a b τ' htl p 2 ((hσ p).symm.trans hp)
    rcases i2 k hk' with rfl | rfl
    · left; rw [hpk]; exact r_tl_inr' a b 5 1 rfl
    · right; rw [hpk]; exact r_tl_inr' a b 6 3 rfl
  have py2 : ∀ p, σ p = .inr 5 → p = .inr 4 ∨ p = .inr 6 := by
    intro p hp
    obtain ⟨k, hk, hk', hpk⟩ := in_arc a b τ' htl p 5 ((hσ p).symm.trans hp)
    rcases i5 k hk' with rfl | rfl
    · left; rw [hpk]; exact r_tl_inr' a b 7 4 rfl
    · right; rw [hpk]; exact r_tl_inr' a b 8 6 rfl
  have py4 : ∀ p, σ p = .inr 7 → p = .inr 6 ∨ p = .inl (I.tl b) := by
    intro p hp
    obtain ⟨k, hk, hk', hpk⟩ := in_arc a b τ' htl p 7 ((hσ p).symm.trans hp)
    rcases i7 k hk' with rfl | rfl
    · right; rw [hpk, r_tl_ext a b 2 rfl]; simp only [show (2 : Fin 14) ≠ 0 by decide, if_false]
    · left; rw [hpk]; exact r_tl_inr' a b 9 6 rfl
  have hmode := ladder σ horb' (.inr 0) (.inr 1) (.inr 2) (.inr 3) (.inr 4) (.inr 5) (.inr 6) (.inr 7)
    (.inl (I.tl a)) (.inl (I.hd a)) (.inl (I.tl b)) (.inl (I.hd b))
    (by intro h; rcases h with h | h | h | h | h | h | h | h <;> cases h)
    (by
      have : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Nodup := by decide
      exact this.map Sum.inr_injective)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) sx1 sx3 sy2 sy4 sx2 sx4 sy1 sy3 px1 px3 py2 py4
  -- arcs leaving an original vertex
  have outer : ∀ v : I.V, (∃ e : {e : I.E // e ≠ a ∧ e ≠ b}, τ' (.inl v) = .inl e ∧ I.tl e.1 = v) ∨
      (τ' (.inl v) = .inr 0 ∧ v = I.tl a) ∨ (τ' (.inl v) = .inr 2 ∧ v = I.tl b) := by
    intro v
    have h := htl (.inl v)
    rcases hk : τ' (.inl v) with e | k
    · left; refine ⟨e, rfl, ?_⟩; rw [hk] at h; simpa [realize] using h
    · rw [hk] at h
      rcases hl : ladTl k with _ | i
      · rcases ext_tl_facts k hl with rfl | rfl
        · right; left; refine ⟨rfl, ?_⟩; rw [r_tl_ext a b 0 rfl] at h; exact Sum.inl.inj h.symm
        · right; right; refine ⟨rfl, ?_⟩; rw [r_tl_ext a b 2 rfl] at h; simp only [show (2 : Fin 14) ≠ 0 by decide, if_false] at h; exact Sum.inl.inj h.symm
      · rw [r_tl_inr' a b k i hl] at h; cases h
  let τ : I.V → I.E := fun v => match τ' (.inl v) with
    | .inl e => e.1
    | .inr k => if k = 0 then a else b
  have hτ_inl : ∀ v (e : {e : I.E // e ≠ a ∧ e ≠ b}), τ' (.inl v) = .inl e → τ v = e.1 := by
    intro v e h; simp only [τ, h]
  have hτ_a : ∀ v, τ' (.inl v) = .inr 0 → τ v = a := by intro v h; simp only [τ, h, if_true]
  have hτ_b : ∀ v, τ' (.inl v) = .inr 2 → τ v = b := by
    intro v h; simp only [τ, h, show (2 : Fin 14) ≠ 0 by decide, if_false]
  let B : Set (I.realize a b).V := Set.range Sum.inl
  let S : Set (I.realize a b).V := Set.range Sum.inr
  have hSB : ∀ s ∈ S, s ∉ B := by
    rintro s ⟨i, rfl⟩ ⟨v, hv⟩; cases hv
  have hB : ∀ v : I.V, (Sum.inl v : (I.realize a b).V) ∈ B := fun v => ⟨v, rfl⟩
  have key : ∀ v : I.V, ret σ B (.inl v) = .inl (I.hd (τ v)) := by
    intro v
    rcases outer v with ⟨e, he, hte⟩ | ⟨h0, rfl⟩ | ⟨h2, rfl⟩
    · rw [hτ_inl v e he]
      refine ret_exit σ B ∅ (hB v) (hB _) (by simp) (Or.inr ?_) (by simp)
      refine (hσ _).trans ?_; rw [he]
    · rw [hτ_a _ h0]
      have hs : σ (.inl (I.tl a)) = .inr 0 := by
        refine (hσ _).trans ?_; rw [h0]; exact r_hd_inr' a b 0 0 rfl
      rcases hmode with ⟨-, m1, m2, m3, m4, -, -⟩ | ⟨-, -, -, -, -, m6, -⟩
      · refine ret_exit σ B S (hB _) (hB _) hSB (Or.inl ⟨0, hs.symm⟩) ?_
        rintro s ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl ⟨4, sx1.symm⟩
        · exact Or.inl ⟨2, m2.symm⟩
        · exact Or.inl ⟨6, sx3.symm⟩
        · exact Or.inr m4
        · exact Or.inl ⟨5, m1.symm⟩
        · exact Or.inl ⟨1, sy2.symm⟩
        · exact Or.inl ⟨7, m3.symm⟩
        · exact Or.inl ⟨3, sy4.symm⟩
      · exact absurd hs m6
    · rw [hτ_b _ h2]
      have hs : σ (.inl (I.tl b)) = .inr 7 := by
        refine (hσ _).trans ?_; rw [h2]; exact r_hd_inr' a b 2 7 rfl
      rcases hmode with ⟨-, -, -, -, -, m6, -⟩ | ⟨-, m1, m2, m3, m4, -, -⟩
      · exact absurd hs m6
      · refine ret_exit σ B S (hB _) (hB _) hSB (Or.inl ⟨7, hs.symm⟩) ?_
        rintro s ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl ⟨4, sx1.symm⟩
        · exact Or.inl ⟨0, m3.symm⟩
        · exact Or.inl ⟨6, sx3.symm⟩
        · exact Or.inl ⟨2, m1.symm⟩
        · exact Or.inr m4
        · exact Or.inl ⟨1, sy2.symm⟩
        · exact Or.inl ⟨5, m2.symm⟩
        · exact Or.inl ⟨3, sy4.symm⟩
  have usedE : ∀ (e : I.E) (h : e ≠ a ∧ e ≠ b),
      I.Used τ e ↔ (I.realize a b).Used τ' (.inl ⟨e, h⟩) := by
    intro e h
    show τ (I.tl e) = e ↔ τ' (.inl (I.tl e)) = .inl ⟨e, h⟩
    constructor
    · intro he
      rcases outer (I.tl e) with ⟨e', he', -⟩ | ⟨h0, -⟩ | ⟨h2, -⟩
      · rw [hτ_inl _ e' he'] at he; rw [he']; congr 1; exact Subtype.ext he
      · rw [hτ_a _ h0] at he; exact absurd he.symm h.1
      · rw [hτ_b _ h2] at he; exact absurd he.symm h.2
    · intro he; exact hτ_inl _ _ he
  have usedA : I.Used τ a ↔ σ (.inl (I.tl a)) = .inr 0 := by
    show τ (I.tl a) = a ↔ _
    constructor
    · intro he
      rcases outer (I.tl a) with ⟨e', he', -⟩ | ⟨h0, -⟩ | ⟨h2, -⟩
      · rw [hτ_inl _ e' he'] at he; exact absurd he e'.2.1
      · refine (hσ _).trans ?_; rw [h0]; exact r_hd_inr' a b 0 0 rfl
      · rw [hτ_b _ h2] at he; exact absurd he.symm hab
    · intro hs
      obtain ⟨k, hk, hk', hpk⟩ := in_arc a b τ' htl _ 0 ((hσ _).symm.trans hs)
      rcases i0 k hk' with rfl | rfl
      · exact hτ_a _ hk
      · rw [r_tl_inr' a b 4 1 rfl] at hpk; cases hpk
  have usedB : I.Used τ b ↔ σ (.inl (I.tl b)) = .inr 7 := by
    show τ (I.tl b) = b ↔ _
    constructor
    · intro he
      rcases outer (I.tl b) with ⟨e', he', -⟩ | ⟨h0, -⟩ | ⟨h2, -⟩
      · rw [hτ_inl _ e' he'] at he; exact absurd he e'.2.2
      · rw [hτ_a _ h0] at he; exact absurd he hab
      · refine (hσ _).trans ?_; rw [h2]; exact r_hd_inr' a b 2 7 rfl
    · intro hs
      obtain ⟨k, hk, hk', hpk⟩ := in_arc a b τ' htl _ 7 ((hσ _).symm.trans hs)
      rcases i7 k hk' with rfl | rfl
      · exact hτ_b _ hk
      · rw [r_tl_inr' a b 9 6 rfl] at hpk; cases hpk
  have hinj : Function.Injective (I.hd ∘ τ) := by
    intro v w h
    have := ret_injOn σ B (hB v) (hB w) (by rw [key, key]; simp only [Function.comp] at h; rw [h])
    exact Sum.inl.inj this
  have iter : ∀ j (v : I.V), (ret σ B)^[j] (.inl v) = .inl ((I.hd ∘ τ)^[j] v) := by
    intro j; induction j with
    | zero => intro v; rfl
    | succ j ih =>
      intro v
      have e1 := Function.iterate_succ_apply' (ret σ B) j (.inl v)
      rw [e1, ih, key, Function.iterate_succ_apply' (I.hd ∘ τ)]; rfl
  refine ⟨τ, fun v => ?_, Finite.injective_iff_bijective.mp hinj, fun v w => ?_, fun p hp => ?_⟩
  · rcases outer v with ⟨e, he, hte⟩ | ⟨h0, rfl⟩ | ⟨h2, rfl⟩
    · rw [hτ_inl v e he]; exact hte
    · rw [hτ_a _ h0]
    · rw [hτ_b _ h2]
  · obtain ⟨j, hj⟩ := ret_single_orbit σ horb' B (hB v) (hB w)
    exact ⟨j, Sum.inl.inj ((iter j v).symm.trans hj)⟩
  · by_cases hpab : p = (a, b)
    · subst hpab
      simp only
      rw [usedA, usedB]
      rcases hmode with ⟨m0, -, -, -, -, m5, -⟩ | ⟨m0, -, -, -, -, m5, -⟩
      · exact ⟨fun _ => m5, fun _ => m0⟩
      · exact ⟨fun h => absurd h m5, fun h => absurd m0 h⟩
    · have usedRd : ∀ c, I.Used τ c ↔ (I.realize a b).Used τ' (I.rd a b c) := by
        intro c
        by_cases h : c ≠ a ∧ c ≠ b
        · simp only [rd, dif_pos h]; exact usedE c h
        by_cases hca : c = a
        · subst hca
          simp only [rd, dif_neg h, if_true]
          rw [usedA]
          show _ ↔ τ' (.inr 1) = .inr 5
          have e5 : τ' (.inr 1) = .inr 5 ↔ σ (.inr 1) = .inr 2 := by
            constructor
            · intro h5; refine (hσ _).trans ?_; rw [h5]; exact r_hd_inr' c b 5 2 rfl
            · intro h2
              obtain ⟨k, hk, hk'⟩ := out_arc c b τ' htl 1
              rcases o1 k hk' with rfl | rfl
              · have := (hσ (.inr 1)).symm.trans h2; rw [hk, r_hd_inr' c b 4 0 rfl] at this
                cases this
              · exact hk
          rw [e5]
          rcases hmode with ⟨m0, -, m2, -, -, -, -⟩ | ⟨-, -, -, m3, -, m5, -⟩
          · exact ⟨fun _ => m2, fun _ => m0⟩
          · exact ⟨fun h => absurd h m5, fun h => absurd (Sum.inr.inj (m3.symm.trans h)) (by decide)⟩
        · have hcb : c = b := by by_contra hcb; exact h ⟨hca, hcb⟩
          subst hcb
          simp only [rd, dif_neg h, if_neg hca]
          rw [usedB]
          show _ ↔ τ' (.inr 6) = .inr 8
          have e8 : τ' (.inr 6) = .inr 8 ↔ σ (.inr 6) = .inr 5 := by
            constructor
            · intro h8; refine (hσ _).trans ?_; rw [h8]; exact r_hd_inr' a c 8 5 rfl
            · intro h5
              obtain ⟨k, hk, hk'⟩ := out_arc a c τ' htl 6
              rcases o6 k hk' with rfl | rfl
              · exact hk
              · have := (hσ (.inr 6)).symm.trans h5; rw [hk, r_hd_inr' a c 9 7 rfl] at this
                cases this
          rw [e8]
          rcases hmode with ⟨-, -, -, m3, -, m5, -⟩ | ⟨m0, -, m2, -, -, -, -⟩
          · exact ⟨fun h => absurd h m5, fun h => absurd (Sum.inr.inj (m3.symm.trans h)) (by decide)⟩
          · exact ⟨fun _ => m2, fun _ => m0⟩
      have hmem : ((I.rd a b p.1, I.rd a b p.2) : (I.realize a b).E × (I.realize a b).E) ∈
          (I.realize a b).X := List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using hpab⟩, rfl⟩
      rw [usedRd p.1, usedRd p.2]
      exact hxor _ hmem


/-- single orbit from: everything reaches `R`, `R` is internally connected, and every point outside
`R` is reached from `R` -/
theorem orbit_of_parts {W : Type} (f : W → W) (R : Set W)
    (hreach : ∀ v, ∃ k : ℕ, f^[k] v ∈ R) (hR : ∀ x y, x ∈ R → y ∈ R → ∃ k : ℕ, f^[k] x = y)
    (hout : ∀ t, t ∉ R → ∃ x ∈ R, ∃ k : ℕ, f^[k] x = t) : ∀ v w, ∃ k : ℕ, f^[k] v = w := by
  intro v w
  obtain ⟨k1, h1⟩ := hreach v
  by_cases hw : w ∈ R
  · obtain ⟨k2, h2⟩ := hR _ _ h1 hw
    exact ⟨k2 + k1, by rw [Function.iterate_add_apply, h2]⟩
  · obtain ⟨x, hx, k3, h3⟩ := hout w hw
    obtain ⟨k2, h2⟩ := hR _ _ h1 hx
    exact ⟨k3 + (k2 + k1), by rw [Function.iterate_add_apply, Function.iterate_add_apply, h2, h3]⟩

theorem surj_of_orbit {W : Type} (f : W → W) (h : ∀ v w, ∃ k : ℕ, f^[k] v = w) :
    Function.Surjective f := by
  intro w
  obtain ⟨k, hk⟩ := h (f w) w
  rcases k with _ | k
  · exact ⟨w, hk⟩
  · exact ⟨f^[k] (f w), by rw [← Function.iterate_succ_apply' f k]; exact hk⟩

def modeArc (m : Bool) : Fin 8 → Fin 14 :=
  if m then ![10, 5, 12, 1, 7, 11, 9, 13] else ![10, 4, 12, 6, 3, 11, 8, 13]

theorem modeArc_tl : ∀ m i, ladTl (modeArc m i) = some i := by decide

/-- the tour of the realization induced by a tour of the original instance -/
def liftTour (τ : I.V → I.E) (m : Bool) : (I.realize a b).V → (I.realize a b).E
  | .inl v => if h : τ v = a then .inr 0 else if h' : τ v = b then .inr 2 else .inl ⟨τ v, h, h'⟩
  | .inr i => .inr (modeArc m i)

theorem liftTour_inl (τ : I.V → I.E) (m : Bool) (v : I.V) (h : τ v ≠ a ∧ τ v ≠ b) :
    liftTour a b τ m (.inl v) = .inl ⟨τ v, h⟩ := by
  simp [liftTour, h.1, h.2]

theorem liftTour_a (τ : I.V → I.E) (m : Bool) (v : I.V) (h : τ v = a) :
    liftTour a b τ m (.inl v) = .inr 0 := by
  simp [liftTour, h]

theorem liftTour_b (hab : a ≠ b) (τ : I.V → I.E) (m : Bool) (v : I.V) (h : τ v = b) :
    liftTour a b τ m (.inl v) = .inr 2 := by
  simp [liftTour, h, Ne.symm hab]

theorem liftTour_inr (τ : I.V → I.E) (m : Bool) (i : Fin 8) :
    liftTour a b τ m (.inr i) = .inr (modeArc m i) := rfl

theorem realize_of_tour (hab : a ≠ b) (hX : (a, b) ∈ I.X) (τ : I.V → I.E) (hτ : I.Valid τ) :
    (I.realize a b).HasTour := by
  obtain ⟨htl, hbij, horb, hxor⟩ := hτ
  have hab' := hxor _ hX
  simp only at hab'
  let m : Bool := decide (I.Used τ a)
  let τ' := liftTour a b τ m
  let f := (I.realize a b).hd ∘ τ'
  have hf : ∀ x, f x = (I.realize a b).hd (τ' x) := fun x => rfl
  have htl' : ∀ x, (I.realize a b).tl (τ' x) = x := by
    rintro (v | i)
    · by_cases ha : τ v = a
      · show _ = _; rw [show τ' (.inl v) = .inr 0 from liftTour_a a b τ m v ha, r_tl_ext a b 0 rfl]
        simp only [if_true]; rw [← ha, htl]
      by_cases hb : τ v = b
      · rw [show τ' (.inl v) = .inr 2 from liftTour_b a b hab τ m v hb, r_tl_ext a b 2 rfl]
        simp only [show (2 : Fin 14) ≠ 0 by decide, if_false]; rw [← hb, htl]
      · rw [show τ' (.inl v) = _ from liftTour_inl a b τ m v ⟨ha, hb⟩]
        show Sum.inl (I.tl (τ v)) = _; rw [htl]
    · rw [show τ' (.inr i) = _ from liftTour_inr a b τ m i]
      exact r_tl_inr' a b _ i (modeArc_tl m i)
  have finl : ∀ v (h : τ v ≠ a ∧ τ v ≠ b), f (.inl v) = .inl (I.hd (τ v)) := by
    intro v h; refine (hf _).trans ?_; rw [show τ' (.inl v) = _ from liftTour_inl a b τ m v h]
  have fa : ∀ v, τ v = a → f (.inl v) = .inr 0 := by
    intro v h; refine (hf _).trans ?_; rw [show τ' (.inl v) = _ from liftTour_a a b τ m v h]; exact r_hd_inr' a b 0 0 rfl
  have fb : ∀ v, τ v = b → f (.inl v) = .inr 7 := by
    intro v h; refine (hf _).trans ?_; rw [show τ' (.inl v) = _ from liftTour_b a b hab τ m v h]; exact r_hd_inr' a b 2 7 rfl
  have fr : ∀ i, f (.inr i) = (I.realize a b).hd (.inr (modeArc m i)) := fun i => rfl
  have Tt : m = true → (f (.inr 0) = .inr 4 ∧ f (.inr 1) = .inr 2 ∧ f (.inr 2) = .inr 6 ∧ f (.inr 3) = .inl (I.hd a) ∧ f (.inr 4) = .inr 5 ∧ f (.inr 5) = .inr 1 ∧ f (.inr 6) = .inr 7 ∧ f (.inr 7) = .inr 3) := by
    intro hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (I.realize a b).hd (.inr (modeArc m 0)) = _; rw [hm]
      rw [show modeArc true 0 = 10 by decide]; exact r_hd_inr' a b 10 4 rfl
    · show (I.realize a b).hd (.inr (modeArc m 1)) = _; rw [hm]
      rw [show modeArc true 1 = 5 by decide]; exact r_hd_inr' a b 5 2 rfl
    · show (I.realize a b).hd (.inr (modeArc m 2)) = _; rw [hm]
      rw [show modeArc true 2 = 12 by decide]; exact r_hd_inr' a b 12 6 rfl
    · show (I.realize a b).hd (.inr (modeArc m 3)) = _; rw [hm]
      rw [show modeArc true 3 = 1 by decide, r_hd_ext a b 1 rfl]; simp only [if_true]
    · show (I.realize a b).hd (.inr (modeArc m 4)) = _; rw [hm]
      rw [show modeArc true 4 = 7 by decide]; exact r_hd_inr' a b 7 5 rfl
    · show (I.realize a b).hd (.inr (modeArc m 5)) = _; rw [hm]
      rw [show modeArc true 5 = 11 by decide]; exact r_hd_inr' a b 11 1 rfl
    · show (I.realize a b).hd (.inr (modeArc m 6)) = _; rw [hm]
      rw [show modeArc true 6 = 9 by decide]; exact r_hd_inr' a b 9 7 rfl
    · show (I.realize a b).hd (.inr (modeArc m 7)) = _; rw [hm]
      rw [show modeArc true 7 = 13 by decide]; exact r_hd_inr' a b 13 3 rfl
  have Tf : m = false → (f (.inr 0) = .inr 4 ∧ f (.inr 1) = .inr 0 ∧ f (.inr 2) = .inr 6 ∧ f (.inr 3) = .inr 2 ∧ f (.inr 4) = .inl (I.hd b) ∧ f (.inr 5) = .inr 1 ∧ f (.inr 6) = .inr 5 ∧ f (.inr 7) = .inr 3) := by
    intro hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (I.realize a b).hd (.inr (modeArc m 0)) = _; rw [hm]
      rw [show modeArc false 0 = 10 by decide]; exact r_hd_inr' a b 10 4 rfl
    · show (I.realize a b).hd (.inr (modeArc m 1)) = _; rw [hm]
      rw [show modeArc false 1 = 4 by decide]; exact r_hd_inr' a b 4 0 rfl
    · show (I.realize a b).hd (.inr (modeArc m 2)) = _; rw [hm]
      rw [show modeArc false 2 = 12 by decide]; exact r_hd_inr' a b 12 6 rfl
    · show (I.realize a b).hd (.inr (modeArc m 3)) = _; rw [hm]
      rw [show modeArc false 3 = 6 by decide]; exact r_hd_inr' a b 6 2 rfl
    · show (I.realize a b).hd (.inr (modeArc m 4)) = _; rw [hm]
      rw [show modeArc false 4 = 3 by decide, r_hd_ext a b 3 rfl]
      simp only [show (3 : Fin 14) ≠ 1 by decide, if_false]
    · show (I.realize a b).hd (.inr (modeArc m 5)) = _; rw [hm]
      rw [show modeArc false 5 = 11 by decide]; exact r_hd_inr' a b 11 1 rfl
    · show (I.realize a b).hd (.inr (modeArc m 6)) = _; rw [hm]
      rw [show modeArc false 6 = 8 by decide]; exact r_hd_inr' a b 8 5 rfl
    · show (I.realize a b).hd (.inr (modeArc m 7)) = _; rw [hm]
      rw [show modeArc false 7 = 13 by decide]; exact r_hd_inr' a b 13 3 rfl
  have hmA : m = true ↔ I.Used τ a := by simp [m]
  have useA : ∀ v, τ v = a → m = true := fun v h => hmA.2 (by
    show τ (I.tl a) = a; rw [← h, htl])
  have useB : ∀ v, τ v = b → m = false := fun v h => by
    have hb : I.Used τ b := by show τ (I.tl b) = b; rw [← h, htl]
    cases hm : m
    · rfl
    · exact absurd hb (hab'.1 (hmA.1 hm))
  have step : ∀ v, ∃ k, f^[k] (.inl v) = .inl (I.hd (τ v)) := by
    intro v
    by_cases ha : τ v = a
    · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := Tt (useA v ha)
      refine ⟨9, ?_⟩
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, fa v ha, t0, t4, t5, t1,
        t2, t6, t7, t3, ha]
    by_cases hb : τ v = b
    · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := Tf (useB v hb)
      refine ⟨9, ?_⟩
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, fb v hb, t7, t3, t2, t6,
        t5, t1, t0, t4, hb]
    · exact ⟨1, by simp only [Function.iterate_one]; exact finl v ⟨ha, hb⟩⟩
  have iter : ∀ j v, ∃ K, f^[K] (.inl v) = .inl ((I.hd ∘ τ)^[j] v) := by
    intro j; induction j with
    | zero => intro v; exact ⟨0, rfl⟩
    | succ j ih =>
      intro v
      obtain ⟨k, hk⟩ := step v
      obtain ⟨K, hK⟩ := ih (I.hd (τ v))
      exact ⟨K + k, by rw [Function.iterate_add_apply, hk, hK, Function.iterate_succ_apply]; rfl⟩
  have horb' : ∀ x y, ∃ k : ℕ, f^[k] x = y := by
    apply orbit_of_parts f (Set.range Sum.inl)
    · rintro (v | i)
      · exact ⟨0, v, rfl⟩
      · cases hm : m
        · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := Tf hm
          fin_cases i
          · exact ⟨2, I.hd b, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t0, t4]⟩
          · exact ⟨3, I.hd b, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t1, t0, t4]⟩
          · exact ⟨6, I.hd b, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t2, t6, t5, t1, t0, t4]⟩
          · exact ⟨7, I.hd b, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t3, t2, t6, t5, t1, t0, t4]⟩
          · exact ⟨1, I.hd b, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t4]⟩
          · exact ⟨4, I.hd b, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t5, t1, t0, t4]⟩
          · exact ⟨5, I.hd b, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t6, t5, t1, t0, t4]⟩
          · exact ⟨8, I.hd b, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t7, t3, t2, t6, t5, t1, t0, t4]⟩
        · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := Tt hm
          fin_cases i
          · exact ⟨8, I.hd a, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t0, t4, t5, t1, t2, t6, t7, t3]⟩
          · exact ⟨5, I.hd a, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t1, t2, t6, t7, t3]⟩
          · exact ⟨4, I.hd a, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t2, t6, t7, t3]⟩
          · exact ⟨1, I.hd a, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t3]⟩
          · exact ⟨7, I.hd a, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t4, t5, t1, t2, t6, t7, t3]⟩
          · exact ⟨6, I.hd a, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t5, t1, t2, t6, t7, t3]⟩
          · exact ⟨3, I.hd a, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t6, t7, t3]⟩
          · exact ⟨2, I.hd a, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [t7, t3]⟩
    · rintro x y ⟨v, rfl⟩ ⟨w, rfl⟩
      obtain ⟨j, hj⟩ := horb v w
      obtain ⟨K, hK⟩ := iter j v
      exact ⟨K, by rw [hK, hj]⟩
    · rintro (v | i) hni
      · exact absurd ⟨v, rfl⟩ hni
      · have tA : ∀ hm : m = true, I.Used τ a := fun hm => hmA.1 hm
        cases hm : m
        · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := Tf hm
          have hb : τ (I.tl b) = b := by
            by_contra hnb
            have h1 := hmA.2 (hab'.2 hnb)
            rw [hm] at h1; cases h1
          refine ⟨.inl (I.tl b), ⟨_, rfl⟩, ?_⟩
          have fs := fb _ hb
          fin_cases i
          · exact ⟨7, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨6, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨3, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨2, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨8, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨5, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨4, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨1, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
        · obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := Tt hm
          have ha : τ (I.tl a) = a := tA hm
          refine ⟨.inl (I.tl a), ⟨_, rfl⟩, ?_⟩
          have fs := fa _ ha
          fin_cases i
          · exact ⟨1, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨4, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨5, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨8, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨2, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨3, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨6, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
          · exact ⟨7, by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]; simp [fs, t0, t1, t2, t3, t4, t5, t6, t7]⟩
  have usedE : ∀ (e : I.E) (h : e ≠ a ∧ e ≠ b),
      (I.realize a b).Used τ' (.inl ⟨e, h⟩) ↔ I.Used τ e := by
    intro e h
    show liftTour a b τ m (.inl (I.tl e)) = .inl ⟨e, h⟩ ↔ τ (I.tl e) = e
    constructor
    · intro he
      by_cases ha : τ (I.tl e) = a
      · rw [liftTour_a a b τ m _ ha] at he; cases he
      by_cases hb : τ (I.tl e) = b
      · rw [liftTour_b a b hab τ m _ hb] at he; cases he
      rw [liftTour_inl a b τ m _ ⟨ha, hb⟩] at he
      exact congrArg Subtype.val (Sum.inl.inj he)
    · intro he
      have h' : τ (I.tl e) ≠ a ∧ τ (I.tl e) ≠ b := by rw [he]; exact h
      rw [liftTour_inl a b τ m _ h']; congr 1; exact Subtype.ext he
  refine ⟨τ', htl', Finite.surjective_iff_bijective.mp (surj_of_orbit f horb'), horb', ?_⟩
  have usedRd : ∀ c, (I.realize a b).Used τ' (I.rd a b c) ↔ I.Used τ c := by
    intro c
    by_cases h : c ≠ a ∧ c ≠ b
    · simp only [rd, dif_pos h]; exact usedE c h
    by_cases hca : c = a
    · subst hca
      simp only [rd, dif_neg h, if_true]
      show liftTour c b τ m (.inr 1) = .inr 5 ↔ _
      rw [liftTour_inr, ← hmA]
      cases m <;> simp [modeArc]
    · have hcb : c = b := by by_contra hcb; exact h ⟨hca, hcb⟩
      subst hcb
      simp only [rd, dif_neg h, if_neg hca]
      show liftTour a c τ m (.inr 6) = .inr 8 ↔ _
      rw [liftTour_inr]
      have : I.Used τ c ↔ m = false := by
        rw [← Bool.not_eq_true, hmA]; exact ⟨fun h1 h2 => hab'.1 h2 h1, fun h1 => by
          by_contra h3; exact h1 (hab'.2 h3)⟩
      rw [this]; cases m <;> simp [modeArc]
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  rw [usedRd, usedRd]
  exact hxor p (List.mem_filter.1 hp).1

/-- **Realization lemma.** Replacing an XOR pair by a ladder preserves the existence of a tour. -/
theorem realize_iff (hab : a ≠ b) (hX : (a, b) ∈ I.X) :
    I.HasTour ↔ (I.realize a b).HasTour :=
  ⟨fun ⟨τ, hτ⟩ => realize_of_tour a b hab hX τ hτ, fun ⟨τ', hτ'⟩ => tour_of_realize a b hab τ' hτ'⟩

/-- thread the XOR pair `(p, q)` through a doubled copy of the forced arc `r` -/
abbrev thread (r p q : I.E) : Inst where
  V := I.V
  E := I.E ⊕ Unit
  tl := fun e => match e with
    | .inl e => I.tl e
    | .inr _ => I.tl r
  hd := fun e => match e with
    | .inl e => I.hd e
    | .inr _ => I.hd r
  X := I.X.flatMap (fun pr => if pr = (p, q) then [(.inl p, .inl r), (.inr (), .inl q)]
    else [(.inl pr.1, .inl pr.2)])

variable (r p q : I.E)

theorem thread_iff (hr : ∀ e, I.tl e = I.tl r → e = r) (hpq : (p, q) ∈ I.X)
    (hrX : ∀ pr ∈ I.X, pr.1 ≠ r ∧ pr.2 ≠ r) :
    I.HasTour ↔ (I.thread r p q).HasTour := by
  have hpr0 : p ≠ r := (hrX _ hpq).1
  have hqr : q ≠ r := (hrX _ hpq).2
  constructor
  · rintro ⟨τ, htl, hbij, horb, hxor⟩
    have hτr : τ (I.tl r) = r := hr _ (htl _)
    have hpq' := hxor _ hpq
    simp only at hpq'
    let τ' : I.V → I.E ⊕ Unit := fun v =>
      if v = I.tl r then (if I.Used τ p then .inr () else .inl r) else .inl (τ v)
    have hs : ∀ v, (I.thread r p q).hd (τ' v) = I.hd (τ v) := by
      intro v; simp only [τ']
      split_ifs with h1 h2
      · subst h1; simp [hτr]
      · subst h1; simp [hτr]
      · rfl
    have hfun : (I.thread r p q).hd ∘ τ' = I.hd ∘ τ := funext hs
    refine ⟨τ', fun v => ?_, hfun ▸ hbij, hfun ▸ horb, ?_⟩
    · simp only [τ']; split_ifs with h1 h2
      · exact h1.symm
      · exact h1.symm
      · exact htl v
    · -- used arcs of the threaded tour
      have uL : ∀ e, e ≠ r → ((I.thread r p q).Used τ' (.inl e) ↔ I.Used τ e) := by
        intro e he
        show τ' (I.tl e) = .inl e ↔ τ (I.tl e) = e
        simp only [τ']
        split_ifs with h1 h2
        · have := hr e h1; exact absurd this he
        · have := hr e h1; exact absurd this he
        · exact ⟨fun h => Sum.inl.inj h, fun h => by rw [h]⟩
      have uR : (I.thread r p q).Used τ' (.inl r) ↔ ¬ I.Used τ p := by
        show τ' (I.tl r) = .inl r ↔ _
        simp only [τ', if_true]; split_ifs with h <;> simp [h]
      have uR' : (I.thread r p q).Used τ' (.inr ()) ↔ I.Used τ p := by
        show τ' (I.tl r) = .inr () ↔ _
        simp only [τ', if_true]; split_ifs with h <;> simp [h]
      intro pr hpr
      obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.1 hpr
      by_cases hxe : x = (p, q)
      · subst hxe
        simp only [if_true, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpx
        rcases hpx with rfl | rfl
        · simp only; rw [uL p hpr0, uR]; tauto
        · simp only; rw [uR', uL q hqr]; exact hpq'
      · simp only [hxe, if_false, List.mem_singleton] at hpx
        subst hpx
        obtain ⟨h1, h2⟩ := hrX x hx
        simp only; rw [uL _ h1, uL _ h2]; exact hxor x hx
  · rintro ⟨τ', htl, hbij, horb, hxor⟩
    let τ : I.V → I.E := fun v => match τ' v with
      | .inl e => e
      | .inr _ => r
    have hτl : ∀ v e, τ' v = .inl e → τ v = e := by intro v e h; simp only [τ, h]
    have hτr : ∀ v, τ' v = .inr () → τ v = r := by intro v h; simp only [τ, h]
    have hs : ∀ v, I.hd (τ v) = (I.thread r p q).hd (τ' v) := by
      intro v; rcases h : τ' v with e | u
      · rw [hτl v e h]
      · cases u; rw [hτr v h]
    have htl0 : ∀ v, I.tl (τ v) = v := by
      intro v; have := htl v; rcases h : τ' v with e | u
      · rw [hτl v e h]; rw [h] at this; exact this
      · cases u; rw [hτr v h]; rw [h] at this; exact this
    have hfun : I.hd ∘ τ = (I.thread r p q).hd ∘ τ' := funext hs
    -- at the tail of `r` the tour uses `r` or its copy
    have hat : τ' (I.tl r) = .inl r ∨ τ' (I.tl r) = .inr () := by
      have := htl (I.tl r)
      rcases h : τ' (I.tl r) with e | u
      · left; rw [h] at this; rw [hr e this]
      · right; cases u; rfl
    have uL : ∀ e, e ≠ r → (I.Used τ e ↔ (I.thread r p q).Used τ' (.inl e)) := by
      intro e he
      show τ (I.tl e) = e ↔ τ' (I.tl e) = .inl e
      constructor
      · intro h
        rcases h' : τ' (I.tl e) with e' | u
        · rw [hτl _ e' h'] at h; rw [h]
        · cases u; rw [hτr _ h'] at h; exact absurd h.symm he
      · intro h; exact hτl _ _ h
    refine ⟨τ, htl0, hfun ▸ hbij, hfun ▸ horb, fun pr hpr => ?_⟩
    by_cases hxe : pr = (p, q)
    · subst hxe
      simp only
      have h1 := hxor (.inl p, .inl r) (List.mem_flatMap.2 ⟨(p, q), hpq, by simp⟩)
      have h2 := hxor (.inr (), .inl q) (List.mem_flatMap.2 ⟨(p, q), hpq, by simp⟩)
      simp only at h1 h2
      rw [uL p hpr0, uL q hqr]
      have h3 : (I.thread r p q).Used τ' (.inl r) ↔ ¬ (I.thread r p q).Used τ' (.inr ()) := by
        show τ' (I.tl r) = .inl r ↔ ¬ τ' (I.tl r) = .inr ()
        rcases hat with h | h <;> rw [h] <;> simp
      tauto
    · have hm : ((.inl pr.1, .inl pr.2) : (I.thread r p q).E × (I.thread r p q).E) ∈
          (I.thread r p q).X := List.mem_flatMap.2 ⟨pr, hpr, by simp [hxe]⟩
      obtain ⟨h1, h2⟩ := hrX pr hpr
      rw [uL _ h1, uL _ h2]
      exact hxor _ hm

/-- the arc relation of an instance -/
def arcRel (v w : I.V) : Prop := ∃ e, I.tl e = v ∧ I.hd e = w

/-- without XOR pairs, a tour is a single-orbit successor permutation along arcs -/
theorem hasTour_iff_dhc (hX : I.X = []) :
    I.HasTour ↔ ∃ σ : Equiv.Perm I.V, (∀ v, I.arcRel v (σ v)) ∧ ∀ v w, ∃ k : ℕ, (σ ^ k) v = w := by
  constructor
  · rintro ⟨τ, htl, hbij, horb, -⟩
    refine ⟨Equiv.ofBijective _ hbij, fun v => ⟨τ v, htl v, rfl⟩, fun v w => ?_⟩
    obtain ⟨k, hk⟩ := horb v w
    exact ⟨k, by rw [Equiv.Perm.coe_pow]; exact hk⟩
  · rintro ⟨σ, hσ, horb⟩
    choose τ htl hhd using hσ
    have hf : I.hd ∘ τ = σ := funext hhd
    refine ⟨τ, htl, hf ▸ σ.bijective, fun v w => ?_, by simp [hX]⟩
    obtain ⟨k, hk⟩ := horb v w
    exact ⟨k, by rw [hf, ← Equiv.Perm.coe_pow]; exact hk⟩

end Inst
end PlanarHC

-- ===== Base =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
open Classical

/-- A padded CNF: `J` clauses of exactly `M` literals over `n` variables (literal = sign, variable). -/
structure PCNF where
  n : ℕ
  J : ℕ
  M : ℕ
  hM : 0 < M
  lit : Fin J → Fin M → Bool × Fin n

namespace PCNF
variable (F : PCNF)

def litTrue (a : Fin F.n → Bool) (j : Fin F.J) (k : Fin F.M) : Prop :=
  (F.lit j k).1 = a (F.lit j k).2

def Sat : Prop := ∃ a : Fin F.n → Bool, ∀ j, ∃ k, F.litTrue a j k

/-- position of occurrence `(j,k)` on the clause column -/
def pos (j : Fin F.J) (k : Fin F.M) : Fin (F.J * F.M + 1) :=
  ⟨j * F.M + k, by
    have := j.isLt; have := k.isLt
    have : j.1 * F.M + k.1 < F.J * F.M := by nlinarith
    omega⟩

def pos1 (j : Fin F.J) (k : Fin F.M) : Fin (F.J * F.M + 1) :=
  ⟨j * F.M + k + 1, by
    have := j.isLt; have := k.isLt
    have : j.1 * F.M + k.1 < F.J * F.M := by nlinarith
    omega⟩

/-- vertices: variable column, clause column, loop vertices `d`, `e` -/
abbrev BV := Fin (2 * F.n + 1) ⊕ Fin (F.J * F.M + 1) ⊕ (Fin F.J × Fin F.M) ⊕ (Fin F.J × Fin F.M)

/-- arcs: ovals `(i, o, lane)`, two connectors, slot arcs `(j,k,t)`, loop arcs `(j,k,t)` -/
abbrev BE := (Fin F.n × Fin 2 × Fin 2) ⊕ Fin 2 ⊕ (Fin F.J × Fin F.M × Fin 4) ⊕ (Fin F.J × Fin F.M × Fin 2)

def vc (t : ℕ) (h : t < 2 * F.n + 1) : F.BV := .inl ⟨t, h⟩
def sv (p : Fin (F.J * F.M + 1)) : F.BV := .inr (.inl p)
def dv (j : Fin F.J) (k : Fin F.M) : F.BV := .inr (.inr (.inl (j, k)))
def ev (j : Fin F.J) (k : Fin F.M) : F.BV := .inr (.inr (.inr (j, k)))

/-- cyclic predecessor inside a clause -/
def kprev (k : Fin F.M) : Fin F.M := ⟨(k + F.M - 1) % F.M, Nat.mod_lt _ F.hM⟩
def knext (k : Fin F.M) : Fin F.M := ⟨(k + 1) % F.M, Nat.mod_lt _ F.hM⟩

def tl : F.BE → F.BV
  | .inl (i, o, _) => .inl ⟨2 * i + o, by have := i.isLt; have := o.isLt; omega⟩
  | .inr (.inl c) => if c = 0 then .inl ⟨2 * F.n, by omega⟩ else .inr (.inl (Fin.last _))
  | .inr (.inr (.inl (j, k, t))) => if t = 3 then F.ev j k else F.sv (F.pos j k)
  | .inr (.inr (.inr (j, k, t))) => if t = 0 then F.ev j k else F.dv j (F.knext k)

def hd : F.BE → F.BV
  | .inl (i, o, _) => .inl ⟨2 * i + o + 1, by have := i.isLt; have := o.isLt; omega⟩
  | .inr (.inl c) => if c = 0 then .inr (.inl 0) else .inl ⟨0, by omega⟩
  | .inr (.inr (.inl (j, k, t))) => if t = 2 then F.dv j k else F.sv (F.pos1 j k)
  | .inr (.inr (.inr (j, k, t))) => if t = 0 then F.dv j k else F.ev j k

def oval (i : Fin F.n) (o lane : Fin 2) : F.BE := .inl (i, o, lane)
def slot (j : Fin F.J) (k : Fin F.M) (t : Fin 4) : F.BE := .inr (.inr (.inl (j, k, t)))

/-- the port of an occurrence: in-lane of oval 0 (positive) or oval 1 (negative) -/
def port (j : Fin F.J) (k : Fin F.M) : F.BE :=
  F.oval (F.lit j k).2 (if (F.lit j k).1 then 0 else 1) 0

def XL : List (F.BE × F.BE) :=
  (List.finRange F.n).map (fun i => (F.oval i 0 1, F.oval i 1 1)) ++
    (List.finRange F.J).flatMap (fun j => (List.finRange F.M).map (fun k => (F.slot j k 0, F.port j k)))

theorem pos_inj {j j' : Fin F.J} {k k' : Fin F.M} (h : F.pos j k = F.pos j' k') : j = j' ∧ k = k' := by
  simp only [pos, Fin.mk.injEq] at h
  have hk := k.isLt; have hk' := k'.isLt
  have h1 : (j.1 * F.M + k.1) / F.M = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ F.hM, Nat.div_eq_of_lt hk, zero_add]
  have h2 : (j'.1 * F.M + k'.1) / F.M = j'.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ F.hM, Nat.div_eq_of_lt hk', zero_add]
  have hj : j.1 = j'.1 := by rw [← h1, ← h2, h]
  refine ⟨Fin.ext hj, Fin.ext ?_⟩
  rw [hj] at h; omega

theorem pos_ne_last (j : Fin F.J) (k : Fin F.M) : F.pos j k ≠ Fin.last _ := by
  simp only [pos, Fin.last, ne_eq, Fin.mk.injEq]
  have := j.isLt; have := k.isLt
  have : j.1 * F.M + k.1 < F.J * F.M := by nlinarith
  omega

theorem knext_kprev (k : Fin F.M) : F.knext (F.kprev k) = k := by
  simp only [knext, kprev, Fin.ext_iff]
  have := k.isLt
  rcases Nat.eq_zero_or_pos k.1 with h | h
  · rw [h]; simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : F.M - 1 < F.M), Nat.sub_add_cancel F.hM, Nat.mod_self]
  · rw [show k.1 + F.M - 1 = (k.1 - 1) + F.M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k.1 - 1 < F.M), Nat.sub_add_cancel h, Nat.mod_eq_of_lt k.isLt]

theorem knext_inj {k k' : Fin F.M} (h : F.knext k = F.knext k') : k = k' := by
  simp only [knext, Fin.mk.injEq] at h
  have := k.isLt; have := k'.isLt
  apply Fin.ext
  rcases Nat.lt_or_ge (k.1 + 1) F.M with h1 | h1 <;> rcases Nat.lt_or_ge (k'.1 + 1) F.M with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show k'.1 + 1 = F.M by omega, Nat.mod_self] at h; omega
  · rw [show k.1 + 1 = F.M by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
  · omega

def loopArc (j : Fin F.J) (k : Fin F.M) (t : Fin 2) : F.BE := .inr (.inr (.inr (j, k, t)))

theorem tl_dv (e : F.BE) (j : Fin F.J) (k : Fin F.M) :
    F.tl e = F.dv j k ↔ e = F.loopArc j (F.kprev k) 1 := by
  constructor
  · intro h
    rcases e with ⟨i, o, l⟩ | c | ⟨j', k', t⟩ | ⟨j', k', t⟩
    · simp [tl, dv] at h
    · simp only [tl, dv] at h; split_ifs at h <;> simp at h
    · simp only [tl, dv, ev, sv] at h; split_ifs at h <;> simp at h
    · simp only [tl, dv, ev] at h
      split_ifs at h with ht
      · simp at h
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, hk⟩ := h
        have : k' = F.kprev k := F.knext_inj (by rw [hk, knext_kprev])
        subst this
        have : t = 1 := by fin_cases t <;> simp_all
        subst this; rfl
  · rintro rfl; simp [tl, loopArc, dv, knext_kprev]

theorem tl_ev (e : F.BE) (j : Fin F.J) (k : Fin F.M) :
    F.tl e = F.ev j k ↔ e = F.slot j k 3 ∨ e = F.loopArc j k 0 := by
  constructor
  · intro h
    rcases e with ⟨i, o, l⟩ | c | ⟨j', k', t⟩ | ⟨j', k', t⟩
    · simp [tl, ev] at h
    · simp only [tl, ev] at h; split_ifs at h <;> simp at h
    · simp only [tl, ev, sv] at h
      split_ifs at h with ht
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; subst ht; left; rfl
      · simp at h
    · simp only [tl, ev, dv] at h
      split_ifs at h with ht
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; subst ht; right; rfl
      · simp at h
  · rintro (rfl | rfl) <;> simp [tl, slot, loopArc]

theorem tl_sv (e : F.BE) (j : Fin F.J) (k : Fin F.M) :
    F.tl e = F.sv (F.pos j k) ↔ e = F.slot j k 0 ∨ e = F.slot j k 1 ∨ e = F.slot j k 2 := by
  constructor
  · intro h
    rcases e with ⟨i, o, l⟩ | c | ⟨j', k', t⟩ | ⟨j', k', t⟩
    · simp [tl, sv] at h
    · simp only [tl, sv] at h
      split_ifs at h <;>
        first
        | (simp at h; done)
        | (simp only [Sum.inr.injEq, Sum.inl.injEq] at h; exact absurd h.symm (F.pos_ne_last j k))
    · simp only [tl, sv, ev] at h
      split_ifs at h with ht
      · simp at h
      · simp only [Sum.inr.injEq, Sum.inl.injEq] at h
        obtain ⟨rfl, rfl⟩ := F.pos_inj h
        fin_cases t
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · simp at ht
    · simp only [tl, dv, ev, sv] at h; split_ifs at h <;> simp at h
  · rintro (rfl | rfl | rfl) <;> simp [tl, slot]

theorem tl_oval (e : F.BE) (i : Fin F.n) (o : Fin 2) :
    F.tl e = F.tl (F.oval i o 0) ↔ e = F.oval i o 0 ∨ e = F.oval i o 1 := by
  constructor
  · intro h
    rcases e with ⟨i', o', l⟩ | c | ⟨j', k', t⟩ | ⟨j', k', t⟩
    · simp only [tl, oval, Sum.inl.injEq, Fin.mk.injEq] at h
      have := i.isLt; have := i'.isLt; have := o.isLt; have := o'.isLt
      have hi : i' = i := Fin.ext (by omega)
      have ho : o' = o := Fin.ext (by omega)
      subst hi; subst ho
      fin_cases l
      · left; rfl
      · right; rfl
    · simp only [tl, oval] at h
      split_ifs at h with hc <;>
        first
        | (simp at h; done)
        | (simp only [Sum.inl.injEq, Fin.mk.injEq] at h; have := i.isLt; have := o.isLt; omega)
    · simp only [tl, oval, ev, sv] at h; split_ifs at h <;> simp at h
    · simp only [tl, oval, ev, dv] at h; split_ifs at h <;> simp at h
  · rintro (rfl | rfl) <;> rfl

/-- the base instance -/
abbrev base : Inst where
  V := F.BV
  E := F.BE
  tl := F.tl
  hd := F.hd
  X := F.XL

theorem mem_XL_primary (i : Fin F.n) : (F.oval i 0 1, F.oval i 1 1) ∈ F.XL :=
  List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)

theorem mem_XL_link (j : Fin F.J) (k : Fin F.M) : (F.slot j k 0, F.port j k) ∈ F.XL :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_finRange j,
    List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩⟩)

theorem sat_of_tour (h : F.base.HasTour) : F.Sat := by
  obtain ⟨τ, htl, hbij, horb, hxor⟩ := h
  let a : Fin F.n → Bool := fun i => decide (F.base.Used τ (F.oval i 0 0))
  -- lanes
  have lane : ∀ i o, F.base.Used τ (F.oval i o 0) ↔ ¬ F.base.Used τ (F.oval i o 1) := by
    intro i o
    show τ (F.tl (F.oval i o 0)) = F.oval i o 0 ↔ ¬ τ (F.tl (F.oval i o 1)) = F.oval i o 1
    have h1 : F.tl (F.oval i o 1) = F.tl (F.oval i o 0) := rfl
    rw [h1]
    rcases (F.tl_oval _ i o).1 (htl (F.tl (F.oval i o 0))) with h | h <;> rw [h] <;> simp [oval]
  have hprim := fun i => hxor _ (F.mem_XL_primary i)
  have hport : ∀ j k, F.base.Used τ (F.port j k) ↔ F.litTrue a j k := by
    intro j k
    simp only [port, litTrue, a]
    set v := (F.lit j k).2
    rcases (F.lit j k).1 with _ | _
    · simp only [Bool.false_eq_true, if_false]
      have hp := hprim v
      simp only at hp
      have e1 := lane v 1
      have e0 := lane v 0
      rw [eq_comm, decide_eq_false_iff_not]
      tauto
    · simp only [if_true]
      rw [eq_comm, decide_eq_true_iff]
  have hlink := fun j k => hxor _ (F.mem_XL_link j k)
  refine ⟨a, fun j => ?_⟩
  by_contra hno
  push Not at hno
  -- every slot of clause `j` uses its `l`-arc
  have hl : ∀ k, τ (F.sv (F.pos j k)) = F.slot j k 0 := by
    intro k
    have := (hlink j k).2 (fun hu => hno k ((hport j k).1 hu))
    exact this
  let σ : Equiv.Perm F.BV := Equiv.ofBijective _ hbij
  have hσ : ∀ v, σ v = F.hd (τ v) := fun v => rfl
  have horb' : ∀ v w, ∃ k : ℕ, (σ ^ k) v = w := fun v w => by
    obtain ⟨k, hk⟩ := horb v w; exact ⟨k, by rw [Equiv.Perm.coe_pow]; exact hk⟩
  let S : Set F.BV := {x | (∃ k, x = F.dv j k) ∨ (∃ k, x = F.ev j k)}
  have hS : ∀ x ∈ S, σ x ∈ S := by
    rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · have := (F.tl_dv _ j k).1 (htl _)
      right; exact ⟨F.kprev k, by rw [hσ, this]; simp [hd, loopArc]⟩
    · rcases (F.tl_ev _ j k).1 (htl _) with h3 | h0
      · exfalso
        have e1 : σ (F.ev j k) = σ (F.sv (F.pos j k)) := by
          rw [hσ, hσ, h3, hl k]; simp [hd, slot]
        have := σ.injective e1
        simp [ev, sv] at this
      · left; exact ⟨k, by rw [hσ, h0]; simp [hd, loopArc]⟩
  have := closed_all σ horb' S hS (s := F.dv j ⟨0, F.hM⟩) (Or.inl ⟨_, rfl⟩) (F.sv 0)
  rcases this with ⟨k, hk⟩ | ⟨k, hk⟩ <;> simp [sv, dv, ev] at hk

theorem kprev_iter (k : Fin F.M) (t : ℕ) : (F.kprev^[t] k).1 = (k.1 + t * (F.M - 1)) % F.M := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', kprev]
    simp only [ih]
    rw [show k.1 + (t + 1) * (F.M - 1) = (k.1 + t * (F.M - 1)) + (F.M - 1) by ring]
    rw [show (k.1 + t * (F.M - 1)) % F.M + F.M - 1 = (k.1 + t * (F.M - 1)) % F.M + (F.M - 1) by
      have := F.hM; omega]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem kprev_iter_ne (k : Fin F.M) (t : ℕ) (h0 : 0 < t) (ht : t < F.M) : F.kprev^[t] k ≠ k := by
  intro h
  have h1 := congrArg Fin.val h
  rw [kprev_iter] at h1
  -- (k + t*(M-1)) ≡ k (mod M) ⇒ M ∣ t*(M-1) ⇒ M ∣ t
  have hm := F.hM
  have h2 : (k.1 + t * (F.M - 1)) % F.M = k.1 % F.M := by rw [h1, Nat.mod_eq_of_lt k.isLt]
  have h3 : F.M ∣ t * (F.M - 1) := by
    have := (Nat.ModEq.add_left_cancel' k.1 (show k.1 + t * (F.M - 1) ≡ k.1 + 0 [MOD F.M] by
      simpa [Nat.ModEq] using h2))
    exact Nat.modEq_zero_iff_dvd.1 this
  have h4 : F.M ∣ t * (F.M - 1) + t := by
    rw [show t * (F.M - 1) + t = t * F.M by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]]
    exact Dvd.intro_left t rfl
  have h5 : F.M ∣ t := (Nat.dvd_add_right h3).1 h4
  exact absurd (Nat.le_of_dvd h0 h5) (by omega)

theorem kprev_iter_M (k : Fin F.M) : F.kprev^[F.M] k = k := by
  apply Fin.ext; rw [kprev_iter]
  rw [show k.1 + F.M * (F.M - 1) = k.1 + (F.M - 1) * F.M by ring, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt k.isLt]

theorem kprev_iter_surj (k k' : Fin F.M) : ∃ t < F.M, F.kprev^[t] k = k' := by
  let g : Fin F.M → Fin F.M := fun t => F.kprev^[t.1] k
  have hinj : Function.Injective g := by
    intro t1 t2 h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hlt
    · have : F.kprev^[t2.1 - t1.1] (F.kprev^[t1.1] k) = F.kprev^[t1.1] k := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact h.symm
      exact F.kprev_iter_ne _ _ (by omega) (by have := t2.isLt; omega) this
    · have : F.kprev^[t1.1 - t2.1] (F.kprev^[t2.1] k) = F.kprev^[t2.1] k := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact h
      exact F.kprev_iter_ne _ _ (by omega) (by have := t1.isLt; omega) this
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.1 hinj) k'
  exact ⟨t.1, t.isLt, ht⟩

def dec (p : Fin (F.J * F.M + 1)) (h : p.1 < F.J * F.M) : Fin F.J × Fin F.M :=
  (⟨p.1 / F.M, (Nat.div_lt_iff_lt_mul F.hM).2 h⟩, ⟨p.1 % F.M, Nat.mod_lt _ F.hM⟩)

theorem pos_dec (p : Fin (F.J * F.M + 1)) (h : p.1 < F.J * F.M) :
    F.pos (F.dec p h).1 (F.dec p h).2 = p := by
  apply Fin.ext; simp only [pos, dec]; rw [Nat.mul_comm]; exact Nat.div_add_mod p.1 F.M

theorem dec_pos (j : Fin F.J) (k : Fin F.M) (h) : F.dec (F.pos j k) h = (j, k) := by
  have e := F.pos_dec (F.pos j k) h
  obtain ⟨h1, h2⟩ := F.pos_inj e
  ext <;> simp [h1, h2]

def conn (c : Fin 2) : F.BE := .inr (.inl c)

/-- the slot arc chosen at occurrence `(j,k)` -/
noncomputable def slotChoice (a : Fin F.n → Bool) (ks : Fin F.J → Fin F.M) (j : Fin F.J) (k : Fin F.M) : Fin 4 :=
  if F.litTrue a j k then (if k = ks j then 2 else 1) else 0

noncomputable def laneChoice (a : Fin F.n → Bool) (i : Fin F.n) (o : Fin 2) : Fin 2 :=
  if (o = 0 ↔ a i = true) then 0 else 1

/-- the tour determined by an assignment and a choice of a true literal per clause -/
noncomputable def tauS (a : Fin F.n → Bool) (ks : Fin F.J → Fin F.M) : F.BV → F.BE
  | .inl ⟨t, _⟩ => if h : t < 2 * F.n then
      F.oval ⟨t / 2, by omega⟩ ⟨t % 2, Nat.mod_lt _ (by decide)⟩
        (F.laneChoice a ⟨t / 2, by omega⟩ ⟨t % 2, Nat.mod_lt _ (by decide)⟩)
      else F.conn 0
  | .inr (.inl p) => if h : p.1 < F.J * F.M then
      F.slot (F.dec p h).1 (F.dec p h).2 (F.slotChoice a ks (F.dec p h).1 (F.dec p h).2)
      else F.conn 1
  | .inr (.inr (.inl (j, k))) => F.loopArc j (F.kprev k) 1
  | .inr (.inr (.inr (j, k))) => if k = ks j then F.slot j k 3 else F.loopArc j k 0

theorem tauS_tl (a : Fin F.n → Bool) (ks : Fin F.J → Fin F.M) (v : F.BV) :
    F.tl (F.tauS a ks v) = v := by
  rcases v with ⟨t, ht⟩ | p | ⟨j, k⟩ | ⟨j, k⟩
  · simp only [tauS]
    split_ifs with h
    · simp only [tl, oval, Sum.inl.injEq, Fin.mk.injEq]; omega
    · simp only [tl, conn, if_true]; congr 1; ext; simp; omega
  · simp only [tauS]
    split_ifs with h
    · simp only [tl, slot, slotChoice]
      split_ifs
      all_goals first
        | (rename_i hh; exact absurd hh (by decide))
        | (simp only [sv, pos_dec])
    · simp only [tl, conn]
      simp only [show (1 : Fin 2) ≠ 0 by decide, if_false]
      congr 2; ext; simp [Fin.last]; omega
  · simp [tauS, tl, loopArc, dv, knext_kprev]
  · simp only [tauS]; split_ifs <;> simp [tl, slot, loopArc, ev]

section Succ
variable (a : Fin F.n → Bool) (ks : Fin F.J → Fin F.M) (hks : ∀ j, F.litTrue a j (ks j))
include hks

noncomputable def fS : F.BV → F.BV := F.hd ∘ F.tauS a ks

omit hks in
theorem fS_vc (t : ℕ) (ht : t < 2 * F.n) :
    F.fS a ks (.inl ⟨t, by omega⟩) = .inl ⟨t + 1, by omega⟩ := by
  simp only [fS, Function.comp, tauS, dif_pos ht, hd, oval, Sum.inl.injEq, Fin.mk.injEq]
  omega

omit hks in
theorem fS_vcn : F.fS a ks (.inl ⟨2 * F.n, by omega⟩) = F.sv 0 := by
  simp [fS, tauS, hd, conn, sv]

omit hks in
theorem fS_last : F.fS a ks (F.sv (Fin.last _)) = .inl ⟨0, by omega⟩ := by
  simp [fS, tauS, hd, conn, sv, Fin.last]

theorem fS_slot (j : Fin F.J) (k : Fin F.M) (hk : k ≠ ks j) :
    F.fS a ks (F.sv (F.pos j k)) = F.sv (F.pos1 j k) := by
  have hlt : (F.pos j k).1 < F.J * F.M := by
    have := j.isLt; have := k.isLt; simp only [pos]; nlinarith
  simp only [fS, Function.comp, sv, tauS, dif_pos hlt, dec_pos, slotChoice, if_neg hk]
  split_ifs <;> simp [hd, slot, sv]

theorem fS_door (j : Fin F.J) : F.fS a ks (F.sv (F.pos j (ks j))) = F.dv j (ks j) := by
  have hlt : (F.pos j (ks j)).1 < F.J * F.M := by
    have := j.isLt; have := (ks j).isLt; simp only [pos]; nlinarith
  simp only [fS, Function.comp, sv, tauS, dif_pos hlt, dec_pos, slotChoice, if_pos (hks j), if_true]
  simp [hd, slot]

omit hks in
theorem fS_d (j : Fin F.J) (k : Fin F.M) : F.fS a ks (F.dv j k) = F.ev j (F.kprev k) := by
  simp [fS, dv, tauS, hd, loopArc, ev]

omit hks in
theorem fS_e (j : Fin F.J) (k : Fin F.M) (hk : k ≠ ks j) : F.fS a ks (F.ev j k) = F.dv j k := by
  simp [fS, ev, tauS, hk, hd, loopArc, dv]

omit hks in
theorem fS_exit (j : Fin F.J) : F.fS a ks (F.ev j (ks j)) = F.sv (F.pos1 j (ks j)) := by
  simp [fS, ev, tauS, hd, slot, sv]

theorem loop_iter (j : Fin F.J) (t : ℕ) (ht : t < F.M) :
    (F.fS a ks)^[2 * t + 1] (F.dv j (ks j)) = F.ev j (F.kprev^[t + 1] (ks j)) ∧
    (t + 1 < F.M → (F.fS a ks)^[2 * t + 2] (F.dv j (ks j)) = F.dv j (F.kprev^[t + 1] (ks j))) := by
  induction t with
  | zero =>
    refine ⟨by simp [F.fS_d], fun h1 => ?_⟩
    rw [show 2 * 0 + 2 = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one, F.fS_d]
    exact F.fS_e a ks j _ (F.kprev_iter_ne (ks j) 1 (by omega) h1)
  | succ t ih =>
    obtain ⟨-, ih2⟩ := ih (by omega)
    have e1 : (F.fS a ks)^[2 * (t + 1) + 1] (F.dv j (ks j)) = F.ev j (F.kprev^[t + 1 + 1] (ks j)) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 2) + 1 by ring, Function.iterate_succ_apply', ih2 ht, F.fS_d,
        ← Function.iterate_succ_apply' F.kprev]
    refine ⟨e1, fun h2 => ?_⟩
    rw [show 2 * (t + 1) + 2 = (2 * (t + 1) + 1) + 1 by ring, Function.iterate_succ_apply', e1]
    exact F.fS_e a ks j _ (F.kprev_iter_ne (ks j) (t + 2) (by omega) h2)

theorem door_iter (j : Fin F.J) :
    (F.fS a ks)^[2 * F.M + 1] (F.sv (F.pos j (ks j))) = F.sv (F.pos1 j (ks j)) := by
  have hM := F.hM
  obtain ⟨h1, -⟩ := F.loop_iter a ks hks j (F.M - 1) (by omega)
  rw [Nat.sub_add_cancel hM, F.kprev_iter_M] at h1
  have key : 2 * F.M + 1 = (2 * (F.M - 1) + 1).succ.succ := by omega
  rw [key, Function.iterate_succ_apply', Function.iterate_succ_apply, F.fS_door a ks hks, h1,
    F.fS_exit]

def NC : ℕ := 2 * F.n + 1 + (F.J * F.M + 1)

def colv (c : ℕ) : F.BV :=
  if h : c ≤ 2 * F.n then .inl ⟨c, by omega⟩
  else if h' : c - (2 * F.n + 1) ≤ F.J * F.M then F.sv ⟨c - (2 * F.n + 1), by omega⟩
  else .inl ⟨0, by omega⟩

omit hks in
theorem colv_sv (p : Fin (F.J * F.M + 1)) : F.colv (2 * F.n + 1 + p.1) = F.sv p := by
  have := p.isLt
  simp only [colv, dif_neg (show ¬ (2 * F.n + 1 + p.1 ≤ 2 * F.n) by omega),
    dif_pos (show 2 * F.n + 1 + p.1 - (2 * F.n + 1) ≤ F.J * F.M by omega)]
  congr 1; ext; simp

theorem stepC (c : ℕ) (hc : c < F.NC) : ∃ k, (F.fS a ks)^[k] (F.colv c) = F.colv ((c + 1) % F.NC) := by
  have hN : F.NC = 2 * F.n + 1 + (F.J * F.M + 1) := rfl
  rcases Nat.lt_trichotomy c (2 * F.n) with h | h | h
  · refine ⟨1, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), Function.iterate_one]
    simp only [colv, dif_pos h.le, dif_pos (show c + 1 ≤ 2 * F.n by omega)]
    exact F.fS_vc a ks c h
  · subst h
    refine ⟨1, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), Function.iterate_one]
    simp only [colv, dif_pos (le_refl _)]
    rw [F.fS_vcn]
    have := F.colv_sv (0 : Fin (F.J * F.M + 1))
    simp only [Fin.val_zero, add_zero] at this
    exact this.symm
  · set p := c - (2 * F.n + 1) with hp
    have hpc : c = 2 * F.n + 1 + p := by omega
    rcases Nat.lt_or_ge p (F.J * F.M) with hlt | hge
    · set jk := F.dec ⟨p, by omega⟩ hlt
      have hpos : F.pos jk.1 jk.2 = ⟨p, by omega⟩ := F.pos_dec _ hlt
      have hcol : F.colv c = F.sv (F.pos jk.1 jk.2) :=
        (congrArg F.colv hpc).trans ((F.colv_sv ⟨p, by omega⟩).trans (congrArg F.sv hpos.symm))
      have hcol1 : F.colv ((c + 1) % F.NC) = F.sv (F.pos1 jk.1 jk.2) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        have : F.pos1 jk.1 jk.2 = ⟨p + 1, by omega⟩ := by
          apply Fin.ext; have := congrArg Fin.val hpos; simp only [pos, pos1] at this ⊢; omega
        rw [this, show c + 1 = 2 * F.n + 1 + (p + 1) by omega]
        exact F.colv_sv ⟨p + 1, by omega⟩
      rw [hcol, hcol1]
      by_cases hk : jk.2 = ks jk.1
      · refine ⟨2 * F.M + 1, ?_⟩
        rw [hk]; exact F.door_iter a ks hks jk.1
      · exact ⟨1, by rw [Function.iterate_one]; exact F.fS_slot a ks hks _ _ hk⟩
    · have hpe : p = F.J * F.M := by omega
      refine ⟨1, ?_⟩
      rw [show (c + 1) % F.NC = 0 by rw [show c + 1 = F.NC by omega, Nat.mod_self],
        Function.iterate_one]
      have : F.colv c = F.sv (Fin.last _) := by
        rw [hpc, hpe]; exact F.colv_sv (Fin.last _)
      rw [this, F.fS_last]
      simp [colv]

theorem reachC (c : ℕ) (hc : c < F.NC) (d : ℕ) :
    ∃ k, (F.fS a ks)^[k] (F.colv c) = F.colv ((c + d) % F.NC) := by
  induction d with
  | zero => exact ⟨0, by rw [Nat.add_zero, Nat.mod_eq_of_lt hc]; rfl⟩
  | succ d ih =>
    obtain ⟨k1, h1⟩ := ih
    obtain ⟨k2, h2⟩ := F.stepC a ks hks ((c + d) % F.NC) (Nat.mod_lt _ (by unfold NC; omega))
    refine ⟨k2 + k1, ?_⟩
    rw [Function.iterate_add_apply, h1, h2]; congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; ring_nf

theorem loop_vertices (j : Fin F.J) (x : F.BV) (hx : (∃ k, x = F.dv j k) ∨ (∃ k, x = F.ev j k)) :
    ∃ s ≤ 2 * F.M, (F.fS a ks)^[s] (F.sv (F.pos j (ks j))) = x := by
  have hM := F.hM
  rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨t, ht, htk⟩ := F.kprev_iter_surj (ks j) k
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · refine ⟨1, by omega, ?_⟩
      rw [Function.iterate_one, F.fS_door a ks hks]; simp at htk; rw [htk]
    · obtain ⟨-, h2⟩ := F.loop_iter a ks hks j (t - 1) (by omega)
      refine ⟨2 * (t - 1) + 2 + 1, by omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_one, F.fS_door a ks hks, h2 (by omega),
        Nat.sub_add_cancel hpos, htk]
  · obtain ⟨t, ht, htk⟩ := F.kprev_iter_surj (ks j) k
    obtain ⟨u, hu1, hu2, huk⟩ : ∃ u, 1 ≤ u ∧ u ≤ F.M ∧ F.kprev^[u] (ks j) = k := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact ⟨F.M, hM, le_refl _, by rw [F.kprev_iter_M]; simpa using htk⟩
      · exact ⟨t, hpos, ht.le, htk⟩
    obtain ⟨h1, -⟩ := F.loop_iter a ks hks j (u - 1) (by omega)
    refine ⟨2 * (u - 1) + 1 + 1, by omega, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_one, F.fS_door a ks hks, h1,
      Nat.sub_add_cancel hu1, huk]

end Succ

theorem used_oval (a : Fin F.n → Bool) (ks : Fin F.J → Fin F.M) (i : Fin F.n) (o l : Fin 2) :
    F.base.Used (F.tauS a ks) (F.oval i o l) ↔ F.laneChoice a i o = l := by
  show F.tauS a ks (F.tl (F.oval i o l)) = F.oval i o l ↔ _
  have hi : (2 * i.1 + o.1) / 2 = i.1 := by have := o.isLt; omega
  have ho : (2 * i.1 + o.1) % 2 = o.1 := by have := o.isLt; omega
  simp only [tl, oval, tauS, dif_pos (show 2 * i.1 + o.1 < 2 * F.n by have := i.isLt; have := o.isLt; omega)]
  have e1 : (⟨(2 * i.1 + o.1) / 2, by omega⟩ : Fin F.n) = i := Fin.ext hi
  have e2 : (⟨(2 * i.1 + o.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = o := Fin.ext ho
  rw [e1, e2]; simp

theorem used_slot (a : Fin F.n → Bool) (ks : Fin F.J → Fin F.M) (j : Fin F.J) (k : Fin F.M) (t : Fin 4)
    (ht : t ≠ 3) :
    F.base.Used (F.tauS a ks) (F.slot j k t) ↔ F.slotChoice a ks j k = t := by
  show F.tauS a ks (F.tl (F.slot j k t)) = F.slot j k t ↔ _
  have hlt : (F.pos j k).1 < F.J * F.M := by
    have := j.isLt; have := k.isLt; simp only [pos]; nlinarith
  simp only [tl, slot, if_neg ht, sv, tauS, dif_pos hlt, dec_pos]
  simp

theorem tour_of_sat (h : F.Sat) : F.base.HasTour := by
  obtain ⟨a, ha⟩ := h
  choose ks hks using ha
  let f := F.fS a ks
  have hf : F.hd ∘ F.tauS a ks = f := rfl
  have horb : ∀ v w, ∃ k : ℕ, f^[k] v = w := by
    apply Inst.orbit_of_parts f (Set.range (fun c : Fin F.NC => F.colv c))
    · rintro (⟨t, ht⟩ | p | ⟨j, k⟩ | ⟨j, k⟩)
      · refine ⟨0, ⟨⟨t, by unfold NC; omega⟩, ?_⟩⟩
        simp [colv, show t ≤ 2 * F.n by omega]
      · exact ⟨0, ⟨⟨2 * F.n + 1 + p.1, by unfold NC; have := p.isLt; omega⟩, F.colv_sv p⟩⟩
      all_goals
        first
        | (obtain ⟨s, hs, hsx⟩ := F.loop_vertices a ks hks j (F.dv j k) (Or.inl ⟨k, rfl⟩)
           refine ⟨2 * F.M + 1 - s, ⟨⟨2 * F.n + 1 + (F.pos1 j (ks j)).1, by
             unfold NC; have := (F.pos1 j (ks j)).isLt; omega⟩, (F.colv_sv _).trans ?_⟩⟩
           refine (F.door_iter a ks hks j).symm.trans ?_
           have e := congrArg (F.fS a ks)^[2 * F.M + 1 - s] hsx
           rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at e
           exact e.trans rfl)
        | (obtain ⟨s, hs, hsx⟩ := F.loop_vertices a ks hks j (F.ev j k) (Or.inr ⟨k, rfl⟩)
           refine ⟨2 * F.M + 1 - s, ⟨⟨2 * F.n + 1 + (F.pos1 j (ks j)).1, by
             unfold NC; have := (F.pos1 j (ks j)).isLt; omega⟩, (F.colv_sv _).trans ?_⟩⟩
           refine (F.door_iter a ks hks j).symm.trans ?_
           have e := congrArg (F.fS a ks)^[2 * F.M + 1 - s] hsx
           rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at e
           exact e.trans rfl)
    · rintro x y ⟨c, rfl⟩ ⟨c', rfl⟩
      obtain ⟨k, hk⟩ := F.reachC a ks hks c c.isLt (c' + F.NC - c)
      refine ⟨k, ?_⟩
      rw [hk]; congr 1
      rw [show c.1 + (c'.1 + F.NC - c.1) = c'.1 + F.NC by have := c.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt c'.isLt]
    · rintro x hx
      rcases x with (⟨t, ht⟩ | p | ⟨j, k⟩ | ⟨j, k⟩)
      · exact absurd ⟨⟨t, by unfold NC; omega⟩, by simp [colv, show t ≤ 2 * F.n by omega]⟩ hx
      · exact absurd ⟨⟨2 * F.n + 1 + p.1, by unfold NC; have := p.isLt; omega⟩, F.colv_sv p⟩ hx
      · obtain ⟨s, hs, hsx⟩ := F.loop_vertices a ks hks j (F.dv j k) (Or.inl ⟨k, rfl⟩)
        exact ⟨_, ⟨⟨2 * F.n + 1 + (F.pos j (ks j)).1, by
          unfold NC; have := (F.pos j (ks j)).isLt; omega⟩, rfl⟩, s, by
            simp only; rw [F.colv_sv]; exact hsx⟩
      · obtain ⟨s, hs, hsx⟩ := F.loop_vertices a ks hks j (F.ev j k) (Or.inr ⟨k, rfl⟩)
        exact ⟨_, ⟨⟨2 * F.n + 1 + (F.pos j (ks j)).1, by
          unfold NC; have := (F.pos j (ks j)).isLt; omega⟩, rfl⟩, s, by
            simp only; rw [F.colv_sv]; exact hsx⟩
  refine ⟨F.tauS a ks, F.tauS_tl a ks, ?_, hf ▸ horb, ?_⟩
  · exact Finite.surjective_iff_bijective.mp (hf ▸ Inst.surj_of_orbit f horb)
  · intro pr hpr
    rcases List.mem_append.1 hpr with h1 | h2
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
      simp only
      rw [F.used_oval, F.used_oval]
      simp only [laneChoice]
      cases a i <;> simp
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h2
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hj
      simp only [port]
      rw [F.used_slot a ks j k 0 (by decide), F.used_oval]
      have h1 : F.slotChoice a ks j k = 0 ↔ ¬ F.litTrue a j k := by
        unfold slotChoice; split_ifs with hh hh2 <;> simp_all
      have h2 : F.laneChoice a (F.lit j k).2 (if (F.lit j k).1 = true then 0 else 1) = 0 ↔
          F.litTrue a j k := by
        unfold laneChoice litTrue
        rcases (F.lit j k).1 <;> rcases a (F.lit j k).2 <;> decide
      rw [h1, h2]

/-- **Base correctness.** The base instance has a tour iff the padded formula is satisfiable. -/
theorem base_iff : F.base.HasTour ↔ F.Sat := ⟨F.sat_of_tour, F.tour_of_sat⟩

end PCNF
end PlanarHC

-- ===== Stage =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
open Classical

namespace Inst

/-- tours transfer along an isomorphism of instances -/
theorem hasTour_of_iso (I J : Inst) (eV : I.V ≃ J.V) (eE : I.E ≃ J.E)
    (htl : ∀ e, J.tl (eE e) = eV (I.tl e)) (hhd : ∀ e, J.hd (eE e) = eV (I.hd e))
    (hX : ∀ a b, (a, b) ∈ J.X → (eE.symm a, eE.symm b) ∈ I.X) : I.HasTour → J.HasTour := by
  rintro ⟨τ, htlτ, hbij, horb, hxor⟩
  let τJ : J.V → J.E := fun v => eE (τ (eV.symm v))
  have hstep : ∀ x, J.hd (τJ (eV x)) = eV (I.hd (τ x)) := by
    intro x; simp only [τJ, Equiv.symm_apply_apply]; exact hhd _
  have hiter : ∀ k x, (J.hd ∘ τJ)^[k] (eV x) = eV ((I.hd ∘ τ)^[k] x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.comp_apply, hstep, ih]; rfl
  have htlJ : ∀ v, J.tl (τJ v) = v := by
    intro v; simp only [τJ]; rw [htl, htlτ, Equiv.apply_symm_apply]
  have horbJ : ∀ v w, ∃ k : ℕ, (J.hd ∘ τJ)^[k] v = w := by
    intro v w
    obtain ⟨k, hk⟩ := horb (eV.symm v) (eV.symm w)
    refine ⟨k, ?_⟩
    have := hiter k (eV.symm v)
    rw [Equiv.apply_symm_apply, hk, Equiv.apply_symm_apply] at this
    exact this
  have hsurj : Function.Surjective (J.hd ∘ τJ) := surj_of_orbit _ horbJ
  refine ⟨τJ, htlJ, ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, horbJ, ?_⟩
  intro p hp
  have hu : ∀ e, J.Used τJ e ↔ I.Used τ (eE.symm e) := by
    intro e
    simp only [Used, τJ]
    have : J.tl e = eV (I.tl (eE.symm e)) := by rw [← htl, Equiv.apply_symm_apply]
    rw [this, Equiv.symm_apply_apply]
    constructor
    · intro h; have := congrArg eE.symm h; rwa [Equiv.symm_apply_apply] at this
    · intro h; rw [h, Equiv.apply_symm_apply]
  rw [hu, hu]
  exact hxor _ (hX p.1 p.2 hp)

theorem hasTour_iso (I J : Inst) (eV : I.V ≃ J.V) (eE : I.E ≃ J.E)
    (htl : ∀ e, J.tl (eE e) = eV (I.tl e)) (hhd : ∀ e, J.hd (eE e) = eV (I.hd e))
    (hX : ∀ a b, (a, b) ∈ I.X ↔ (eE a, eE b) ∈ J.X) : I.HasTour ↔ J.HasTour := by
  constructor
  · exact hasTour_of_iso I J eV eE htl hhd (fun a b h => by
      rw [hX, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h)
  · refine hasTour_of_iso J I eV.symm eE.symm (fun e => ?_) (fun e => ?_) (fun a b h => ?_)
    · apply eV.injective; rw [Equiv.apply_symm_apply, ← htl, Equiv.apply_symm_apply]
    · apply eV.injective; rw [Equiv.apply_symm_apply, ← hhd, Equiv.apply_symm_apply]
    · simpa using (hX a b).1 h

variable (I : Inst)

/-- subdivide the arc `r` by a new vertex -/
abbrev subdivide (r : I.E) : Inst where
  V := I.V ⊕ Unit
  E := {e : I.E // e ≠ r} ⊕ Fin 2
  tl := fun e => match e with
    | .inl e => .inl (I.tl e.1)
    | .inr k => if k = 0 then .inl (I.tl r) else .inr ()
  hd := fun e => match e with
    | .inl e => .inl (I.hd e.1)
    | .inr k => if k = 0 then .inr () else .inl (I.hd r)
  X := I.X.filterMap (fun p => if h : p.1 ≠ r ∧ p.2 ≠ r then
    some (.inl ⟨p.1, h.1⟩, .inl ⟨p.2, h.2⟩) else none)

variable {I}

theorem subdivide_X (r : I.E) (hrX : ∀ p ∈ I.X, p.1 ≠ r ∧ p.2 ≠ r) (x y : (I.subdivide r).E) :
    (x, y) ∈ (I.subdivide r).X ↔ ∃ p q, ∃ (hp : p ≠ r) (hq : q ≠ r), (p, q) ∈ I.X ∧
      x = .inl ⟨p, hp⟩ ∧ y = .inl ⟨q, hq⟩ := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, h⟩
    split_ifs at h with hh
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨p, q, hh.1, hh.2, hpq, h.1.symm, h.2.symm⟩
  · rintro ⟨p, q, hp, hq, hpq, rfl, rfl⟩
    exact ⟨(p, q), hpq, by rw [dif_pos ⟨hp, hq⟩]⟩

theorem subdivide_iff (r : I.E) (hr : ∀ e, I.tl e = I.tl r → e = r)
    (hrX : ∀ p ∈ I.X, p.1 ≠ r ∧ p.2 ≠ r) : I.HasTour ↔ (I.subdivide r).HasTour := by
  constructor
  · rintro ⟨τ, htl, hbij, horb, hxor⟩
    have hτr : τ (I.tl r) = r := hr _ (htl _)
    let τ' : (I.subdivide r).V → (I.subdivide r).E := fun x => match x with
      | .inl v => if h : τ v = r then .inr 0 else .inl ⟨τ v, h⟩
      | .inr _ => .inr 1
    let f := (I.subdivide r).hd ∘ τ'
    have fl : ∀ v, τ v ≠ r → f (.inl v) = .inl (I.hd (τ v)) := by
      intro v h; simp only [f, Function.comp_apply, τ', dif_neg h]
    have fr : f (.inl (I.tl r)) = .inr () := by
      simp only [f, Function.comp_apply, τ', dif_pos hτr]; rfl
    have fs : f (.inr ()) = .inl (I.hd r) := by simp only [f, Function.comp_apply, τ']; rfl
    have htl' : ∀ x, (I.subdivide r).tl (τ' x) = x := by
      rintro (v | ⟨⟩)
      · by_cases h : τ v = r
        · simp only [τ', dif_pos h]; show Sum.inl (I.tl r) = _; rw [← h, htl]
        · simp only [τ', dif_neg h]; show Sum.inl (I.tl (τ v)) = _; rw [htl]
      · rfl
    -- one step of `σ` is one or two steps of `f`
    have hone : ∀ v, ∃ k : ℕ, f^[k] (.inl v) = .inl (I.hd (τ v)) := by
      intro v
      by_cases h : τ v = r
      · have hv : v = I.tl r := by rw [← htl v, h]
        refine ⟨2, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_one, hv, fr, fs, ← hv, h]
      · exact ⟨1, by rw [Function.iterate_one, fl v h]⟩
    have hmany : ∀ n v, ∃ k : ℕ, f^[k] (.inl v) = .inl ((I.hd ∘ τ)^[n] v) := by
      intro n; induction n with
      | zero => intro v; exact ⟨0, rfl⟩
      | succ n ih =>
        intro v
        obtain ⟨k1, h1⟩ := ih v
        obtain ⟨k2, h2⟩ := hone ((I.hd ∘ τ)^[n] v)
        refine ⟨k2 + k1, ?_⟩
        rw [Function.iterate_add_apply, h1, h2, Function.iterate_succ_apply']; rfl
    have horb' : ∀ x y, ∃ k : ℕ, f^[k] x = y := by
      apply orbit_of_parts f (Set.range Sum.inl)
      · rintro (v | ⟨⟩)
        · exact ⟨0, v, rfl⟩
        · exact ⟨1, I.hd r, by rw [Function.iterate_one, fs]⟩
      · rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
        obtain ⟨n, hn⟩ := horb v w
        obtain ⟨k, hk⟩ := hmany n v
        exact ⟨k, by rw [hk, hn]⟩
      · rintro (v | ⟨⟩) ht
        · exact absurd ⟨v, rfl⟩ ht
        · exact ⟨.inl (I.tl r), ⟨_, rfl⟩, 1, by rw [Function.iterate_one, fr]⟩
    have hsurj : Function.Surjective f := surj_of_orbit _ horb'
    refine ⟨τ', htl', ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, horb', ?_⟩
    intro pq hpq
    obtain ⟨p, q, hp, hq, hmem, h1, h2⟩ := (subdivide_X r hrX pq.1 pq.2).1 hpq
    have hu : ∀ e (he : e ≠ r), (I.subdivide r).Used τ' (.inl ⟨e, he⟩) ↔ I.Used τ e := by
      intro e he
      simp only [Used]
      show τ' (.inl (I.tl e)) = _ ↔ _
      by_cases h : τ (I.tl e) = r
      · simp only [τ', dif_pos h]
        constructor
        · intro h'; cases h'
        · intro h'; exact absurd (h'.symm.trans h) he
      · simp only [τ', dif_neg h, Sum.inl.injEq, Subtype.mk.injEq]
    rw [h1, h2, hu, hu]
    exact hxor _ hmem
  · rintro ⟨τ', htl', hbij', horb', hxor'⟩
    -- the forced structure
    have hτr : τ' (.inl (I.tl r)) = .inr 0 := by
      have h := htl' (.inl (I.tl r))
      rcases hτ : τ' (.inl (I.tl r)) with e | k
      · rw [hτ] at h; simp only [Sum.inl.injEq] at h; exact absurd (hr _ h) e.2
      · rw [hτ] at h
        fin_cases k
        · rfl
        · simp at h
    have hτs : τ' (.inr ()) = .inr 1 := by
      have h := htl' (.inr ())
      rcases hτ : τ' (.inr ()) with e | k
      · rw [hτ] at h; cases h
      · rw [hτ] at h
        fin_cases k
        · simp at h
        · rfl
    let τ : I.V → I.E := fun v => match τ' (.inl v) with
      | .inl e => e.1
      | .inr _ => r
    have hτl : ∀ v e, τ' (.inl v) = .inl e → τ v = e.1 := by
      intro v e h; simp only [τ, h]
    have hτi : ∀ v k, τ' (.inl v) = .inr k → v = I.tl r ∧ τ v = r := by
      intro v k h
      refine ⟨?_, by simp only [τ, h]⟩
      have := htl' (.inl v)
      rw [h] at this
      fin_cases k
      · simp at this; exact this.symm
      · simp at this
    have htl : ∀ v, I.tl (τ v) = v := by
      intro v
      rcases h : τ' (.inl v) with e | k
      · rw [hτl v e h]; have := htl' (.inl v); rw [h] at this; simpa using this
      · obtain ⟨rfl, h2⟩ := hτi v k h; rw [h2]
    let f' := (I.subdivide r).hd ∘ τ'
    let σf := I.hd ∘ τ
    have hf1 : ∀ v, v ≠ I.tl r → f' (.inl v) = .inl (σf v) := by
      intro v hv
      rcases h : τ' (.inl v) with e | k
      · simp only [f', σf, Function.comp_apply, h, hτl v e h]
      · exact absurd (hτi v k h).1 hv
    have hf2 : f' (.inl (I.tl r)) = .inr () := by simp only [f', Function.comp_apply, hτr]; rfl
    have hf3 : f' (.inr ()) = .inl (σf (I.tl r)) := by
      simp only [f', σf, Function.comp_apply, hτs]
      have : τ (I.tl r) = r := (hτi _ 0 hτr).2
      rw [this]; rfl
    have key : ∀ k v w, f'^[k] (.inl v) = .inl w → ∃ n : ℕ, σf^[n] v = w := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro v w h
        rcases k with _ | k
        · simp only [Function.iterate_zero, id_eq, Sum.inl.injEq] at h; exact ⟨0, h⟩
        · rw [Function.iterate_succ_apply] at h
          by_cases hv : v = I.tl r
          · subst hv
            rw [hf2] at h
            rcases k with _ | k
            · simp at h
            · rw [Function.iterate_succ_apply, hf3] at h
              obtain ⟨n, hn⟩ := ih k (by omega) _ _ h
              exact ⟨n + 1, by rw [Function.iterate_succ_apply, hn]⟩
          · rw [hf1 v hv] at h
            obtain ⟨n, hn⟩ := ih k (by omega) _ _ h
            exact ⟨n + 1, by rw [Function.iterate_succ_apply, hn]⟩
    have horb : ∀ v w, ∃ n : ℕ, σf^[n] v = w := by
      intro v w
      obtain ⟨k, hk⟩ := horb' (.inl v) (.inl w)
      exact key k v w hk
    have hsurj : Function.Surjective σf := surj_of_orbit _ horb
    refine ⟨τ, htl, ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, horb, ?_⟩
    intro pq hpq
    obtain ⟨hp, hq⟩ := hrX pq hpq
    have hmem : (Sum.inl ⟨pq.1, hp⟩, Sum.inl ⟨pq.2, hq⟩) ∈ (I.subdivide r).X :=
      (subdivide_X r hrX _ _).2 ⟨pq.1, pq.2, hp, hq, hpq, rfl, rfl⟩
    have hu : ∀ e (he : e ≠ r), I.Used τ e ↔ (I.subdivide r).Used τ' (.inl ⟨e, he⟩) := by
      intro e he
      simp only [Used]
      show _ ↔ τ' (.inl (I.tl e)) = _
      rcases h : τ' (.inl (I.tl e)) with e' | k
      · rw [hτl _ e' h]
        constructor
        · intro h'; congr 1; exact Subtype.ext h'
        · intro h'; cases h'; rfl
      · rw [(hτi _ k h).2]
        constructor
        · intro h'; exact absurd h'.symm he
        · intro h'; cases h'
    rw [hu _ hp, hu _ hq]
    exact hxor' _ hmem

end Inst
end PlanarHC

-- ===== StageU =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
open Classical

/-- a fixed universe of vertex and arc names with global endpoints -/
structure Univ where
  U : Type
  UE : Type
  tl : UE → U
  hd : UE → U

variable {Ω : Univ}

/-- a stage: present vertices, present arcs, XOR pairs -/
structure Stage (Ω : Univ) where
  SV : Set Ω.U
  SE : Set Ω.UE
  X : Set (Ω.UE × Ω.UE)
  wfE : ∀ e ∈ SE, Ω.tl e ∈ SV ∧ Ω.hd e ∈ SV
  wfX : ∀ p ∈ X, p.1 ∈ SE ∧ p.2 ∈ SE
  finV : SV.Finite
  finE : SE.Finite

noncomputable def Stage.Xlist (S : Stage Ω) : List ({e // e ∈ S.SE} × {e // e ∈ S.SE}) := by
  haveI := S.finE.fintype
  exact (Finset.univ.filter (fun pq : {e // e ∈ S.SE} × {e // e ∈ S.SE} => (pq.1.1, pq.2.1) ∈ S.X)).toList

theorem Stage.mem_Xlist (S : Stage Ω) (a b : {e // e ∈ S.SE}) : (a, b) ∈ S.Xlist ↔ (a.1, b.1) ∈ S.X := by
  unfold Stage.Xlist
  haveI := S.finE.fintype
  rw [Finset.mem_toList, Finset.mem_filter]; simp

noncomputable def Stage.inst (S : Stage Ω) : Inst where
  V := {v // v ∈ S.SV}
  E := {e // e ∈ S.SE}
  fV := S.finV.fintype
  fE := S.finE.fintype
  tl e := ⟨Ω.tl e.1, (S.wfE e.1 e.2).1⟩
  hd e := ⟨Ω.hd e.1, (S.wfE e.1 e.2).2⟩
  X := S.Xlist

theorem Stage.mem_X (S : Stage Ω) (a b : S.inst.E) : (a, b) ∈ S.inst.X ↔ (a.1, b.1) ∈ S.X :=
  Stage.mem_Xlist S a b

/-- two stages with the same sets have the same tours -/
theorem Stage.hasTour_congr (S S' : Stage Ω) (hV : ∀ v, v ∈ S.SV ↔ v ∈ S'.SV)
    (hE : ∀ e, e ∈ S.SE ↔ e ∈ S'.SE) (hX : ∀ p, p ∈ S.X ↔ p ∈ S'.X) :
    S.inst.HasTour ↔ S'.inst.HasTour := by
  refine Inst.hasTour_iso S.inst S'.inst (Equiv.subtypeEquivRight hV) (Equiv.subtypeEquivRight hE)
    (fun e => rfl) (fun e => rfl) (fun a b => ?_)
  rw [Stage.mem_X, Stage.mem_X]; exact hX _

section realize
variable (S S' : Stage Ω) (a b : Ω.UE) (xs : Fin 8 → Ω.U) (es : Fin 14 → Ω.UE)

noncomputable def rdS (e : Ω.UE) : Ω.UE := if e = a then es 5 else if e = b then es 8 else e

/-- **Stage realization.** -/
theorem realizeS_iff (ha : a ∈ S.SE) (hb : b ∈ S.SE) (hab : a ≠ b) (hX : (a, b) ∈ S.X)
    (hxs : Function.Injective xs) (hxsf : ∀ i, xs i ∉ S.SV)
    (hes : Function.Injective es) (hesf : ∀ k, es k ∉ S.SE)
    (htl : ∀ k, Ω.tl (es k) = match Inst.ladTl k with | some i => xs i | none => if k = 0 then Ω.tl a else Ω.tl b)
    (hhd : ∀ k, Ω.hd (es k) = match Inst.ladHd k with | some i => xs i | none => if k = 1 then Ω.hd a else Ω.hd b)
    (hV' : ∀ v, v ∈ S'.SV ↔ v ∈ S.SV ∨ ∃ i, xs i = v)
    (hE' : ∀ e, e ∈ S'.SE ↔ (e ∈ S.SE ∧ e ≠ a ∧ e ≠ b) ∨ ∃ k, es k = e)
    (hX' : ∀ x y, (x, y) ∈ S'.X ↔ ∃ p q, (p, q) ∈ S.X ∧ (p, q) ≠ (a, b) ∧
      x = rdS a b es p ∧ y = rdS a b es q) :
    S.inst.HasTour ↔ S'.inst.HasTour := by
  let a' : S.inst.E := ⟨a, ha⟩
  let b' : S.inst.E := ⟨b, hb⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hX0 : (a', b') ∈ S.inst.X := (Stage.mem_X S a' b').2 hX
  rw [Inst.realize_iff a' b' hab' hX0]
  -- vertex map
  let fV : (S.inst.realize a' b').V → S'.inst.V := fun x => match x with
    | .inl v => ⟨v.1, (hV' _).2 (Or.inl v.2)⟩
    | .inr i => ⟨xs i, (hV' _).2 (Or.inr ⟨i, rfl⟩)⟩
  have fV_bij : Function.Bijective fV := by
    constructor
    · intro x y h
      have h' : (fV x).1 = (fV y).1 := congrArg Subtype.val h
      rcases x with v | i <;> rcases y with w | j <;> simp only [fV] at h'
      · exact congrArg Sum.inl (Subtype.ext h')
      · exact absurd (h' ▸ v.2) (hxsf j)
      · exact absurd (h'.symm ▸ w.2) (hxsf i)
      · exact congrArg Sum.inr (hxs h')
    · rintro ⟨v, hv⟩
      rcases (hV' v).1 hv with h | ⟨i, rfl⟩
      · exact ⟨.inl ⟨v, h⟩, rfl⟩
      · exact ⟨.inr i, rfl⟩
  -- arc map
  let fE : (S.inst.realize a' b').E → S'.inst.E := fun x => match x with
    | .inl e => ⟨e.1.1, (hE' _).2 (Or.inl ⟨e.1.2, fun h => e.2.1 (Subtype.ext h),
        fun h => e.2.2 (Subtype.ext h)⟩)⟩
    | .inr k => ⟨es k, (hE' _).2 (Or.inr ⟨k, rfl⟩)⟩
  have fE_bij : Function.Bijective fE := by
    constructor
    · intro x y h
      have h' : (fE x).1 = (fE y).1 := congrArg Subtype.val h
      rcases x with e | k <;> rcases y with f | l <;> simp only [fE] at h'
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h'))
      · exact absurd (h' ▸ e.1.2) (hesf l)
      · exact absurd (h'.symm ▸ f.1.2) (hesf k)
      · exact congrArg Sum.inr (hes h')
    · rintro ⟨e, he⟩
      rcases (hE' e).1 he with ⟨h1, h2, h3⟩ | ⟨k, rfl⟩
      · exact ⟨.inl ⟨⟨e, h1⟩, fun h => h2 (congrArg Subtype.val h),
          fun h => h3 (congrArg Subtype.val h)⟩, rfl⟩
      · exact ⟨.inr k, rfl⟩
  let eV := Equiv.ofBijective fV fV_bij
  let eE := Equiv.ofBijective fE fE_bij
  have hfE_rd : ∀ e : S.inst.E, (fE (S.inst.rd a' b' e)).1 = rdS a b es e.1 := by
    intro e
    by_cases h1 : e = a'
    · subst h1
      have : S.inst.rd a' b' a' = .inr 5 := by
        unfold Inst.rd; rw [dif_neg (by simp), if_pos rfl]
      rw [this]; exact (if_pos rfl).symm
    · by_cases h2 : e = b'
      · subst h2
        have : S.inst.rd a' b' b' = .inr 8 := by
          unfold Inst.rd; rw [dif_neg (by simp), if_neg h1]
        rw [this]; simp only [rdS, fE]; rw [if_neg (fun h => hab h.symm), if_pos rfl]
      · have e1 : e.1 ≠ a := fun h => h1 (Subtype.ext h)
        have e2 : e.1 ≠ b := fun h => h2 (Subtype.ext h)
        have : S.inst.rd a' b' e = .inl ⟨e, h1, h2⟩ := by
          unfold Inst.rd; rw [dif_pos ⟨h1, h2⟩]
        rw [this]; simp only [rdS, fE]; rw [if_neg e1, if_neg e2]
  refine Inst.hasTour_iso _ _ eV eE ?_ ?_ ?_
  · rintro (e | k)
    · rfl
    · apply Subtype.ext
      show Ω.tl (es k) = (fV _).1
      rw [htl k]
      rcases hk : Inst.ladTl k with _ | i
      · simp only [Inst.realize, hk, fV]
        split_ifs <;> rfl
      · simp only [Inst.realize, hk, fV]
  · rintro (e | k)
    · rfl
    · apply Subtype.ext
      show Ω.hd (es k) = (fV _).1
      rw [hhd k]
      rcases hk : Inst.ladHd k with _ | i
      · simp only [Inst.realize, hk, fV]
        split_ifs <;> rfl
      · simp only [Inst.realize, hk, fV]
  · intro x y
    rw [Stage.mem_X, hX']
    simp only [Inst.realize, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ⟨p, q, ⟨hpq, hne⟩, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨p.1, q.1, (Stage.mem_X S p q).1 hpq, fun h => hne ?_, hfE_rd p, hfE_rd q⟩
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · rintro ⟨p, q, hpq, hne, hx, hy⟩
      have hp : p ∈ S.SE := (S.wfX _ hpq).1
      have hq : q ∈ S.SE := (S.wfX _ hpq).2
      refine ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨(Stage.mem_X S _ _).2 hpq, fun h => hne ?_⟩, ?_⟩
      · exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)
      · simp only [Prod.mk.injEq]
        constructor
        · apply eE.injective; apply Subtype.ext; exact (hfE_rd _).trans hx.symm
        · apply eE.injective; apply Subtype.ext; exact (hfE_rd _).trans hy.symm

end realize

section subdivide
variable (S S' : Stage Ω) (r : Ω.UE) (s : Ω.U) (r1 r2 : Ω.UE)

theorem subdivideS_iff (hr : r ∈ S.SE) (hforced : ∀ e ∈ S.SE, Ω.tl e = Ω.tl r → e = r)
    (hrX : ∀ p ∈ S.X, p.1 ≠ r ∧ p.2 ≠ r) (hs : s ∉ S.SV) (hr1 : r1 ∉ S.SE) (hr2 : r2 ∉ S.SE)
    (h12 : r1 ≠ r2) (htl1 : Ω.tl r1 = Ω.tl r) (hhd1 : Ω.hd r1 = s) (htl2 : Ω.tl r2 = s)
    (hhd2 : Ω.hd r2 = Ω.hd r)
    (hV' : ∀ v, v ∈ S'.SV ↔ v ∈ S.SV ∨ v = s)
    (hE' : ∀ e, e ∈ S'.SE ↔ (e ∈ S.SE ∧ e ≠ r) ∨ e = r1 ∨ e = r2)
    (hX' : ∀ p, p ∈ S'.X ↔ p ∈ S.X) :
    S.inst.HasTour ↔ S'.inst.HasTour := by
  let r' : S.inst.E := ⟨r, hr⟩
  have hf' : ∀ e : S.inst.E, S.inst.tl e = S.inst.tl r' → e = r' := by
    intro e h; exact Subtype.ext (hforced e.1 e.2 (congrArg Subtype.val h))
  have hrX' : ∀ p ∈ S.inst.X, p.1 ≠ r' ∧ p.2 ≠ r' := by
    intro p hp
    have := hrX _ ((Stage.mem_X S p.1 p.2).1 hp)
    exact ⟨fun h => this.1 (congrArg Subtype.val h), fun h => this.2 (congrArg Subtype.val h)⟩
  rw [Inst.subdivide_iff r' hf' hrX']
  let fV : (S.inst.subdivide r').V → S'.inst.V := fun x => match x with
    | .inl v => ⟨v.1, (hV' _).2 (Or.inl v.2)⟩
    | .inr _ => ⟨s, (hV' _).2 (Or.inr rfl)⟩
  have fV_bij : Function.Bijective fV := by
    constructor
    · intro x y h
      have h' : (fV x).1 = (fV y).1 := congrArg Subtype.val h
      rcases x with v | ⟨⟩ <;> rcases y with w | ⟨⟩ <;> simp only [fV] at h'
      · exact congrArg Sum.inl (Subtype.ext h')
      · exact absurd (h' ▸ v.2) hs
      · exact absurd (h'.symm ▸ w.2) hs
      · rfl
    · rintro ⟨v, hv⟩
      rcases (hV' v).1 hv with h | rfl
      · exact ⟨.inl ⟨v, h⟩, rfl⟩
      · exact ⟨.inr (), rfl⟩
  let pick : Fin 2 → Ω.UE := ![r1, r2]
  have hpick : ∀ k, pick k ∈ S'.SE := by
    intro k; fin_cases k
    · exact (hE' _).2 (Or.inr (Or.inl rfl))
    · exact (hE' _).2 (Or.inr (Or.inr rfl))
  have hpick_nm : ∀ k, pick k ∉ S.SE := by intro k; fin_cases k; exact hr1; exact hr2
  let fE : (S.inst.subdivide r').E → S'.inst.E := fun x => match x with
    | .inl e => ⟨e.1.1, (hE' _).2 (Or.inl ⟨e.1.2, fun h => e.2 (Subtype.ext h)⟩)⟩
    | .inr k => ⟨pick k, hpick k⟩
  have fE_bij : Function.Bijective fE := by
    constructor
    · intro x y h
      have h' : (fE x).1 = (fE y).1 := congrArg Subtype.val h
      rcases x with e | k <;> rcases y with f | l <;> simp only [fE] at h'
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h'))
      · exact absurd (h' ▸ e.1.2) (hpick_nm l)
      · exact absurd (h'.symm ▸ f.1.2) (hpick_nm k)
      · congr 1
        fin_cases k <;> fin_cases l <;> simp_all [pick]
    · rintro ⟨e, he⟩
      rcases (hE' e).1 he with ⟨h1, h2⟩ | rfl | rfl
      · exact ⟨.inl ⟨⟨e, h1⟩, fun h => h2 (congrArg Subtype.val h)⟩, rfl⟩
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 1, rfl⟩
  refine Inst.hasTour_iso _ _ (Equiv.ofBijective fV fV_bij) (Equiv.ofBijective fE fE_bij) ?_ ?_ ?_
  · rintro (e | k)
    · rfl
    · apply Subtype.ext
      fin_cases k
      · show Ω.tl r1 = _; rw [htl1]; rfl
      · show Ω.tl r2 = _; rw [htl2]; rfl
  · rintro (e | k)
    · rfl
    · apply Subtype.ext
      fin_cases k
      · show Ω.hd r1 = _; rw [hhd1]; rfl
      · show Ω.hd r2 = _; rw [hhd2]; rfl
  · intro x y
    rw [Inst.subdivide_X r' hrX', Stage.mem_X, hX']
    constructor
    · rintro ⟨p, q, hp, hq, hpq, rfl, rfl⟩
      exact (Stage.mem_X S p q).1 hpq
    · intro h
      rcases x with e | k <;> rcases y with f | l
      · exact ⟨e.1, f.1, e.2, f.2, (Stage.mem_X S _ _).2 h, rfl, rfl⟩
      · exact absurd (S.wfX _ h).2 (hpick_nm l)
      · exact absurd (S.wfX _ h).1 (hpick_nm k)
      · exact absurd (S.wfX _ h).1 (hpick_nm k)

end subdivide

section thread
variable (S S' : Stage Ω) (r r' p q : Ω.UE)

theorem threadS_iff (hr : r ∈ S.SE) (hforced : ∀ e ∈ S.SE, Ω.tl e = Ω.tl r → e = r)
    (hpq : (p, q) ∈ S.X) (hrX : ∀ x ∈ S.X, x.1 ≠ r ∧ x.2 ≠ r) (hr' : r' ∉ S.SE)
    (htl' : Ω.tl r' = Ω.tl r) (hhd' : Ω.hd r' = Ω.hd r)
    (hV' : ∀ v, v ∈ S'.SV ↔ v ∈ S.SV)
    (hE' : ∀ e, e ∈ S'.SE ↔ e ∈ S.SE ∨ e = r')
    (hX' : ∀ x y, (x, y) ∈ S'.X ↔ ((x, y) ∈ S.X ∧ (x, y) ≠ (p, q)) ∨ (x, y) = (p, r) ∨ (x, y) = (r', q)) :
    S.inst.HasTour ↔ S'.inst.HasTour := by
  have hp : p ∈ S.SE := (S.wfX _ hpq).1
  have hq : q ∈ S.SE := (S.wfX _ hpq).2
  let rr : S.inst.E := ⟨r, hr⟩
  let pp : S.inst.E := ⟨p, hp⟩
  let qq : S.inst.E := ⟨q, hq⟩
  have hf' : ∀ e : S.inst.E, S.inst.tl e = S.inst.tl rr → e = rr := by
    intro e h; exact Subtype.ext (hforced e.1 e.2 (congrArg Subtype.val h))
  have hrX' : ∀ x ∈ S.inst.X, x.1 ≠ rr ∧ x.2 ≠ rr := by
    intro x hx
    have := hrX _ ((Stage.mem_X S x.1 x.2).1 hx)
    exact ⟨fun h => this.1 (congrArg Subtype.val h), fun h => this.2 (congrArg Subtype.val h)⟩
  have hpq' : (pp, qq) ∈ S.inst.X := (Stage.mem_X S pp qq).2 hpq
  rw [Inst.thread_iff rr pp qq hf' hpq' hrX']
  let eV : (S.inst.thread rr pp qq).V ≃ S'.inst.V := Equiv.subtypeEquivRight (fun v => (hV' v).symm)
  let fE : (S.inst.thread rr pp qq).E → S'.inst.E := fun x => match x with
    | .inl e => ⟨e.1, (hE' _).2 (Or.inl e.2)⟩
    | .inr _ => ⟨r', (hE' _).2 (Or.inr rfl)⟩
  have fE_bij : Function.Bijective fE := by
    constructor
    · intro x y h
      have h' : (fE x).1 = (fE y).1 := congrArg Subtype.val h
      rcases x with e | ⟨⟩ <;> rcases y with f | ⟨⟩ <;> simp only [fE] at h'
      · exact congrArg Sum.inl (Subtype.ext h')
      · exact absurd (h' ▸ e.2) hr'
      · exact absurd (h'.symm ▸ f.2) hr'
      · rfl
    · rintro ⟨e, he⟩
      rcases (hE' e).1 he with h | rfl
      · exact ⟨.inl ⟨e, h⟩, rfl⟩
      · exact ⟨.inr (), rfl⟩
  refine Inst.hasTour_iso _ _ eV (Equiv.ofBijective fE fE_bij) ?_ ?_ ?_
  · rintro (e | ⟨⟩)
    · rfl
    · apply Subtype.ext; show Ω.tl r' = Ω.tl r; exact htl'
  · rintro (e | ⟨⟩)
    · rfl
    · apply Subtype.ext; show Ω.hd r' = Ω.hd r; exact hhd'
  · intro x y
    rw [Stage.mem_X, hX']
    show (x, y) ∈ (S.inst.X).flatMap _ ↔ _
    rw [List.mem_flatMap]
    have hfl : ∀ e : S.inst.E, (Equiv.ofBijective fE fE_bij (.inl e)).1 = e.1 := fun e => rfl
    have hfr : (Equiv.ofBijective fE fE_bij (.inr ())).1 = r' := rfl
    constructor
    · rintro ⟨pr, hpr, hxy⟩
      by_cases h : pr = (pp, qq)
      · rw [if_pos h] at hxy
        rcases List.mem_cons.1 hxy with h1 | h1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact Or.inr (Or.inl rfl)
        · rcases List.mem_cons.1 h1 with h2 | h2
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            exact Or.inr (Or.inr rfl)
          · exact absurd h2 List.not_mem_nil
      · rw [if_neg h] at hxy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hxy)
        refine Or.inl ⟨(Stage.mem_X S _ _).1 hpr, fun h' => h ?_⟩
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
    · rintro (⟨h1, h2⟩ | h | h)
      · rcases x with e | ⟨⟩
        · rcases y with f | ⟨⟩
          · refine ⟨(e, f), (Stage.mem_X S _ _).2 h1, ?_⟩
            have hne : (e, f) ≠ (pp, qq) := fun h => h2 (by
              rw [hfl, hfl]; exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h))
            rw [if_neg hne]; exact List.mem_singleton.2 rfl
          · exact absurd (S.wfX _ h1).2 (by rw [hfr]; exact hr')
        · exact absurd (S.wfX _ h1).1 (by rw [hfr]; exact hr')
      · have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        simp only at hx hy
        refine ⟨(pp, qq), hpq', ?_⟩
        rw [if_pos rfl]
        apply List.mem_cons.2; left
        rcases x with e | ⟨⟩
        · rcases y with f | ⟨⟩
          · rw [hfl] at hx hy
            have : e = pp := Subtype.ext hx
            have : f = rr := Subtype.ext hy
            subst_vars; rfl
          · rw [hfr] at hy; exact absurd (hy ▸ hr) hr'
        · rw [hfr] at hx; exact absurd (hx ▸ hp) hr'
      · have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        simp only at hx hy
        refine ⟨(pp, qq), hpq', ?_⟩
        rw [if_pos rfl]
        apply List.mem_cons.2; right; apply List.mem_singleton.2
        rcases x with e | ⟨⟩
        · rw [hfl] at hx; exact absurd (hx ▸ e.2) hr'
        · rcases y with f | ⟨⟩
          · rw [hfl] at hy
            have : f = qq := Subtype.ext hy
            subst_vars; rfl
          · rw [hfr] at hy; exact absurd (hy ▸ hq) hr'

end thread

section cross
variable (S S'' : Stage Ω) (r : Ω.UE) (s : Ω.U) (r1 r2 dbl p tgt : Ω.UE) (down : Bool)
  (xs : Fin 8 → Ω.U) (es : Fin 14 → Ω.UE)

/-- **Crossing step.** Subdivide the forced arc `r` at `s` (pieces `r1 : tl r → s`, `r2 : s → hd r`),
double the upper piece (`r1` if `down`, else `r2`) as `dbl`, thread the pair `(p, tgt)` through it and
realize the pair `(p, upper)` by a ladder. -/
theorem crossS_iff (hr : r ∈ S.SE) (hforced : ∀ e ∈ S.SE, Ω.tl e = Ω.tl r → e = r)
    (hrX : ∀ x ∈ S.X, x.1 ≠ r ∧ x.2 ≠ r) (hpt : (p, tgt) ∈ S.X)
    (hp_only : ∀ x y, (x, y) ∈ S.X → (x = p ∨ y = p) → (x, y) = (p, tgt)) (hptg : p ≠ tgt)
    (hs : s ∉ S.SV) (hr1 : r1 ∉ S.SE) (hr2 : r2 ∉ S.SE) (hdb : dbl ∉ S.SE)
    (h12 : r1 ≠ r2) (h1d : r1 ≠ dbl) (h2d : r2 ≠ dbl)
    (htl1 : Ω.tl r1 = Ω.tl r) (hhd1 : Ω.hd r1 = s) (htl2 : Ω.tl r2 = s) (hhd2 : Ω.hd r2 = Ω.hd r)
    (htld : Ω.tl dbl = Ω.tl (if down then r1 else r2)) (hhdd : Ω.hd dbl = Ω.hd (if down then r1 else r2))
    (hxs : Function.Injective xs) (hxsf : ∀ i, xs i ∉ S.SV) (hxss : ∀ i, xs i ≠ s)
    (hes : Function.Injective es) (hesf : ∀ k, es k ∉ S.SE)
    (hesn : ∀ k, es k ≠ r1 ∧ es k ≠ r2 ∧ es k ≠ dbl)
    (htl : ∀ k, Ω.tl (es k) = match Inst.ladTl k with | some i => xs i | none => if k = 0 then Ω.tl p else Ω.tl (if down then r1 else r2))
    (hhd : ∀ k, Ω.hd (es k) = match Inst.ladHd k with | some i => xs i | none => if k = 1 then Ω.hd p else Ω.hd (if down then r1 else r2))
    (hV'' : ∀ v, v ∈ S''.SV ↔ v ∈ S.SV ∨ v = s ∨ ∃ i, xs i = v)
    (hE'' : ∀ e, e ∈ S''.SE ↔ (e ∈ S.SE ∧ e ≠ r ∧ e ≠ p) ∨ e = (if down then r2 else r1) ∨ e = dbl ∨
      ∃ k, es k = e)
    (hX'' : ∀ x y, (x, y) ∈ S''.X ↔ ((x, y) ∈ S.X ∧ (x, y) ≠ (p, tgt)) ∨ (x, y) = (dbl, tgt)) :
    S.inst.HasTour ↔ S''.inst.HasTour := by
  set up := if down then r1 else r2 with hup
  have hp : p ∈ S.SE := (S.wfX _ hpt).1
  have htg : tgt ∈ S.SE := (S.wfX _ hpt).2
  have hpr : p ≠ r := (hrX _ hpt).1
  have htr : tgt ≠ r := (hrX _ hpt).2
  have hsSV : ∀ v ∈ S.SV, v ≠ s := fun v hv h => hs (h ▸ hv)
  have hup1 : up = r1 ∨ up = r2 := by cases down <;> simp [hup]
  have hupSE : up ∉ S.SE := by rcases hup1 with h | h <;> rw [h] <;> assumption
  -- stage 1: subdivision
  let S1 : Stage Ω := {
    SV := {v | v ∈ S.SV ∨ v = s}
    SE := {e | (e ∈ S.SE ∧ e ≠ r) ∨ e = r1 ∨ e = r2}
    X := S.X
    wfE := by
      rintro e (⟨he, -⟩ | rfl | rfl)
      · exact ⟨Or.inl (S.wfE e he).1, Or.inl (S.wfE e he).2⟩
      · exact ⟨Or.inl (htl1 ▸ (S.wfE r hr).1), Or.inr hhd1⟩
      · exact ⟨Or.inr htl2, Or.inl (hhd2 ▸ (S.wfE r hr).2)⟩
    wfX := by
      intro x hx
      exact ⟨Or.inl ⟨(S.wfX x hx).1, (hrX x hx).1⟩, Or.inl ⟨(S.wfX x hx).2, (hrX x hx).2⟩⟩
    finV := (S.finV.union (Set.finite_singleton s)).subset (fun v hv => hv)
    finE := ((S.finE.union (Set.finite_singleton r1)).union (Set.finite_singleton r2)).subset
      (fun e he => by rcases he with ⟨h, -⟩ | h | h
                      · exact Or.inl (Or.inl h)
                      · exact Or.inl (Or.inr h)
                      · exact Or.inr h) }
  have e1 : S.inst.HasTour ↔ S1.inst.HasTour :=
    subdivideS_iff S S1 r s r1 r2 hr hforced hrX hs hr1 hr2 h12 htl1 hhd1 htl2 hhd2
      (fun v => Iff.rfl) (fun e => Iff.rfl) (fun x => Iff.rfl)
  -- stage 2: doubling + threading
  have hupS1 : up ∈ S1.SE := by rcases hup1 with h | h <;> rw [h] <;> simp [S1]
  have hupforced : ∀ e ∈ S1.SE, Ω.tl e = Ω.tl up → e = up := by
    rintro e (⟨he, hne⟩ | rfl | rfl) h
    · rcases hup1 with hu | hu <;> rw [hu] at h ⊢
      · rw [htl1] at h; exact absurd (hforced e he h) hne
      · rw [htl2] at h; exact absurd h (hsSV _ (S.wfE e he).1)
    · rcases hup1 with hu | hu
      · exact hu.symm
      · rw [hu, htl2, htl1] at h; exact absurd h (hsSV _ (S.wfE r hr).1)
    · rcases hup1 with hu | hu
      · rw [hu, htl2, htl1] at h; exact absurd h.symm (hsSV _ (S.wfE r hr).1)
      · exact hu.symm
  have hupX : ∀ x ∈ S1.X, x.1 ≠ up ∧ x.2 ≠ up := by
    intro x hx
    exact ⟨fun h => hupSE (h ▸ (S.wfX x hx).1), fun h => hupSE (h ▸ (S.wfX x hx).2)⟩
  have hdbS1 : dbl ∉ S1.SE := by
    rintro (⟨h, -⟩ | h | h)
    · exact hdb h
    · exact h1d h.symm
    · exact h2d h.symm
  let S2 : Stage Ω := {
    SV := S1.SV
    SE := {e | e ∈ S1.SE ∨ e = dbl}
    X := {x | (x ∈ S.X ∧ x ≠ (p, tgt)) ∨ x = (p, up) ∨ x = (dbl, tgt)}
    wfE := by
      rintro e (he | rfl)
      · exact S1.wfE e he
      · rw [htld, hhdd]; exact S1.wfE up hupS1
    wfX := by
      rintro x (⟨hx, -⟩ | rfl | rfl)
      · exact ⟨Or.inl (S1.wfX x hx).1, Or.inl (S1.wfX x hx).2⟩
      · exact ⟨Or.inl (Or.inl ⟨hp, hpr⟩), Or.inl hupS1⟩
      · exact ⟨Or.inr rfl, Or.inl (Or.inl ⟨htg, htr⟩)⟩
    finV := S1.finV
    finE := (S1.finE.union (Set.finite_singleton dbl)).subset (fun e he => he) }
  have e2 : S1.inst.HasTour ↔ S2.inst.HasTour :=
    threadS_iff S1 S2 up dbl p tgt hupS1 hupforced hpt hupX hdbS1 htld hhdd
      (fun v => Iff.rfl) (fun e => Iff.rfl) (fun x y => Iff.rfl)
  -- stage 3: realization
  have hpS2 : p ∈ S2.SE := Or.inl (Or.inl ⟨hp, hpr⟩)
  have hupS2 : up ∈ S2.SE := Or.inl hupS1
  have hpup : p ≠ up := fun h => hupSE (h ▸ hp)
  have hd1 : dbl ≠ up := by
    intro h; rcases hup1 with hu | hu <;> rw [hu] at h
    · exact h1d h.symm
    · exact h2d h.symm
  have hrd : ∀ e, e ≠ p → e ≠ up → rdS p up es e = e := by
    intro e h1 h2; simp only [rdS, if_neg h1, if_neg h2]
  have e3 : S2.inst.HasTour ↔ S''.inst.HasTour := by
    refine realizeS_iff S2 S'' p up xs es hpS2 hupS2 hpup (Or.inr (Or.inl rfl)) hxs ?_ hes ?_ htl hhd
      ?_ ?_ ?_
    · rintro i (h | h)
      · exact hxsf i h
      · exact hxss i h
    · rintro k ((⟨h, -⟩ | h | h) | h)
      · exact hesf k h
      · exact (hesn k).1 h
      · exact (hesn k).2.1 h
      · exact (hesn k).2.2 h
    · intro v; rw [hV'']
      show _ ↔ (v ∈ S.SV ∨ v = s) ∨ _
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · have hul : (up = r1 ∧ (if down then r2 else r1) = r2) ∨ (up = r2 ∧ (if down then r2 else r1) = r1) := by
        cases down
        · right; exact ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
      intro e; rw [hE'']
      show _ ↔ ((((e ∈ S.SE ∧ e ≠ r) ∨ e = r1 ∨ e = r2) ∨ e = dbl) ∧ e ≠ p ∧ e ≠ up) ∨ _
      constructor
      · rintro (⟨he, h1, h2⟩ | h | h | h)
        · exact Or.inl ⟨Or.inl (Or.inl ⟨he, h1⟩), h2, fun h => hupSE (h ▸ he)⟩
        · rcases hul with ⟨hu, hl⟩ | ⟨hu, hl⟩ <;> rw [hl] at h <;> subst h
          · exact Or.inl ⟨Or.inl (Or.inr (Or.inr rfl)), fun h => hr2 (h ▸ hp), fun h => h12 (hu ▸ h).symm⟩
          · exact Or.inl ⟨Or.inl (Or.inr (Or.inl rfl)), fun h => hr1 (h ▸ hp), fun h => h12 (hu ▸ h)⟩
        · subst h; exact Or.inl ⟨Or.inr rfl, fun h => hdb (h ▸ hp), hd1⟩
        · exact Or.inr h
      · rintro (⟨(⟨he, hne⟩ | h | h) | h, h1, h2⟩ | h)
        · exact Or.inl ⟨he, hne, h1⟩
        · subst h; right; left
          rcases hul with ⟨hu, hl⟩ | ⟨hu, hl⟩
          · exact absurd hu.symm h2
          · exact hl.symm
        · subst h; right; left
          rcases hul with ⟨hu, hl⟩ | ⟨hu, hl⟩
          · exact hl.symm
          · exact absurd hu.symm h2
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · intro x y
      rw [hX'']
      constructor
      · rintro (⟨hxy, hne⟩ | h)
        · refine ⟨x, y, Or.inl ⟨hxy, hne⟩, fun h => ?_, ?_, ?_⟩
          · simp only [Prod.mk.injEq] at h
            exact hupSE (h.2 ▸ (S.wfX _ hxy).2)
          · have hx : x ≠ p := fun h => hne (hp_only x y hxy (Or.inl h))
            exact (hrd x hx (fun h => hupSE (h ▸ (S.wfX _ hxy).1))).symm
          · have hy : y ≠ p := fun h => hne (hp_only x y hxy (Or.inr h))
            exact (hrd y hy (fun h => hupSE (h ▸ (S.wfX _ hxy).2))).symm
        · simp only [Prod.mk.injEq] at h
          obtain ⟨hx, hy⟩ := h
          rw [hx, hy]
          refine ⟨dbl, tgt, Or.inr (Or.inr rfl), fun h => ?_, ?_, ?_⟩
          · simp only [Prod.mk.injEq] at h; exact hdb (h.1 ▸ hp)
          · exact (hrd dbl (fun h => hdb (h ▸ hp)) hd1).symm
          · exact (hrd tgt (Ne.symm hptg) (fun h => hupSE (h ▸ htg))).symm
      · rintro ⟨x0, y0, (⟨hxy, hne⟩ | h | h), hne2, rfl, rfl⟩
        · left
          have hx : x0 ≠ p := fun h => hne (hp_only x0 y0 hxy (Or.inl h))
          have hy : y0 ≠ p := fun h => hne (hp_only x0 y0 hxy (Or.inr h))
          rw [hrd x0 hx (fun h => hupSE (h ▸ (S.wfX _ hxy).1)),
            hrd y0 hy (fun h => hupSE (h ▸ (S.wfX _ hxy).2))]
          exact ⟨hxy, hne⟩
        · exact absurd h hne2
        · right
          simp only [Prod.mk.injEq] at h
          obtain ⟨hx, hy⟩ := h
          rw [hx, hy, hrd dbl (fun h => hdb (h ▸ hp)) hd1, hrd tgt (Ne.symm hptg) (fun h => hupSE (h ▸ htg))]
  exact e1.trans (e2.trans e3)

end cross
end PlanarHC

-- ===== Search =====

set_option linter.unusedSectionVars false
namespace PlanarHC

/-- the largest `m < n` with `P m`, if any -/
def maxBelow (P : ℕ → Bool) (n : ℕ) : Option ℕ := ((List.range n).filter P).getLast?

theorem maxBelow_succ (P : ℕ → Bool) (n : ℕ) :
    maxBelow P (n + 1) = if P n then some n else maxBelow P n := by
  unfold maxBelow
  rw [List.range_succ, List.filter_append]
  by_cases h : P n
  · simp [h]
  · simp [h]

theorem maxBelow_spec (P : ℕ → Bool) (n m : ℕ) :
    maxBelow P n = some m ↔ m < n ∧ P m = true ∧ ∀ x, m < x → x < n → P x = false := by
  induction n with
  | zero => simp [maxBelow]
  | succ n ih =>
    rw [maxBelow_succ]
    by_cases h : P n = true
    · rw [if_pos h]
      constructor
      · rintro ⟨⟩; exact ⟨by omega, h, fun x h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3⟩
        by_contra hne
        have : m < n := by
          rcases Nat.lt_or_ge m n with h4 | h4
          · exact h4
          · exact absurd (by simp at hne ⊢; omega) hne
        have := h3 n this (by omega); rw [h] at this; exact absurd this (by simp)
    · rw [if_neg h, ih]
      simp only [Bool.not_eq_true] at h
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun x hx1 hx2 => ?_⟩
        rcases Nat.lt_or_ge x n with h4 | h4
        · exact h3 x hx1 h4
        · have : x = n := by omega
          rw [this]; exact h
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, h2, fun x hx1 hx2 => h3 x hx1 (by omega)⟩
        rcases Nat.lt_or_ge m n with h4 | h4
        · exact h4
        · have : m = n := by omega
          rw [this, h] at h2; exact absurd h2 (by simp)

theorem maxBelow_none (P : ℕ → Bool) (n : ℕ) :
    maxBelow P n = none ↔ ∀ x, x < n → P x = false := by
  induction n with
  | zero => simp [maxBelow]
  | succ n ih =>
    rw [maxBelow_succ]
    by_cases h : P n = true
    · rw [if_pos h]; simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨n, by omega, by simp [h]⟩
    · rw [if_neg h, ih]
      simp only [Bool.not_eq_true] at h
      constructor
      · intro h1 x hx
        rcases Nat.lt_or_ge x n with h4 | h4
        · exact h1 x h4
        · have : x = n := by omega
          rw [this]; exact h
      · intro h1 x hx; exact h1 x (by omega)

/-- the smallest `m` with `lo ≤ m < hi` and `P m`, if any -/
def minIn (P : ℕ → Bool) (lo hi : ℕ) : Option ℕ := ((List.range' lo (hi - lo)).filter P).head?

theorem minIn_spec (P : ℕ → Bool) (lo hi m : ℕ) :
    minIn P lo hi = some m ↔ lo ≤ m ∧ m < hi ∧ P m = true ∧ ∀ x, lo ≤ x → x < m → P x = false := by
  unfold minIn
  generalize hk : hi - lo = k
  induction k generalizing lo with
  | zero =>
    simp only [List.range'_zero, List.filter_nil, List.head?_nil, reduceCtorEq, false_iff, not_and]
    intro h1 h2; omega
  | succ k ih =>
    rw [List.range'_succ, List.filter_cons]
    by_cases h : P lo = true
    · rw [if_pos h]
      simp only [List.head?_cons, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨le_refl _, by omega, h, fun x h1 h2 => by omega⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_contra hne
        have := h4 lo (le_refl _) (by omega); rw [h] at this; exact absurd this (by simp)
    · rw [if_neg h, ih (lo + 1) (by omega)]
      simp only [Bool.not_eq_true] at h
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, h2, h3, fun x hx1 hx2 => ?_⟩
        rcases Nat.lt_or_ge lo x with h5 | h5
        · exact h4 x h5 hx2
        · have : x = lo := by omega
          rw [this]; exact h
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨?_, h2, h3, fun x hx1 hx2 => h4 x (by omega) hx2⟩
        rcases Nat.lt_or_ge lo m with h5 | h5
        · exact h5
        · have : m = lo := by omega
          rw [this, h] at h3; exact absurd h3 (by simp)

theorem minIn_none (P : ℕ → Bool) (lo hi : ℕ) :
    minIn P lo hi = none ↔ ∀ x, lo ≤ x → x < hi → P x = false := by
  unfold minIn
  generalize hk : hi - lo = k
  induction k generalizing lo with
  | zero => simp only [List.range'_zero, List.filter_nil, List.head?_nil, true_iff]; intro x h1 h2; omega
  | succ k ih =>
    rw [List.range'_succ, List.filter_cons]
    by_cases h : P lo = true
    · rw [if_pos h]; simp only [List.head?_cons, reduceCtorEq, false_iff, not_forall]
      exact ⟨lo, le_refl _, by omega, by simp [h]⟩
    · rw [if_neg h, ih (lo + 1) (by omega)]
      simp only [Bool.not_eq_true] at h
      constructor
      · intro h1 x hx1 hx2
        rcases Nat.lt_or_ge lo x with h5 | h5
        · exact h1 x h5 hx2
        · have : x = lo := by omega
          rw [this]; exact h
      · intro h1 x hx1 hx2; exact h1 x (by omega) hx2

end PlanarHC

-- ===== Construct =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC

/-- numeric names `(kind, a, b, x)` -/
abbrev Code := ℕ × ℕ × ℕ × ℕ

/-! ### names -/
def vVC (t : ℕ) : Code := (0, t, 0, 0)
def vSV (p : ℕ) : Code := (1, p, 0, 0)
def vDV (j k : ℕ) : Code := (2, j, k, 0)
def vEV (j k : ℕ) : Code := (3, j, k, 0)
def vP (i x : ℕ) : Code := (4, i, 0, x)
/-- ladder vertex of line `q`; `κ = 0` final ladder, `κ = ι + 1` segment ending at channel `ι` -/
def vL (q κ x : ℕ) : Code := (5, q, κ, x)
def vR (q ι : ℕ) : Code := (6, q, ι, 0)

def eOval (i o l : ℕ) : Code := (0, i, o, l)
def eConn (c : ℕ) : Code := (1, c, 0, 0)
def eSlot (j k t : ℕ) : Code := (2, j, k, t)
def eLoop (j k t : ℕ) : Code := (3, j, k, t)
def eP (i x : ℕ) : Code := (4, i, 0, x)
def eL (q κ x : ℕ) : Code := (5, q, κ, x)
def eR (q ι t : ℕ) : Code := (6, q, ι, t)


namespace PCNF
variable (F : PCNF)

/-- number of lines (literal occurrences) -/
def NN : ℕ := F.J * F.M
/-- number of literal columns -/
def CC : ℕ := 2 * F.n
/-- channel slots per column (upper bound) -/
def WW : ℕ := 4 * F.NN
/-- number of channel indices -/
def II : ℕ := F.CC * F.WW

/-- line `q` (processed top to bottom) sits at clause-column position `spos q` -/
def spos (q : ℕ) : ℕ := F.NN - 1 - q

theorem spos_div_lt (q : ℕ) (hq : q < F.NN) : F.spos q / F.M < F.J := by
  rw [Nat.div_lt_iff_lt_mul F.hM]; unfold spos NN at *; omega

/-- the literal of line `q` (sign, variable) -/
def litN (q : ℕ) : Bool × ℕ :=
  if h : q < F.NN then
    ((F.lit ⟨F.spos q / F.M, F.spos_div_lt q h⟩ ⟨F.spos q % F.M, Nat.mod_lt _ F.hM⟩).1,
     (F.lit ⟨F.spos q / F.M, F.spos_div_lt q h⟩ ⟨F.spos q % F.M, Nat.mod_lt _ F.hM⟩).2.val)
  else (false, 0)

/-- the literal column of line `q` -/
def col (q : ℕ) : ℕ := 2 * (F.n - 1 - (F.litN q).2) + (if (F.litN q).1 then 1 else 0)

/-- number of lines `< q` in column `c` -/
def cnt (c q : ℕ) : ℕ := ((List.range q).filter (fun q' => F.col q' == c)).length

/-- number of occurrences of column `c` -/
def DD (c : ℕ) : ℕ := F.cnt c F.NN

def chC (ι : ℕ) : ℕ := ι / F.WW
def chP (ι : ℕ) : ℕ := ι % F.WW

/-- bundle index of a channel -/
def bund (ι : ℕ) : ℕ :=
  if F.chP ι < 2 * F.DD (F.chC ι) then F.chP ι / 2 else (4 * F.DD (F.chC ι) - 1 - F.chP ι) / 2

/-- rung index (0..3) of a channel; rungs 0, 2 point down -/
def rng (ι : ℕ) : ℕ :=
  if F.chP ι < 2 * F.DD (F.chC ι) then F.chP ι % 2 else 3 - (4 * F.DD (F.chC ι) - 1 - F.chP ι) % 2

def down (ι : ℕ) : Bool := F.rng ι % 2 == 0

/-- line `q` threads channel `ι` -/
def crossesB (q ι : ℕ) : Bool :=
  decide (q < F.NN ∧ ι < F.II ∧ F.chP ι < 4 * F.DD (F.chC ι) ∧ F.bund ι < F.cnt (F.chC ι) q ∧
    (F.chC ι < F.col q ∨ (F.chC ι = F.col q ∧ F.rng ι < 2)))

/-- previous line threading channel `ι` -/
def prevC (q ι : ℕ) : Option ℕ := maxBelow (fun q'' => F.crossesB q'' ι) q
/-- last channel threaded by line `q` before index `ι` -/
def lastX (q ι : ℕ) : Option ℕ := maxBelow (fun ι' => F.crossesB q ι') ι
/-- last line `< q` of column `c` -/
def lastOcc (c q : ℕ) : Option ℕ := maxBelow (fun q'' => F.col q'' == c) q
/-- the line whose final ladder carries channel `ι` -/
def owner (ι : ℕ) : ℕ :=
  (minIn (fun q => F.col q == F.chC ι && F.cnt (F.chC ι) q == F.bund ι) 0 F.NN).getD 0

def ladTlN (x : ℕ) : Option ℕ := if hx : x < 14 then (Inst.ladTl ⟨x, hx⟩).map Fin.val else none
def ladHdN (x : ℕ) : Option ℕ := if hx : x < 14 then (Inst.ladHd ⟨x, hx⟩).map Fin.val else none

/-- the vertex above a crossing on channel `ι` (previous relay, or the top rail vertex) -/
def above (q ι : ℕ) : Code :=
  match F.prevC q ι with
  | some q'' => vR q'' ι
  | none => vL (F.owner ι) 0 (F.rng ι)

/-- the bottom rail vertex of channel `ι` -/
def botV (ι : ℕ) : Code := vL (F.owner ι) 0 (4 + F.rng ι)

def slotArc (q : ℕ) : Code := eSlot (F.spos q / F.M) (F.spos q % F.M) 0
def portC (q : ℕ) : Code := eOval (F.litN q).2 (if (F.litN q).1 then 0 else 1) 0

/-- the arc carrying the XOR target of line `q'` at the start of line `q0` -/
def tgtAt (q' q0 : ℕ) : Code :=
  match F.lastOcc (F.col q') q0 with
  | some q'' => eL q'' 0 8
  | none => F.portC q'

/-- the head arc of line `q` before channel index `ι` -/
def headAt (q ι : ℕ) : Code :=
  match F.lastX q ι with
  | some ι' => eR q ι' 2
  | none => F.slotArc q

def kappaIdx (κ : ℕ) : ℕ := if κ = 0 then F.II else κ - 1

/-- the two arcs replaced by ladder `(q, κ)` -/
def Aarc (q κ : ℕ) : Code := F.headAt q (F.kappaIdx κ)
def Barc (q κ : ℕ) : Code :=
  if κ = 0 then F.tgtAt q q else eR q (κ - 1) (if F.down (κ - 1) then 0 else 1)

/-- endpoints of non-ladder-external arcs -/
def tl0 (e : Code) : Code :=
  match e with
  | (0, a, b, _) => vVC (2 * a + b)
  | (1, a, _, _) => if a = 0 then vVC (2 * F.n) else vSV F.NN
  | (2, a, b, x) => if x = 3 then vEV a b else vSV (a * F.M + b)
  | (3, a, b, x) => if x = 0 then vEV a b else vDV a ((b + 1) % F.M)
  | (4, a, _, x) => match ladTlN x with
      | some y => vP a y
      | none => if x = 0 then vVC (2 * a) else vVC (2 * a + 1)
  | (5, a, b, x) => match ladTlN x with
      | some y => vL a b y
      | none => (0, 0, 0, 0)
  | (6, a, b, x) => if F.down b then (if x = 1 then vR a b else F.above a b)
      else (if x = 0 then F.botV b else vR a b)
  | _ => (0, 0, 0, 0)

def hd0 (e : Code) : Code :=
  match e with
  | (0, a, b, _) => vVC (2 * a + b + 1)
  | (1, a, _, _) => if a = 0 then vSV 0 else vVC 0
  | (2, a, b, x) => if x = 2 then vDV a b else vSV (a * F.M + b + 1)
  | (3, a, b, x) => if x = 0 then vDV a b else vEV a b
  | (4, a, _, x) => match ladHdN x with
      | some y => vP a y
      | none => if x = 1 then vVC (2 * a + 1) else vVC (2 * a + 2)
  | (5, a, b, x) => match ladHdN x with
      | some y => vL a b y
      | none => (0, 0, 0, 0)
  | (6, a, b, x) => if F.down b then (if x = 1 then F.botV b else vR a b)
      else (if x = 0 then vR a b else F.above a b)
  | _ => (0, 0, 0, 0)

/-- global endpoints -/
def tlU (e : Code) : Code :=
  match e with
  | (5, a, b, x) => match ladTlN x with
      | some y => vL a b y
      | none => if x = 0 then F.tl0 (F.Aarc a b) else F.tl0 (F.Barc a b)
  | e => F.tl0 e

def hdU (e : Code) : Code :=
  match e with
  | (5, a, b, x) => match ladHdN x with
      | some y => vL a b y
      | none => if x = 1 then F.hd0 (F.Aarc a b) else F.hd0 (F.Barc a b)
  | e => F.hd0 e

/-- the name universe of the construction -/
abbrev Om : Univ := ⟨Code, Code, F.tlU, F.hdU⟩

end PCNF
end PlanarHC

-- ===== ConstructLem =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
namespace PCNF
variable (F : PCNF)

theorem litN_lt (q : ℕ) (hq : q < F.NN) : (F.litN q).2 < F.n := by
  unfold litN; rw [dif_pos hq]; exact Fin.isLt _

theorem col_lt (q : ℕ) (hq : q < F.NN) : F.col q < F.CC := by
  have := F.litN_lt q hq
  unfold col CC; split_ifs <;> omega

theorem cnt_succ (c q : ℕ) : F.cnt c (q + 1) = F.cnt c q + (if F.col q = c then 1 else 0) := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : F.col q = c <;> simp [h]

theorem cnt_mono (c : ℕ) {q q' : ℕ} (h : q ≤ q') : F.cnt c q ≤ F.cnt c q' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [cnt_succ]; omega

theorem cnt_le (c q : ℕ) : F.cnt c q ≤ q := by
  unfold cnt
  calc _ ≤ (List.range q).length := List.length_filter_le _ _
    _ = q := List.length_range

/-- `cnt c` strictly increases at an occurrence -/
theorem cnt_lt_of_occ (c : ℕ) {q q' : ℕ} (hc : F.col q = c) (h : q < q') : F.cnt c q < F.cnt c q' := by
  have h1 := F.cnt_succ c q
  rw [if_pos hc] at h1
  have := F.cnt_mono c (show q + 1 ≤ q' by omega)
  omega

/-- two occurrences of the same column with the same count coincide -/
theorem occ_inj {c q q' : ℕ} (hc : F.col q = c) (hc' : F.col q' = c) (h : F.cnt c q = F.cnt c q') :
    q = q' := by
  rcases lt_trichotomy q q' with h1 | h1 | h1
  · exact absurd h (Nat.ne_of_lt (F.cnt_lt_of_occ c hc h1))
  · exact h1
  · exact absurd h.symm (Nat.ne_of_lt (F.cnt_lt_of_occ c hc' h1))

/-- every count value below the total is attained by an occurrence -/
theorem exists_occ (c t q : ℕ) (ht : t < F.cnt c q) : ∃ q', q' < q ∧ F.col q' = c ∧ F.cnt c q' = t := by
  induction q with
  | zero => simp [cnt] at ht
  | succ q ih =>
    rw [cnt_succ] at ht
    by_cases hc : F.col q = c
    · rw [if_pos hc] at ht
      rcases Nat.lt_or_ge t (F.cnt c q) with h | h
      · obtain ⟨q', h1, h2, h3⟩ := ih h; exact ⟨q', by omega, h2, h3⟩
      · exact ⟨q, by omega, hc, by omega⟩
    · rw [if_neg hc] at ht
      obtain ⟨q', h1, h2, h3⟩ := ih (by omega); exact ⟨q', by omega, h2, h3⟩

theorem owner_spec (ι : ℕ) (h : F.bund ι < F.DD (F.chC ι)) :
    F.owner ι < F.NN ∧ F.col (F.owner ι) = F.chC ι ∧ F.cnt (F.chC ι) (F.owner ι) = F.bund ι := by
  obtain ⟨q', h1, h2, h3⟩ := F.exists_occ _ _ _ h
  unfold owner
  have hex : ∃ m, minIn (fun q => F.col q == F.chC ι && F.cnt (F.chC ι) q == F.bund ι) 0 F.NN = some m := by
    by_contra hn
    push Not at hn
    have hnone : minIn (fun q => F.col q == F.chC ι && F.cnt (F.chC ι) q == F.bund ι) 0 F.NN = none := by
      cases hm : minIn (fun q => F.col q == F.chC ι && F.cnt (F.chC ι) q == F.bund ι) 0 F.NN with
      | none => rfl
      | some m => exact absurd hm (hn m)
    rw [minIn_none] at hnone
    have := hnone q' (Nat.zero_le _) h1
    simp [h2, h3] at this
  obtain ⟨m, hm⟩ := hex
  rw [hm, Option.getD_some]
  rw [minIn_spec] at hm
  obtain ⟨-, hm1, hm2, -⟩ := hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm2
  exact ⟨hm1, hm2.1, hm2.2⟩

/-- `owner ι < q` iff the bundle of `ι` has started above line `q` -/
theorem owner_lt_iff (ι q : ℕ) (h : F.bund ι < F.DD (F.chC ι)) :
    F.owner ι < q ↔ F.bund ι < F.cnt (F.chC ι) q := by
  obtain ⟨-, h2, h3⟩ := F.owner_spec ι h
  constructor
  · intro hq; rw [← h3]; exact F.cnt_lt_of_occ _ h2 hq
  · intro hq
    by_contra hn
    push Not at hn
    have := F.cnt_mono (F.chC ι) hn
    omega

/-- position of rung `r` of bundle `t` in a column with `D` occurrences -/
def rpos (t D r : ℕ) : ℕ :=
  if r = 0 then 2 * t else if r = 1 then 2 * t + 1 else if r = 2 then 4 * D - 2 * t - 2 else 4 * D - 2 * t - 1

/-- channel index of rung `r` of the final ladder of line `q` -/
def rungCh (q r : ℕ) : ℕ := F.col q * F.WW + rpos (F.cnt (F.col q) q) (F.DD (F.col q)) r

theorem DD_le (c : ℕ) : F.DD c ≤ F.NN := F.cnt_le c F.NN

theorem rank_lt_DD (q : ℕ) (hq : q < F.NN) : F.cnt (F.col q) q < F.DD (F.col q) :=
  F.cnt_lt_of_occ _ rfl hq

theorem rpos_lt (t D r : ℕ) (ht : t < D) (hr : r < 4) : rpos t D r < 4 * D := by
  unfold rpos; split_ifs <;> omega

theorem rungCh_chC (q r : ℕ) (hq : q < F.NN) (hr : r < 4) : F.chC (F.rungCh q r) = F.col q := by
  unfold chC rungCh
  have h1 := rpos_lt _ _ r (F.rank_lt_DD q hq) hr
  have h2 := F.DD_le (F.col q)
  have hW : 0 < F.WW := by unfold WW; omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (by unfold WW; omega)]
  simp

theorem rungCh_chP (q r : ℕ) (hq : q < F.NN) (hr : r < 4) :
    F.chP (F.rungCh q r) = rpos (F.cnt (F.col q) q) (F.DD (F.col q)) r := by
  unfold chP rungCh
  have h1 := rpos_lt _ _ r (F.rank_lt_DD q hq) hr
  have h2 := F.DD_le (F.col q)
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by unfold WW; omega)]

theorem rungCh_bund (q r : ℕ) (hq : q < F.NN) (hr : r < 4) :
    F.bund (F.rungCh q r) = F.cnt (F.col q) q := by
  have h1 := F.rank_lt_DD q hq
  unfold bund; rw [F.rungCh_chC q r hq hr, F.rungCh_chP q r hq hr]
  unfold rpos
  split_ifs <;> omega

theorem rungCh_rng (q r : ℕ) (hq : q < F.NN) (hr : r < 4) : F.rng (F.rungCh q r) = r := by
  have h1 := F.rank_lt_DD q hq
  unfold rng; rw [F.rungCh_chC q r hq hr, F.rungCh_chP q r hq hr]
  unfold rpos
  split_ifs <;> omega

theorem rungCh_owner (q r : ℕ) (hq : q < F.NN) (hr : r < 4) : F.owner (F.rungCh q r) = q := by
  have hb := F.rungCh_bund q r hq hr
  have hc := F.rungCh_chC q r hq hr
  obtain ⟨-, h2, h3⟩ := F.owner_spec (F.rungCh q r) (by rw [hb, hc]; exact F.rank_lt_DD q hq)
  rw [hc] at h2 h3; rw [hb] at h3
  exact F.occ_inj h2 rfl h3

end PCNF
end PlanarHC


/-- marker for part 1 of the planar Hamiltonian cycle reduction -/
def PlanarHC_part1 : Unit := ()



-- Prove2me | solution 1 for MinDegST.Red.parse_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:29:26.193773+00:00
-- url     : https://prove2.me/submissions/a78ead9f-9b55-40ad-9e94-a0d1bcbe8095

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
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

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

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

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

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
/-! The abstract model of the region procedure on a rooted tree: connected node sets, the merge
step, and the union-find state with union by size. -/

set_option autoImplicit false

namespace MinDegST.Reg

open Function

/-! ## Rooted trees -/

/-! ## The merge step -/

/-! ## The family of classes -/

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

end uf

/-! ## Ancestors, and the parent of the deeper top -/

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

end anc

/-! ## One merge step from the invariant of the merge loop -/

end MinDegST.Reg
end

section
/-! The union-find part of the program: `find`, `cover`, `union`, `merge`. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Memory layout -/

/-! ## `find` -/

section findsec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

end findsec

/-! ## `cover` and `union` -/

section uops
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

end uops

/-! ## `merge` -/

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

end msec

end MinDegST.Reg
end

section
/-! The region procedure on one molecule: breadth-first search, initial regions, the queue of
covered nodes, and the output of the regions. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Linked lists -/

theorem LList.mono {σ σ' : Regs} {lo hi hi' : ℕ} (hh : hi ≤ hi')
    (e : ∀ a, lo ≤ a → a < hi → σ' a = σ a) {p : ℤ} {l : List ℕ} (h : LList σ lo hi p l) :
    LList σ' lo hi' p l := by
  induction l generalizing p with
  | nil => exact h
  | cons w t ih =>
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := h
    refine ⟨a, h1, h2, by omega, by rw [e a h2 (by omega)]; exact h4, ?_⟩
    rw [e (a + 1) (by omega) (by omega)]
    exact ih h5

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Breadth-first search -/

end
end MinDegST.Reg
end

section
/-! The rest of the region procedure on one molecule: initial regions, the queue of covered
nodes, the member lists and the output; and the statement about the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## The frame of the whole procedure -/

/-! ## Initial regions -/

/-! ## The queue of covered nodes -/

/-! ## Member lists -/

end
end MinDegST.Reg
end

section
/-! The output of the regions of one molecule, and the specification of the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem Seg.congr {σ σ' : Regs} {a : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ b, a ≤ b → b < a + l.length → σ' b = σ b) : Seg σ' a l := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Member lists -/

/-! ## Output -/

/-! ## The whole procedure -/

end
end MinDegST.Reg
end

section
/-! Building the adjacency lists from the input, and the final output block. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Adjacency lists of an edge list -/

theorem eadj_snoc (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : eadj (es ++ [e]) = addEdge (eadj es) e := by
  simp [eadj]

theorem pairs_length (es : List (ℕ × ℕ)) : (pairs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem Seg.get {σ : Regs} {a x p : ℕ} {I pre post : List ℕ} (h : Seg σ a I)
    (e : I = pre ++ x :: post) (hp : p = a + pre.length) : σ p = (x : ℤ) := by
  subst e hp
  rw [h pre.length (by simp)]
  simp

/-! ## Pushing onto a list -/

theorem push_raw {V : ℕ} {σ : Regs} {h w free : ℕ} (h80 : σ 80 = (h : ℤ)) (h81 : σ 81 = (w : ℤ))
    (h21 : σ 21 = (free : ℤ)) (h3 : σ 3 = ((1 : ℕ) : ℤ)) (hh : 128 ≤ h) (hhf : h < free)
    (hV : free + 2 ≤ V) :
    Runs V push σ (fun t σ' => t = 6 ∧ σ' free = (w : ℤ) ∧ σ' (free + 1) = σ h ∧
      σ' h = (free : ℤ) ∧ σ' 21 = ((free + 2 : ℕ) : ℤ) ∧
      (∀ a, a ≠ 21 → a ≠ 82 → a ≠ 83 → a ≠ free → a ≠ free + 1 → a ≠ h → σ' a = σ a)) := by
  unfold push
  refine r_seq (r_storeN free (w : ℤ) h21 h81 ?_)
  refine r_seq (r_addN free 1 (by simp (disch := omega) only [update_of_ne, h21])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN h (σ h) (by simp (disch := omega) only [update_of_ne, h80])
    (by simp (disch := omega) only [update_of_ne]) ?_)
  refine r_seq (r_storeN (free + 1) (σ h) (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_storeN h (free : ℤ) (by simp (disch := omega) only [update_of_ne, h80])
    (by simp (disch := omega) only [update_of_ne, h21]) ?_)
  refine r_addN (free + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_
  refine ⟨rfl, ?_, ?_, ?_, by rw [update_self], ?_⟩
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · intro a h1 h2 h3' h4 h5 h6
    simp only [update_of_ne h1, update_of_ne h2, update_of_ne h3', update_of_ne h4,
      update_of_ne h5, update_of_ne h6]

theorem Heap.frame {n H0 free : ℕ} {g f : ℕ → List ℕ} {σ σ' : Regs} (h : Heap n H0 free g f σ)
    (e21 : σ' 21 = σ 21)
    (e : ∀ a, (H0 ≤ a ∧ a < H0 + 2 * n) ∨ (H0 + 15 * n + 8 ≤ a ∧ a < free) → σ' a = σ a) :
    Heap n H0 free g f σ' where
  r21 := by rw [e21]; exact h.r21
  lo := h.lo
  g v hv := by
    rw [e _ (by omega)]
    exact (h.g v hv).mono le_rfl (fun a h1 h2 => e a (by omega))
  f v hv := by
    rw [e _ (by omega)]
    exact (h.f v hv).mono le_rfl (fun a h1 h2 => e a (by omega))

/-- Only registers `21, 80 … 83`, the list heads and the heap change. -/
def HFrame (n H0 free : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 21 → (a < 80 ∨ 84 ≤ a) → (a < H0 ∨ H0 + 2 * n ≤ a) → a < free → σ' a = σ a

theorem pushG_spec {V n H0 free : ℕ} {g f : ℕ → List ℕ} {σ : Regs} (h : Heap n H0 free g f σ)
    {x w : ℕ} (hx : x < n) (h80 : σ 80 = ((H0 + x : ℕ) : ℤ)) (h81 : σ 81 = (w : ℤ))
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (hH : 128 ≤ H0) (hV : free + 2 ≤ V) :
    Runs V push σ (fun t σ' => t = 6 ∧ Heap n H0 (free + 2) (add1 g x w) f σ' ∧
      HFrame n H0 free σ σ' ∧ σ' 80 = σ 80) := by
  have hlo := h.lo
  refine r_mono (push_raw h80 h81 h.r21 h3 (by omega) (by omega) hV) ?_
  rintro t σ' ⟨ht, e1, e2, e3, e4, e⟩
  have eold : ∀ a, H0 + 15 * n + 8 ≤ a → a < free → σ' a = σ a := fun a h1 h2 =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ehead : ∀ a, H0 ≤ a → a < H0 + 2 * n → a ≠ H0 + x → σ' a = σ a := fun a h1 h2 h3' =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) h3'
  refine ⟨ht, ⟨e4, by omega, fun v hv => ?_, fun v hv => ?_⟩, fun a h1 h2 h3' h4 =>
    e a h1 (by omega) (by omega) (by omega) (by omega) (by omega),
    e 80 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · by_cases hvx : v = x
    · subst hvx
      rw [add1, update_self, e3]
      refine ⟨free, rfl, hlo, le_rfl, e1, ?_⟩
      rw [e2]
      exact (h.g v hv).mono (by omega) eold
    · rw [add1, update_of_ne hvx, ehead _ (by omega) (by omega) (by omega)]
      exact (h.g v hv).mono (by omega) eold
  · rw [ehead _ (by omega) (by omega) (by omega)]
    exact (h.f v hv).mono (by omega) eold

theorem pushF_spec {V n H0 free : ℕ} {g f : ℕ → List ℕ} {σ : Regs} (h : Heap n H0 free g f σ)
    {x w : ℕ} (hx : x < n) (h80 : σ 80 = ((H0 + n + x : ℕ) : ℤ)) (h81 : σ 81 = (w : ℤ))
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (hH : 128 ≤ H0) (hV : free + 2 ≤ V) :
    Runs V push σ (fun t σ' => t = 6 ∧ Heap n H0 (free + 2) g (add1 f x w) σ' ∧
      HFrame n H0 free σ σ' ∧ σ' 80 = σ 80) := by
  have hlo := h.lo
  refine r_mono (push_raw h80 h81 h.r21 h3 (by omega) (by omega) hV) ?_
  rintro t σ' ⟨ht, e1, e2, e3, e4, e⟩
  have eold : ∀ a, H0 + 15 * n + 8 ≤ a → a < free → σ' a = σ a := fun a h1 h2 =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ehead : ∀ a, H0 ≤ a → a < H0 + 2 * n → a ≠ H0 + n + x → σ' a = σ a := fun a h1 h2 h3' =>
    e a (by omega) (by omega) (by omega) (by omega) (by omega) h3'
  refine ⟨ht, ⟨e4, by omega, fun v hv => ?_, fun v hv => ?_⟩, fun a h1 h2 h3' h4 =>
    e a h1 (by omega) (by omega) (by omega) (by omega) (by omega),
    e 80 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · rw [ehead _ (by omega) (by omega) (by omega)]
    exact (h.g v hv).mono (by omega) eold
  · by_cases hvx : v = x
    · subst hvx
      rw [add1, update_self, e3]
      refine ⟨free, rfl, hlo, le_rfl, e1, ?_⟩
      rw [e2]
      exact (h.f v hv).mono (by omega) eold
    · rw [add1, update_of_ne hvx, ehead _ (by omega) (by omega) (by omega)]
      exact (h.f v hv).mono (by omega) eold

/-! ## Reading edges -/

/-- Registers `1 … 20` and `22 … 26` and the input are not touched by the parsing loops. -/
theorem fedge_spec {V n H0 free : ℕ} {g f : ℕ → List ℕ} {σ : Regs} (h : Heap n H0 free g f σ)
    {a b p : ℕ} (ha : a < n) (hb : b < n) (h27 : σ 27 = (p : ℤ)) (e1 : σ p = (a : ℤ))
    (e2 : σ (p + 1) = (b : ℤ)) (hp : 128 ≤ p) (hpH : p + 2 ≤ H0)
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h6 : σ 6 = ((H0 + n : ℕ) : ℤ)) (hH : 128 ≤ H0)
    (hV : free + 4 ≤ V) :
    Runs V fedge σ (fun t σ' => t = 20 ∧ Heap n H0 (free + 4) g (addEdge f (a, b)) σ' ∧
      σ' 27 = ((p + 2 : ℕ) : ℤ) ∧ σ' 33 = (a : ℤ) ∧ σ' 34 = (b : ℤ) ∧
      (∀ x, x ≠ 21 → x ≠ 27 → x ≠ 33 → x ≠ 34 → (x < 80 ∨ 84 ≤ x) →
        (x < H0 ∨ H0 + 2 * n ≤ x) → x < free → σ' x = σ x)) := by
  have hlo := h.lo
  have hpV : p + 2 ≤ V := by omega
  unfold fedge
  refine r_seq (r_loadN p (a : ℤ) h27 e1 ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h27])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1) (b : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e2]) ?_)
  refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n) a (by simp (disch := omega) only [update_of_ne, h6])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_copy ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update σ 33 (a : ℤ)) 27
      ((p + 1 : ℕ) : ℤ)) 34 (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + n + a : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have e34 : τ 34 = (b : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  rw [e34]
  obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update τ 81 (b : ℤ) := ⟨_, rfl⟩
  rw [← hτ1]
  have k1 : ∀ x, x ≠ 27 → x ≠ 33 → x ≠ 34 → x ≠ 80 → x ≠ 81 → τ1 x = σ x := by
    intro x x1 x2 x3 x4 x5
    rw [hτ1, hτ]
    simp only [update_of_ne x1, update_of_ne x2, update_of_ne x3, update_of_ne x4,
      update_of_ne x5]
  have h1 : Heap n H0 free g f τ1 :=
    h.frame (k1 21 (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun x hx => k1 x (by omega) (by omega) (by omega) (by omega) (by omega))
  have t33 : τ1 33 = (a : ℤ) := by
    rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t34 : τ1 34 = (b : ℤ) := by rw [hτ1, update_of_ne (by omega)]; exact e34
  have t27 : τ1 27 = ((p + 2 : ℕ) : ℤ) := by
    rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_mono (pushF_spec h1 (x := a) (w := b) ha
    (by rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [hτ1, update_self])
    (by rw [k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3) hH
    (by omega)) ?_)
  rintro t σ2 ⟨ht, h2, f2, _⟩
  have f2' : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free →
      σ2 x = τ1 x := f2
  have r6 : σ2 6 = ((H0 + n : ℕ) : ℤ) := by
    rw [f2' 6 (by omega) (by omega) (by omega) (by omega),
      k1 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h6
  have r34 : σ2 34 = (b : ℤ) := by
    rw [f2' 34 (by omega) (by omega) (by omega) (by omega)]; exact t34
  have r33 : σ2 33 = (a : ℤ) := by
    rw [f2' 33 (by omega) (by omega) (by omega) (by omega)]; exact t33
  have r3 : σ2 3 = ((1 : ℕ) : ℤ) := by
    rw [f2' 3 (by omega) (by omega) (by omega) (by omega),
      k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3
  refine r_seq (r_addN (H0 + n) b r6 r34 (by omega) ?_)
  refine r_seq (r_copy ?_)
  have e33 : (update σ2 80 ((H0 + n + b : ℕ) : ℤ)) 33 = (a : ℤ) := by
    rw [update_of_ne (by omega)]; exact r33
  rw [e33]
  obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update σ2 80 ((H0 + n + b : ℕ) : ℤ)) 81 (a : ℤ) :=
    ⟨_, rfl⟩
  rw [← hτ3]
  have k3 : ∀ x, x ≠ 80 → x ≠ 81 → τ3 x = σ2 x := by
    intro x x1 x2
    rw [hτ3, update_of_ne x2, update_of_ne x1]
  have h3' : Heap n H0 (free + 2) g (add1 f a b) τ3 :=
    h2.frame (k3 21 (by omega) (by omega)) (fun x hx => k3 x (by omega) (by omega))
  refine r_mono (pushF_spec h3' (x := b) (w := a) hb
    (by rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [hτ3, update_self])
    (by rw [k3 3 (by omega) (by omega)]; exact r3) hH (by omega)) ?_
  rintro t2 σ4 ⟨ht2, h4, f4, _⟩
  have f4' : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free + 2 →
      σ4 x = τ3 x := f4
  have keep : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free →
      σ4 x = τ1 x := fun x x1 x2 x3 x4 => by
    rw [f4' x x1 x2 x3 (by omega), k3 x (by omega) (by omega), f2' x x1 x2 x3 x4]
  refine ⟨by omega, h4, ?_, ?_, ?_, ?_⟩
  · rw [keep 27 (by omega) (by omega) (by omega) (by omega)]; exact t27
  · rw [keep 33 (by omega) (by omega) (by omega) (by omega)]; exact t33
  · rw [keep 34 (by omega) (by omega) (by omega) (by omega)]; exact t34
  · intro x x1 x2 x3 x4 x5 x6 x7
    rw [keep x x1 x5 x6 x7]
    exact k1 x x2 x3 x4 (by omega) (by omega)

/-! ## Set-up and output -/

end MinDegST.Reg
end

section
/-! Specification of the program for one molecule given by its local data. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## The input -/

/-- Registers outside the parsing temporaries, the list heads, the degree array and the heap are
unchanged. -/
def PKeep (n H0 : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 21 → (a < 24 ∨ 40 ≤ a) → (a < 80 ∨ 84 ≤ a) → (a < H0 ∨ H0 + 3 * n ≤ a) →
    a < H0 + 15 * n + 8 → σ' a = σ a

theorem PKeep.refl (n H0 : ℕ) (σ : Regs) : PKeep n H0 σ σ := fun _ _ _ _ _ _ => rfl

section
variable {V n H0 B Len : ℕ}

theorem Lay.keep {I : List ℕ} {σ σ' : Regs} (h : Lay V n H0 B Len I σ) (k : PKeep n H0 σ σ') :
    Lay V n H0 B Len I σ' where
  base := h.base
  h0 := h.h0
  bound := h.bound
  len := h.len
  seg := h.seg.congr (fun b h1 h2 => by
    have := h.h0
    have := h.base
    have := h.len
    exact k b (by omega) (by omega) (by omega) (by omega) (by omega))
  r3 := by
    have := h.h0; have := h.base
    rw [k 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r3
  r5 := by
    have := h.h0; have := h.base
    rw [k 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r5
  r6 := by
    have := h.h0; have := h.base
    rw [k 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r6
  r7 := by
    have := h.h0; have := h.base
    rw [k 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h.r7

/-! ## Node records -/

/-! ## The forest edges -/

/-! ## All node records -/

/-! ## Parsing -/

end

/-! ## The program for one molecule -/

end MinDegST.Reg
end

section
/-! Specification of the program for the whole graph and a list of molecules. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## The input -/

section
variable {V n H0 B Len : ℕ}

/-! ## Reading the two edge lists -/

theorem gedge_spec {I : List ℕ} {free i0 : ℕ} {g f : ℕ → List ℕ} {σ : Regs}
    (lay : Lay V n H0 B Len I σ) (heap : Heap n H0 free g f σ)
    {a b p : ℕ} (ha : a < n) (hb : b < n) (h27 : σ 27 = (p : ℤ)) (e1 : σ p = (a : ℤ))
    (e2 : σ (p + 1) = (b : ℤ)) (hp : 128 ≤ p) (hpH : p + 2 ≤ H0) (h28 : σ 28 = (i0 : ℤ))
    (hi0 : i0 + 1 ≤ V) (hV : free + 4 ≤ V) :
    Runs V gedgeBody σ (fun t σ' => t ≤ 22 ∧ Heap n H0 (free + 4) (addEdge g (a, b)) f σ' ∧
      σ' 27 = ((p + 2 : ℕ) : ℤ) ∧ σ' 28 = ((i0 + 1 : ℕ) : ℤ) ∧
      (∀ x, x ≠ 21 → x ≠ 27 → x ≠ 28 → x ≠ 33 → x ≠ 34 → (x < 80 ∨ 84 ≤ x) →
        (x < H0 ∨ H0 + 2 * n ≤ x) → x < free → σ' x = σ x)) := by
  have hlo := heap.lo
  have hH : 128 ≤ H0 := by omega
  have h3 := lay.r3
  have h5 := lay.r5
  have hbnd := lay.bound
  unfold gedgeBody
  refine r_seq (r_loadN p (a : ℤ) h27 e1 ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h27])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1) (b : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e2]) ?_)
  refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_addN H0 a (by simp (disch := omega) only [update_of_ne, h5])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_copy ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update σ 33 (a : ℤ)) 27
      ((p + 1 : ℕ) : ℤ)) 34 (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + a : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hτ]
  have e34 : τ 34 = (b : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  rw [e34]
  obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update τ 81 (b : ℤ) := ⟨_, rfl⟩
  rw [← hτ1]
  have k1 : ∀ x, x ≠ 27 → x ≠ 33 → x ≠ 34 → x ≠ 80 → x ≠ 81 → τ1 x = σ x := by
    intro x x1 x2 x3 x4 x5
    rw [hτ1, hτ]
    simp only [update_of_ne x1, update_of_ne x2, update_of_ne x3, update_of_ne x4,
      update_of_ne x5]
  have h1 : Heap n H0 free g f τ1 :=
    heap.frame (k1 21 (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun x hx => k1 x (by omega) (by omega) (by omega) (by omega) (by omega))
  have t33 : τ1 33 = (a : ℤ) := by
    rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t34 : τ1 34 = (b : ℤ) := by rw [hτ1, update_of_ne (by omega)]; exact e34
  have t27 : τ1 27 = ((p + 2 : ℕ) : ℤ) := by
    rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_mono (pushG_spec h1 (x := a) (w := b) ha
    (by rw [hτ1, hτ]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [hτ1, update_self])
    (by rw [k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3) hH
    (by omega)) ?_)
  rintro t σ2 ⟨ht, h2, f2, _⟩
  have f2' : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free →
      σ2 x = τ1 x := f2
  have r5 : σ2 5 = (H0 : ℤ) := by
    rw [f2' 5 (by omega) (by omega) (by omega) (by omega),
      k1 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5
  have r34 : σ2 34 = (b : ℤ) := by
    rw [f2' 34 (by omega) (by omega) (by omega) (by omega)]; exact t34
  have r33 : σ2 33 = (a : ℤ) := by
    rw [f2' 33 (by omega) (by omega) (by omega) (by omega)]; exact t33
  have r3 : σ2 3 = ((1 : ℕ) : ℤ) := by
    rw [f2' 3 (by omega) (by omega) (by omega) (by omega),
      k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3
  refine r_seq (r_addN H0 b r5 r34 (by omega) ?_)
  refine r_seq (r_copy ?_)
  have e33 : (update σ2 80 ((H0 + b : ℕ) : ℤ)) 33 = (a : ℤ) := by
    rw [update_of_ne (by omega)]; exact r33
  rw [e33]
  obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update σ2 80 ((H0 + b : ℕ) : ℤ)) 81 (a : ℤ) := ⟨_, rfl⟩
  rw [← hτ3]
  have k3 : ∀ x, x ≠ 80 → x ≠ 81 → τ3 x = σ2 x := by
    intro x x1 x2
    rw [hτ3, update_of_ne x2, update_of_ne x1]
  have h3' : Heap n H0 (free + 2) (add1 g a b) f τ3 :=
    h2.frame (k3 21 (by omega) (by omega)) (fun x hx => k3 x (by omega) (by omega))
  refine r_seq (r_mono (pushG_spec h3' (x := b) (w := a) hb
    (by rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [hτ3, update_self])
    (by rw [k3 3 (by omega) (by omega)]; exact r3) hH (by omega)) ?_)
  rintro t2 σ4 ⟨ht2, h4, f4, _⟩
  have f4' : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free + 2 →
      σ4 x = τ3 x := f4
  have keep : ∀ x, x ≠ 21 → (x < 80 ∨ 84 ≤ x) → (x < H0 ∨ H0 + 2 * n ≤ x) → x < free →
      σ4 x = τ1 x := fun x x1 x2 x3 x4 => by
    rw [f4' x x1 x2 x3 (by omega), k3 x (by omega) (by omega), f2' x x1 x2 x3 x4]
  have s28 : σ4 28 = (i0 : ℤ) := by
    rw [keep 28 (by omega) (by omega) (by omega) (by omega),
      k1 28 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h28
  have s3 : σ4 3 = ((1 : ℕ) : ℤ) := by
    rw [keep 3 (by omega) (by omega) (by omega) (by omega),
      k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3
  refine r_addN i0 1 s28 s3 hi0 ?_
  obtain ⟨σ5, hσ5⟩ : ∃ σ5, σ5 = update σ4 28 ((i0 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hσ5]
  have e5 : ∀ x, x ≠ 28 → σ5 x = σ4 x := fun x hx => by rw [hσ5, update_of_ne hx]
  refine ⟨by omega, ?_, ?_, by rw [hσ5, update_self], ?_⟩
  · exact h4.frame (e5 21 (by omega)) (fun x hx => e5 x (by omega))
  · rw [e5 27 (by omega), keep 27 (by omega) (by omega) (by omega) (by omega)]; exact t27
  · intro x x1 x2 x3 x4 x5 x6 x7 x8
    rw [e5 x x3, keep x x1 x6 x7 x8]
    exact k1 x x2 x4 x5 (by omega) (by omega)

end

/-! ## The molecule loop -/

section
variable {V n H0 B Len k free N off : ℕ} {es fs : List (ℕ × ℕ)} {ms : List (ℕ × ℕ × ℕ)}
variable {T : ℕ → Finset ℕ} {pr dep : ℕ → ℕ → ℕ} {path : ℕ → ℕ → ℕ → Finset ℕ}

end

/-! ## The whole program -/

end MinDegST.Reg
end

section
/-! The edge loops do not write above the heap. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem exec_det {V : ℕ} {s : Stmt} {σ σ1 : Regs} {k1 : ℕ} (h1 : Exec V s σ k1 σ1) :
    ∀ {σ2 : Regs} {k2 : ℕ}, Exec V s σ k2 σ2 → k1 = k2 ∧ σ1 = σ2 := by
  induction h1 with
  | skip => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | const => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | copy => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | add => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | sub => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | mul => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | div => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | mod => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | load => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | store => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | seq _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro _ _ h
    cases h with
    | seq _ _ _ _ _ _ _ a b =>
      obtain ⟨rfl, rfl⟩ := ih1 a
      obtain ⟨rfl, rfl⟩ := ih2 b
      exact ⟨rfl, rfl⟩
  | ifle_t _ _ _ _ _ _ _ hc _ ih =>
    intro _ _ h
    cases h with
    | ifle_t _ _ _ _ _ _ _ _ a =>
      obtain ⟨rfl, rfl⟩ := ih a
      exact ⟨rfl, rfl⟩
    | ifle_f _ _ _ _ _ _ _ hn _ => exact absurd hc hn
  | ifle_f _ _ _ _ _ _ _ hc _ ih =>
    intro _ _ h
    cases h with
    | ifle_t _ _ _ _ _ _ _ hn _ => exact absurd hn hc
    | ifle_f _ _ _ _ _ _ _ _ a =>
      obtain ⟨rfl, rfl⟩ := ih a
      exact ⟨rfl, rfl⟩
  | while_done _ _ _ _ hc =>
    intro _ _ h
    cases h with
    | while_done => exact ⟨rfl, rfl⟩
    | while_step _ _ _ _ _ _ _ _ hn _ _ => exact absurd hn hc
  | while_step _ _ _ _ _ _ _ _ hc _ _ ih1 ih2 =>
    intro _ _ h
    cases h with
    | while_done _ _ _ _ hn => exact absurd hc hn
    | while_step _ _ _ _ _ _ _ _ _ a b =>
      obtain ⟨rfl, rfl⟩ := ih1 a
      obtain ⟨rfl, rfl⟩ := ih2 b
      exact ⟨rfl, rfl⟩

theorem r_and {V : ℕ} {s : Stmt} {σ : Regs} {P : ℕ → Regs → Prop} {Q : Regs → Prop}
    (h1 : Runs V s σ P) (h2 : Runs V s σ (fun _ σ' => Q σ')) :
    Runs V s σ (fun k σ' => P k σ' ∧ Q σ') := by
  obtain ⟨k, σ', e, h⟩ := h1
  obtain ⟨k2, σ2, e2, h'⟩ := h2
  obtain ⟨_, rfl⟩ := exec_det e e2
  exact ⟨k, σ', e, h, h'⟩

variable {V n H0 B Len : ℕ}

theorem two_push {free x y a b M : ℕ} {σ : Regs} (h21 : σ 21 = (free : ℤ))
    (h80 : σ 80 = (x : ℤ)) (h81 : σ 81 = (a : ℤ)) (h3 : σ 3 = ((1 : ℕ) : ℤ)) (hx : 128 ≤ x)
    (hxf : x < free) (hy : 128 ≤ y) (hyf : y < free) (hV : free + 4 ≤ V) (hM : free + 4 ≤ M)
    {s : Stmt} {R : ℕ} (hR : 84 ≤ R ∨ (R < 80 ∧ R ≠ 21)) (hR0 : R < 128)
    (hs : ∀ τ : Regs, (∀ c, 84 ≤ c → c < 128 → τ c = σ c) → (∀ c, c < 80 → c ≠ 21 → τ c = σ c) →
      (∀ c, M ≤ c → τ c = σ c) → τ 21 = ((free + 2 : ℕ) : ℤ) →
      Runs V s τ (fun _ τ' => τ' 80 = (y : ℤ) ∧ τ' 81 = (b : ℤ) ∧
        (∀ c, c ≠ 80 → c ≠ 81 → τ' c = τ c))) :
    Runs V (.seq push (.seq s push)) σ (fun _ σ' => ∀ c, M ≤ c → σ' c = σ c) := by
  refine r_seq (r_mono (push_raw h80 h81 h21 h3 hx hxf (by omega)) ?_)
  rintro t1 σ1 ⟨_, _, _, _, e21, e⟩
  refine r_seq (r_mono (hs σ1 (fun c c1 c2 => e c (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))
    (fun c c1 c2 => e c c2 (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun c c1 => e c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) e21) ?_)
  rintro t2 σ2 ⟨a80, a81, k⟩
  refine r_mono (push_raw (free := free + 2) a80 a81
    (by rw [k 21 (by omega) (by omega)]; exact e21)
    (by rw [k 3 (by omega) (by omega), e 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact h3) hy (by omega) (by omega)) ?_
  rintro t3 σ3 ⟨_, _, _, _, _, e'⟩ c hc
  rw [e' c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    k c (by omega) (by omega)]
  exact e c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem fedge_hi {free : ℕ} {g f : ℕ → List ℕ} {σ : Regs} (h : Heap n H0 free g f σ)
    {a b p : ℕ} (ha : a < n) (hb : b < n) (h27 : σ 27 = (p : ℤ)) (e1 : σ p = (a : ℤ))
    (e2 : σ (p + 1) = (b : ℤ)) (hp : 128 ≤ p) (hpH : p + 2 ≤ H0)
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h6 : σ 6 = ((H0 + n : ℕ) : ℤ)) (hH : 128 ≤ H0)
    (hV : free + 4 ≤ V) :
    Runs V fedge σ (fun _ σ' => ∀ c, free + 4 ≤ c → σ' c = σ c) := by
  have hlo := h.lo
  have h21 := h.r21
  unfold fedge
  refine r_seq (r_loadN p (a : ℤ) h27 e1 ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h27])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1) (b : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e2]) ?_)
  refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n) a (by simp (disch := omega) only [update_of_ne, h6])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_copy ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update (update σ 33 (a : ℤ)) 27
      ((p + 1 : ℕ) : ℤ)) 34 (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + n + a : ℕ) : ℤ)) 81
      (b : ℤ) := ⟨_, rfl⟩
  have eτ : update (update (update (update (update (update σ 33 (a : ℤ)) 27 ((p + 1 : ℕ) : ℤ)) 34
      (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + n + a : ℕ) : ℤ)) 81
      ((update (update (update (update (update σ 33 (a : ℤ)) 27 ((p + 1 : ℕ) : ℤ)) 34
      (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + n + a : ℕ) : ℤ)) 34) = τ := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  rw [eτ]
  have k1 : ∀ x, x ≠ 27 → x ≠ 33 → x ≠ 34 → x ≠ 80 → x ≠ 81 → τ x = σ x := by
    intro x x1 x2 x3 x4 x5
    rw [hτ]
    simp only [update_of_ne x1, update_of_ne x2, update_of_ne x3, update_of_ne x4,
      update_of_ne x5]
  have t33 : τ 33 = (a : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t34 : τ 34 = (b : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have assoc : ∀ (s t u v : Stmt) (σ : Regs) (R : ℕ → Regs → Prop),
      Runs V (.seq s (.seq (.seq t u) v)) σ R → Runs V (.seq s (.seq t (.seq u v))) σ R := by
    intro s t u v σ R h
    obtain ⟨k, σ', ex, hR⟩ := h
    cases ex with
    | seq _ _ _ _ _ k1 k2 x y =>
      cases y with
      | seq _ _ _ _ _ k3 k4 z w =>
        cases z with
        | seq _ _ _ _ _ k5 k6 z1 z2 =>
          refine ⟨_, _, .seq _ _ _ _ _ _ _ x (.seq _ _ _ _ _ _ _ z1 (.seq _ _ _ _ _ _ _ z2 w)), ?_⟩
          rwa [show k1 + (k5 + (k6 + k4)) = k1 + (k5 + k6 + k4) by omega]
  refine assoc _ _ _ _ _ _ ?_
  refine r_mono (two_push (free := free) (x := H0 + n + a) (y := H0 + n + b) (a := b) (b := a)
    (M := free + 4) (R := 27)
    ((k1 21 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h21)
    (by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self])
    (by rw [hτ, update_self])
    (by rw [k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3)
    (by omega) (by omega) (by omega) (by omega) hV le_rfl (by omega) (by omega)
    (fun τ1 f1 f2 _ _ => ?_)) (fun _ σ' h c hc => ?_)
  · have r6 : τ1 6 = ((H0 + n : ℕ) : ℤ) := by
      rw [f2 6 (by omega) (by omega), k1 6 (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact h6
    have r34 : τ1 34 = (b : ℤ) := by rw [f2 34 (by omega) (by omega)]; exact t34
    have r33 : τ1 33 = (a : ℤ) := by rw [f2 33 (by omega) (by omega)]; exact t33
    refine r_seq (r_addN (H0 + n) b r6 r34 (by omega) ?_)
    refine r_copy ?_
    refine ⟨?_, ?_, fun c c1 c2 => ?_⟩
    · simp (disch := omega) only [update_of_ne, update_self]
    · simp (disch := omega) only [update_of_ne, update_self, r33]
    · simp only [update_of_ne c1, update_of_ne c2]
  · rw [h c hc]
    exact k1 c (by omega) (by omega) (by omega) (by omega) (by omega)

theorem gedge_hi {I : List ℕ} {free i0 : ℕ} {g f : ℕ → List ℕ} {σ : Regs}
    (lay : Lay V n H0 B Len I σ) (heap : Heap n H0 free g f σ)
    {a b p : ℕ} (ha : a < n) (hb : b < n) (h27 : σ 27 = (p : ℤ)) (e1 : σ p = (a : ℤ))
    (e2 : σ (p + 1) = (b : ℤ)) (hp : 128 ≤ p) (hpH : p + 2 ≤ H0) (h28 : σ 28 = (i0 : ℤ))
    (hi0 : i0 + 1 ≤ V) (hV : free + 4 ≤ V) :
    Runs V gedgeBody σ (fun _ σ' => ∀ c, free + 4 ≤ c → σ' c = σ c) := by
  have hlo := heap.lo
  have hH : 128 ≤ H0 := by have := lay.h0; have := lay.base; omega
  have h3 := lay.r3
  have h5 := lay.r5
  have h21 := heap.r21
  unfold gedgeBody
  refine r_seq (r_loadN p (a : ℤ) h27 e1 ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h27])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1) (b : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e2]) ?_)
  refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_addN H0 a (by simp (disch := omega) only [update_of_ne, h5])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_copy ?_)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = update (update (update (update (update (update σ 33 (a : ℤ)) 27
      ((p + 1 : ℕ) : ℤ)) 34 (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + a : ℕ) : ℤ)) 81
      (b : ℤ) := ⟨_, rfl⟩
  have eτ : update (update (update (update (update (update σ 33 (a : ℤ)) 27 ((p + 1 : ℕ) : ℤ)) 34
      (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + a : ℕ) : ℤ)) 81
      ((update (update (update (update (update σ 33 (a : ℤ)) 27 ((p + 1 : ℕ) : ℤ)) 34
      (b : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 80 ((H0 + a : ℕ) : ℤ)) 34) = τ := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  rw [eτ]
  have k1 : ∀ x, x ≠ 27 → x ≠ 33 → x ≠ 34 → x ≠ 80 → x ≠ 81 → τ x = σ x := by
    intro x x1 x2 x3 x4 x5
    rw [hτ]
    simp only [update_of_ne x1, update_of_ne x2, update_of_ne x3, update_of_ne x4,
      update_of_ne x5]
  have t33 : τ 33 = (a : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t34 : τ 34 = (b : ℤ) := by
    rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]
  have t28 : τ 28 = (i0 : ℤ) := by
    rw [k1 28 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h28
  have t3 : τ 3 = ((1 : ℕ) : ℤ) := by
    rw [k1 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h3
  have e3 : ∀ x, x ≠ 27 → x ≠ 33 → x ≠ 34 → x ≠ 80 → x ≠ 81 → τ x = σ x := k1
  refine r_seq (r_mono (push_raw (free := free) (h := H0 + a) (w := b)
    (by rw [hτ]; simp (disch := omega) only [update_of_ne, update_self]) (by rw [hτ, update_self])
    (by rw [k1 21 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h21) t3
    (by omega) (by omega) (by omega)) ?_)
  rintro t1 σ1 ⟨_, _, _, _, e21, e⟩
  have r5 : σ1 5 = (H0 : ℤ) := by
    rw [e 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k1 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5
  have r34 : σ1 34 = (b : ℤ) := by
    rw [e 34 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t34
  have r33 : σ1 33 = (a : ℤ) := by
    rw [e 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t33
  have r3' : σ1 3 = ((1 : ℕ) : ℤ) := by
    rw [e 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t3
  have r28 : σ1 28 = (i0 : ℤ) := by
    rw [e 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t28
  refine r_seq (r_addN H0 b r5 r34 (by omega) ?_)
  refine r_seq (r_copy ?_)
  have e33 : (update σ1 80 ((H0 + b : ℕ) : ℤ)) 33 = (a : ℤ) := by
    rw [update_of_ne (by omega)]; exact r33
  rw [e33]
  obtain ⟨τ3, hτ3⟩ : ∃ τ3, τ3 = update (update σ1 80 ((H0 + b : ℕ) : ℤ)) 81 (a : ℤ) := ⟨_, rfl⟩
  rw [← hτ3]
  have k3 : ∀ x, x ≠ 80 → x ≠ 81 → τ3 x = σ1 x := by
    intro x x1 x2
    rw [hτ3, update_of_ne x2, update_of_ne x1]
  refine r_seq (r_mono (push_raw (free := free + 2) (h := H0 + b) (w := a)
    (by rw [hτ3]; simp (disch := omega) only [update_of_ne, update_self]) (by rw [hτ3, update_self])
    (by rw [k3 21 (by omega) (by omega)]; exact e21)
    (by rw [k3 3 (by omega) (by omega)]; exact r3')
    (by omega) (by omega) (by omega)) ?_)
  rintro t2 σ2 ⟨_, _, _, _, _, e'⟩
  refine r_addN i0 1
    (by rw [e' 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k3 28 (by omega) (by omega)]; exact r28)
    (by rw [e' 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      k3 3 (by omega) (by omega)]; exact r3') hi0 ?_
  intro c hc
  rw [update_of_ne (by omega),
    e' c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    k3 c (by omega) (by omega),
    e c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact k1 c (by omega) (by omega) (by omega) (by omega) (by omega)

theorem gedges_hi {M : ℕ} {I pre post : List ℕ} {es : List (ℕ × ℕ)} {σ : Regs}
    (lay : Lay V n H0 B Len I σ) (hI : I = pre ++ pairs es ++ post)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (heap : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ)
    (h27 : σ 27 = ((B + 1 + pre.length : ℕ) : ℤ)) (h28 : σ 28 = 0)
    (h26 : σ 26 = (es.length : ℤ)) (hM : H0 + 15 * n + 8 + 4 * es.length ≤ M) :
    Runs V (.whilelt 28 26 gedgeBody) σ (fun t σ' => t ≤ es.length * 24 + 1 ∧ PKeep n H0 σ σ' ∧
      (∀ a, H0 + 2 * n ≤ a → a < H0 + 3 * n → σ' a = σ a) ∧
      Heap n H0 (H0 + 15 * n + 8 + 4 * es.length) (eadj es) (fun _ => []) σ' ∧
      σ' 27 = ((B + 1 + pre.length + 2 * es.length : ℕ) : ℤ) ∧
      ∀ a, M ≤ a → σ' a = σ a) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have hIlen : pre.length + 2 * es.length ≤ Len := by
    rw [← hlen, hI]
    simp only [List.length_append, pairs_length]
    omega
  refine r_count (c := 22) (N := es.length) (fun i τ => i ≤ es.length ∧ PKeep n H0 σ τ ∧
    (∀ a, H0 + 2 * n ≤ a → a < H0 + 3 * n → τ a = σ a) ∧
    Heap n H0 (H0 + 15 * n + 8 + 4 * i) (eadj (es.take i)) (fun _ => []) τ ∧
    τ 27 = ((B + 1 + pre.length + 2 * i : ℕ) : ℤ) ∧ ∀ a, M ≤ a → τ a = σ a) ?_ h28 h26 ?_ ?_
  · refine ⟨by omega, PKeep.refl _ _ _, fun _ _ _ => rfl, ?_, by simpa using h27, fun _ _ => rfl⟩
    simpa [eadj] using heap
  · rintro i hi τ ⟨_, kτ, kd, hτ, t27, khi⟩ t28 t26
    have layτ := lay.keep kτ
    obtain ⟨e, he⟩ : ∃ e, e = es[i]'hi := ⟨_, rfl⟩
    have hemem : e ∈ es := he ▸ List.getElem_mem hi
    obtain ⟨he1, he2⟩ := hes e hemem
    have hsplit : es = es.take i ++ e :: es.drop (i + 1) := by
      rw [he, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hI' : I = (pre ++ pairs (es.take i)) ++ e.1 :: e.2 :: (pairs (es.drop (i + 1)) ++ post) := by
      rw [hI]
      conv_lhs => rw [hsplit]
      simp [pairs]
    have hplen : (pre ++ pairs (es.take i)).length = pre.length + 2 * i := by
      rw [List.length_append, pairs_length, List.length_take, Nat.min_eq_left hi.le]
    obtain ⟨p, hp⟩ : ∃ p, p = B + 1 + pre.length + 2 * i := ⟨_, rfl⟩
    rw [← hp] at t27
    have e1 : τ p = (e.1 : ℤ) :=
      layτ.seg.get (pre := pre ++ pairs (es.take i))
        (post := e.2 :: (pairs (es.drop (i + 1)) ++ post)) hI' (by rw [hplen]; omega)
    have e2 : τ (p + 1) = (e.2 : ℤ) :=
      layτ.seg.get (pre := pre ++ pairs (es.take i) ++ [e.1])
        (post := pairs (es.drop (i + 1)) ++ post) (by rw [hI']; simp)
        (by rw [List.length_append, List.length_singleton, hplen]; omega)
    have hlo := hτ.lo
    refine r_mono (r_and (gedge_spec layτ hτ he1 he2 t27 e1 e2 (by omega) (by omega) t28 (by omega)
      (by omega)) (gedge_hi layτ hτ he1 he2 t27 e1 e2 (by omega) (by omega) t28 (by omega)
      (by omega))) ?_
    rintro t τ1 ⟨⟨ht, h1, h27', h28', k⟩, khi1⟩
    refine ⟨ht, ⟨by omega, ?_, ?_, ?_, ?_, fun a ha => by
      rw [khi1 a (by omega)]; exact khi a ha⟩, h28', ?_⟩
    · intro a x1 x2 x3 x4 x5
      rw [k a x1 (by omega) (by omega) (by omega) (by omega) x3 (by omega) (by omega)]
      exact kτ a x1 x2 x3 x4 x5
    · intro a x1 x2
      rw [k a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact kd a x1 x2
    · have : eadj (es.take (i + 1)) = addEdge (eadj (es.take i)) (e.1, e.2) := by
        rw [List.take_succ_eq_append_getElem hi, ← he, eadj_snoc]
      rw [this, show H0 + 15 * n + 8 + 4 * (i + 1) = H0 + 15 * n + 8 + 4 * i + 4 by omega]
      exact h1
    · rw [h27', hp]
      congr 1
    · rw [k 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact t26
  · rintro t τ ht ⟨_, kτ, kd, hτ, t27, khi⟩ _ _
    rw [List.take_length] at hτ
    exact ⟨by omega, kτ, kd, hτ, t27, khi⟩

theorem fedges_hi {M : ℕ} {I pre post : List ℕ} {es : List (ℕ × ℕ)} {free : ℕ} {g : ℕ → List ℕ}
    {σ : Regs} (lay : Lay V n H0 B Len I σ) (hI : I = pre ++ pairs es ++ post)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (heap : Heap n H0 free g (fun _ => []) σ)
    (hfree : free + 4 * es.length ≤ H0 + 15 * n + 8 + 2 * Len)
    (h27 : σ 27 = ((B + 1 + pre.length : ℕ) : ℤ)) (h28 : σ 28 = 0)
    (h26 : σ 26 = (es.length : ℤ)) (hM : free + 4 * es.length ≤ M) :
    Runs V (.whilelt 28 26 fedgeBody) σ (fun t σ' => t ≤ es.length * 24 + 1 ∧ PKeep n H0 σ σ' ∧
      (∀ a, H0 + 2 * n ≤ a → a < H0 + 3 * n → σ' a = σ a) ∧
      Heap n H0 (free + 4 * es.length) g (eadj es) σ' ∧
      σ' 27 = ((B + 1 + pre.length + 2 * es.length : ℕ) : ℤ) ∧ σ' 24 = σ 24 ∧ σ' 25 = σ 25 ∧
      ∀ a, M ≤ a → σ' a = σ a) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have hIlen : pre.length + 2 * es.length ≤ Len := by
    rw [← hlen, hI]
    simp only [List.length_append, pairs_length]
    omega
  refine r_count (c := 22) (N := es.length) (fun i τ => i ≤ es.length ∧ PKeep n H0 σ τ ∧
    (∀ a, H0 + 2 * n ≤ a → a < H0 + 3 * n → τ a = σ a) ∧
    Heap n H0 (free + 4 * i) g (eadj (es.take i)) τ ∧
    τ 27 = ((B + 1 + pre.length + 2 * i : ℕ) : ℤ) ∧ τ 24 = σ 24 ∧ τ 25 = σ 25 ∧
      ∀ a, M ≤ a → τ a = σ a) ?_
    h28 h26 ?_ ?_
  · refine ⟨by omega, PKeep.refl _ _ _, fun _ _ _ => rfl, ?_, by simpa using h27, rfl, rfl,
      fun _ _ => rfl⟩
    simpa [eadj] using heap
  · rintro i hi τ ⟨_, kτ, kd, hτ, t27, t24, t25, khi⟩ t28 t26
    have layτ := lay.keep kτ
    obtain ⟨e, he⟩ : ∃ e, e = es[i]'hi := ⟨_, rfl⟩
    have hemem : e ∈ es := he ▸ List.getElem_mem hi
    obtain ⟨he1, he2⟩ := hes e hemem
    have hsplit : es = es.take i ++ e :: es.drop (i + 1) := by
      rw [he, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hI' : I = (pre ++ pairs (es.take i)) ++ e.1 :: e.2 :: (pairs (es.drop (i + 1)) ++ post) := by
      rw [hI]
      conv_lhs => rw [hsplit]
      simp [pairs]
    have hplen : (pre ++ pairs (es.take i)).length = pre.length + 2 * i := by
      rw [List.length_append, pairs_length, List.length_take, Nat.min_eq_left hi.le]
    obtain ⟨p, hp⟩ : ∃ p, p = B + 1 + pre.length + 2 * i := ⟨_, rfl⟩
    rw [← hp] at t27
    have e1 : τ p = (e.1 : ℤ) :=
      layτ.seg.get (pre := pre ++ pairs (es.take i))
        (post := e.2 :: (pairs (es.drop (i + 1)) ++ post)) hI' (by rw [hplen]; omega)
    have e2 : τ (p + 1) = (e.2 : ℤ) :=
      layτ.seg.get (pre := pre ++ pairs (es.take i) ++ [e.1])
        (post := pairs (es.drop (i + 1)) ++ post) (by rw [hI']; simp)
        (by rw [List.length_append, List.length_singleton, hplen]; omega)
    unfold fedgeBody
    have hlo := hτ.lo
    refine r_seq (r_mono (r_and (fedge_spec hτ he1 he2 t27 e1 e2 (by omega) (by omega) layτ.r3 layτ.r6
      (by omega) (by omega)) (fedge_hi hτ he1 he2 t27 e1 e2 (by omega) (by omega) layτ.r3 layτ.r6
      (by omega) (by omega))) ?_)
    rintro t τ1 ⟨⟨ht, h1, h27', h33, h34, k⟩, khi1⟩
    have t28' : τ1 28 = (i : ℤ) := by
      rw [k 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t28
    have t3' : τ1 3 = ((1 : ℕ) : ℤ) := by
      rw [k 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact layτ.r3
    refine r_addN i 1 t28' t3' (by omega) ?_
    obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update τ1 28 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ2]
    have e' : ∀ a, a ≠ 28 → τ2 a = τ1 a := fun a h => by rw [hτ2, update_of_ne h]
    refine ⟨by omega, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => by
      rw [e' a (by omega), khi1 a (by omega)]; exact khi a ha⟩, by rw [hτ2, update_self], ?_⟩
    · intro a x1 x2 x3 x4 x5
      rw [e' a (by omega),
        k a x1 (by omega) (by omega) (by omega) x3 (by omega) (by omega)]
      exact kτ a x1 x2 x3 x4 x5
    · intro a x1 x2
      rw [e' a (by omega), k a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact kd a x1 x2
    · have : eadj (es.take (i + 1)) = addEdge (eadj (es.take i)) (e.1, e.2) := by
        rw [List.take_succ_eq_append_getElem hi, ← he, eadj_snoc]
      rw [this, show free + 4 * (i + 1) = free + 4 * i + 4 by omega]
      exact h1.frame (e' 21 (by omega)) (fun a ha => e' a (by omega))
    · rw [e' 27 (by omega), h27', hp]
      congr 1
    · rw [e' 24 (by omega), k 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact t24
    · rw [e' 25 (by omega), k 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact t25
    · rw [e' 26 (by omega), k 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact t26
  · rintro t τ ht ⟨_, kτ, kd, hτ, t27, t24, t25, khi⟩ _ _
    rw [List.take_length] at hτ
    exact ⟨by omega, kτ, kd, hτ, t27, t24, t25, khi⟩

end MinDegST.Red
end

section
/-! Parsing the input of Lemma 14.4. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

variable {V n H0 B Len : ℕ}

theorem vals_length (dF : ℕ → ℕ) (vs : List ℕ) :
    (vs.flatMap fun v => [v, dF v]).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons a t ih => simp [ih]; omega

theorem vloop_spec {I pre post vs : List ℕ} {dF : ℕ → ℕ} {σ : Regs}
    (lay : Lay V n H0 B Len I σ) (hI : I = pre ++ vs.flatMap (fun v => [v, dF v]) ++ post)
    (hvs : ∀ v ∈ vs, v < n)
    (h27 : σ 27 = ((B + 1 + pre.length : ℕ) : ℤ)) (h28 : σ 28 = 0)
    (h26 : σ 26 = (vs.length : ℤ)) :
    Runs V (.whilelt 28 26 vbody) σ (fun t σ' => t ≤ vs.length * 10 + 1 ∧ PKeep n H0 σ σ' ∧
      (∀ a, H0 ≤ a → a < H0 + 2 * n → σ' a = σ a) ∧
      (∀ a, H0 + 15 * n + 8 ≤ a → σ' a = σ a) ∧
      (∀ v ∈ vs, σ' (H0 + 2 * n + v) = (dF v : ℤ)) ∧
      σ' 27 = ((B + 1 + pre.length + 2 * vs.length : ℕ) : ℤ) ∧ σ' 24 = σ 24 ∧ σ' 25 = σ 25 ∧
      σ' 21 = σ 21) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have hIlen : pre.length + 2 * vs.length ≤ Len := by
    rw [← hlen, hI]
    simp only [List.length_append, vals_length]
    omega
  refine r_count (c := 8) (N := vs.length) (fun i τ => i ≤ vs.length ∧ PKeep n H0 σ τ ∧
    (∀ a, H0 ≤ a → a < H0 + 2 * n → τ a = σ a) ∧ (∀ a, H0 + 15 * n + 8 ≤ a → τ a = σ a) ∧
    (∀ v ∈ vs.take i, τ (H0 + 2 * n + v) = (dF v : ℤ)) ∧
    τ 27 = ((B + 1 + pre.length + 2 * i : ℕ) : ℤ) ∧ τ 24 = σ 24 ∧ τ 25 = σ 25 ∧ τ 21 = σ 21) ?_
    h28 h26 ?_ ?_
  · exact ⟨by omega, PKeep.refl _ _ _, fun _ _ _ => rfl, fun _ _ => rfl, by simp,
      by simpa using h27, rfl, rfl, rfl⟩
  · rintro i hi τ ⟨_, kτ, kl, kh, kd, t27, t24, t25, t21⟩ t28 t26
    have layτ := lay.keep kτ
    obtain ⟨v, hv⟩ : ∃ v, v = vs[i]'hi := ⟨_, rfl⟩
    have hvmem : v ∈ vs := hv ▸ List.getElem_mem hi
    have hvn := hvs v hvmem
    have hsplit : vs = vs.take i ++ v :: vs.drop (i + 1) := by
      rw [hv, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hI' : I = (pre ++ (vs.take i).flatMap (fun v => [v, dF v])) ++
        v :: dF v :: ((vs.drop (i + 1)).flatMap (fun v => [v, dF v]) ++ post) := by
      rw [hI]
      conv_lhs => rw [hsplit]
      simp
    have hplen : (pre ++ (vs.take i).flatMap (fun v => [v, dF v])).length = pre.length + 2 * i := by
      rw [List.length_append, vals_length, List.length_take, Nat.min_eq_left hi.le]
    obtain ⟨p, hp⟩ : ∃ p, p = B + 1 + pre.length + 2 * i := ⟨_, rfl⟩
    rw [← hp] at t27
    have e1 : τ p = (v : ℤ) :=
      layτ.seg.get (pre := pre ++ (vs.take i).flatMap (fun v => [v, dF v]))
        (post := dF v :: ((vs.drop (i + 1)).flatMap (fun v => [v, dF v]) ++ post)) hI'
        (by rw [hplen]; omega)
    have e2 : τ (p + 1) = (dF v : ℤ) :=
      layτ.seg.get (pre := pre ++ (vs.take i).flatMap (fun v => [v, dF v]) ++ [v])
        (post := (vs.drop (i + 1)).flatMap (fun v => [v, dF v]) ++ post) (by rw [hI']; simp)
        (by rw [List.length_append, List.length_singleton, hplen]; omega)
    have h3 := layτ.r3
    have h7 := layτ.r7
    unfold vbody
    refine r_seq (r_loadN p (v : ℤ) t27 e1 ?_)
    refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, t27])
      (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
    refine r_seq (r_loadN (p + 1) (dF v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, e2]) ?_)
    refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
      (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
    refine r_seq (r_addN (H0 + 2 * n) v (by simp (disch := omega) only [update_of_ne, h7])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_storeN (H0 + 2 * n + v) (dF v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, update_self]) ?_)
    refine r_addN i 1 (by simp (disch := omega) only [update_of_ne, t28])
      (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_
    obtain ⟨τ', hτ'⟩ : ∃ τ' : Regs, τ' = update (update (update (update (update (update (update τ
        33 (v : ℤ)) 27 ((p + 1 : ℕ) : ℤ)) 35 (dF v : ℤ)) 27 ((p + 1 + 1 : ℕ) : ℤ)) 36
        ((H0 + 2 * n + v : ℕ) : ℤ)) (H0 + 2 * n + v) (dF v : ℤ)) 28 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ']
    have keep : ∀ a, a ≠ 33 → a ≠ 27 → a ≠ 35 → a ≠ 36 → a ≠ H0 + 2 * n + v → a ≠ 28 →
        τ' a = τ a := by
      intro a a1 a2 a3 a4 a5 a6
      rw [hτ']
      simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4,
        update_of_ne a5, update_of_ne a6]
    have q28 : τ' 28 = ((i + 1 : ℕ) : ℤ) := by rw [hτ', update_self]
    have qd : τ' (H0 + 2 * n + v) = (dF v : ℤ) := by
      rw [hτ', update_of_ne (by omega), update_self]
    have q27 : τ' 27 = ((p + 1 + 1 : ℕ) : ℤ) := by
      rw [hτ']
      simp (disch := omega) only [update_of_ne, update_self]
    refine ⟨by omega, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, q28, ?_⟩
    · intro a x1 x2 x3 x4 x5
      rw [keep a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact kτ a x1 x2 x3 x4 x5
    · intro a x1 x2
      rw [keep a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact kl a x1 x2
    · intro a x1
      rw [keep a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact kh a x1
    · intro w hw
      rw [List.take_succ_eq_append_getElem hi, ← hv, List.mem_append, List.mem_singleton] at hw
      by_cases e : w = v
      · rw [e]; exact qd
      · have hw' := hw.resolve_right e
        have := hvs w (List.mem_of_mem_take hw')
        rw [keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact kd w hw'
    · rw [q27, hp]; congr 1
    · rw [keep 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t24
    · rw [keep 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t25
    · rw [keep 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t21
    · rw [keep 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact t26
  · rintro t τ ht ⟨_, kτ, kl, kh, kd, t27, t24, t25, t21⟩ _ _
    rw [List.take_length] at kd
    exact ⟨by omega, kτ, kl, kh, kd, t27, t24, t25, t21⟩

theorem input4_length (k u : ℕ) (vs : List ℕ) (dF : ℕ → ℕ) (gs fs : List (ℕ × ℕ)) :
    (input4 n k u vs dF gs fs).length = 6 + 2 * vs.length + 2 * gs.length + 2 * fs.length := by
  simp only [input4, List.length_append, List.length_cons, List.length_nil, vals_length,
    pairs_length]
  omega

theorem chk_parse_spec {k u r : ℕ} {tl vs : List ℕ} {dF : ℕ → ℕ} {gs fs : List (ℕ × ℕ)} {I : List ℕ}
    {σ : Regs} (lay : Lay V n H0 B Len I σ) (hI : I = input4 n k u vs dF gs fs)
    (hr : vs = r :: tl) (hvs : ∀ v ∈ vs, v < n) (hgs : ∀ e ∈ gs, e.1 < n ∧ e.2 < n)
    (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n) (h1 : σ 1 = (B : ℤ))
    (heap : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ) :
    Runs V parse σ (fun t σ' => t ≤ 10 * vs.length + 24 * gs.length + 24 * fs.length + 40 ∧
      QKeep n H0 σ σ' ∧
      Heap n H0 (H0 + 15 * n + 8 + 4 * gs.length + 4 * fs.length) (eadj gs) (eadj fs) σ' ∧
      (∀ v ∈ vs, σ' (H0 + 2 * n + v) = (dF v : ℤ)) ∧ σ' 24 = (k : ℤ) ∧ σ' 25 = (r : ℤ) ∧
      σ' 110 = (u : ℤ) ∧ σ' 112 = (fs.length : ℤ) ∧
      σ' 111 = ((B + 1 + (I.length - 2 * fs.length) : ℕ) : ℤ) ∧
      (∀ a, H0 + 15 * n + 8 + 4 * gs.length + 4 * fs.length ≤ a → σ' a = σ a)) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have hIlen : I.length = 6 + 2 * vs.length + 2 * gs.length + 2 * fs.length := by
    rw [hI, input4_length]
  have h3 := lay.r3
  have hvpos : 1 ≤ vs.length := by rw [hr]; simp
  have e1 : σ (B + 2) = (k : ℤ) :=
    lay.seg.get (pre := [n]) (post := [u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++
      [gs.length] ++ pairs gs ++ [fs.length] ++ pairs fs) (by rw [hI]; simp [input4])
      (by simp)
  have e2 : σ (B + 3) = (u : ℤ) :=
    lay.seg.get (pre := [n, k]) (post := [vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++
      [gs.length] ++ pairs gs ++ [fs.length] ++ pairs fs) (by rw [hI]; simp [input4])
      (by simp)
  have e3 : σ (B + 4) = (vs.length : ℤ) :=
    lay.seg.get (pre := [n, k, u]) (post := vs.flatMap (fun v => [v, dF v]) ++
      [gs.length] ++ pairs gs ++ [fs.length] ++ pairs fs) (by rw [hI]; simp [input4])
      (by simp)
  have e4 : σ (B + 5) = (r : ℤ) :=
    lay.seg.get (pre := [n, k, u, vs.length]) (post := dF r :: tl.flatMap (fun v => [v, dF v]) ++
      [gs.length] ++ pairs gs ++ [fs.length] ++ pairs fs)
      (by rw [hI]; simp only [input4]; rw [hr]; simp) (by simp)
  unfold parse
  refine r_seq (r_addN B 1 h1 h3 (by omega) ?_)
  refine r_seq (r_addN (B + 1) 1 (update_self ..)
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (B + 2) (k : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e1]) ?_)
  refine r_seq (r_addN (B + 2) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (B + 3) (u : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e2]) ?_)
  refine r_seq (r_addN (B + 3) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (B + 4) (vs.length : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e3]) ?_)
  refine r_seq (r_addN (B + 4) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (B + 5) (r : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e4]) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1 : Regs, σ1 = update (update (update (update (update (update (update
      (update (update (update σ 27 ((B + 1 : ℕ) : ℤ)) 27 ((B + 1 + 1 : ℕ) : ℤ)) 114 (k : ℤ)) 27
      ((B + 2 + 1 : ℕ) : ℤ)) 110 (u : ℤ)) 27 ((B + 3 + 1 : ℕ) : ℤ)) 26 (vs.length : ℤ)) 27
      ((B + 4 + 1 : ℕ) : ℤ)) 115 (r : ℤ)) 28 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 26 → a ≠ 27 → a ≠ 28 → a ≠ 110 → a ≠ 114 → a ≠ 115 → σ1 a = σ a := by
    intro a a1 a2 a3 a4 a5 a6
    rw [hσ1]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4,
      update_of_ne a5, update_of_ne a6]
  have q27 : σ1 27 = ((B + 1 + 4 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q28 : σ1 28 = 0 := by rw [hσ1, update_self]
  have q26 : σ1 26 = (vs.length : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q114 : σ1 114 = (k : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q110 : σ1 110 = (u : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q115 : σ1 115 = (r : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have P1 : PKeep n H0 σ σ1 → True := fun _ => trivial
  have lay1 : Lay V n H0 B Len I σ1 := by
    refine ⟨hB, hH0, hV, hlen, lay.seg.congr (fun b b1 b2 => k1 b (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)), ?_, ?_, ?_, ?_⟩
    · rw [k1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lay.r3
    · rw [k1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lay.r5
    · rw [k1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lay.r6
    · rw [k1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lay.r7
  have hIv : I = [n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++
      ([gs.length] ++ pairs gs ++ [fs.length] ++ pairs fs) := by
    rw [hI]; simp [input4]
  refine r_seq (r_mono (vloop_spec lay1 hIv hvs (by simpa using q27) q28 q26) ?_)
  rintro t2 σ2 ⟨ht2, k2, k2l, k2h, hd2, h272, _, _, h212⟩
  have lay2 := lay1.keep k2
  have hplen : ([n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v])).length
      = 4 + 2 * vs.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, vals_length]
  have h272' : σ2 27 = ((B + 1 + (4 + 2 * vs.length) : ℕ) : ℤ) := by
    rw [h272]; congr 1; simp; omega
  have eg : σ2 (B + 1 + (4 + 2 * vs.length)) = (gs.length : ℤ) :=
    lay2.seg.get (pre := [n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]))
      (post := pairs gs ++ [fs.length] ++ pairs fs) (by rw [hIv]; simp) (by rw [hplen])
  refine r_seq (r_loadN _ (gs.length : ℤ) h272' eg ?_)
  refine r_seq (r_addN (B + 1 + (4 + 2 * vs.length)) 1
    (by simp (disch := omega) only [update_of_ne, h272'])
    (by simp (disch := omega) only [update_of_ne]; exact lay2.r3) (by omega) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ3, hσ3⟩ : ∃ σ3 : Regs, σ3 = update (update (update σ2 26 (gs.length : ℤ)) 27
      ((B + 1 + (4 + 2 * vs.length) + 1 : ℕ) : ℤ)) 28 0 := ⟨_, rfl⟩
  rw [← hσ3]
  have k3 : ∀ a, a ≠ 26 → a ≠ 27 → a ≠ 28 → σ3 a = σ2 a := by
    intro a a1 a2 a3
    rw [hσ3]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3]
  have lay3 : Lay V n H0 B Len I σ3 := lay2.keep (fun a _ x _ _ _ =>
    k3 a (by omega) (by omega) (by omega))
  have heap3 : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ3 := by
    refine heap.frame ?_ (fun a ha => ?_)
    · rw [k3 21 (by omega) (by omega) (by omega), h212,
        k1 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    · have ha' : (H0 ≤ a ∧ a < H0 + 2 * n) := by omega
      rw [k3 a (by omega) (by omega) (by omega), k2l a ha'.1 ha'.2,
        k1 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hIg : I = ([n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++ [gs.length]) ++
      pairs gs ++ ([fs.length] ++ pairs fs) := by
    rw [hI]; simp [input4]
  have hglen : ([n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++ [gs.length]).length
      = 4 + 2 * vs.length + 1 := by
    rw [List.length_append, hplen, List.length_singleton]
  refine r_seq (r_mono (gedges_hi (M := H0 + 15 * n + 8 + 4 * gs.length + 4 * fs.length)
    lay3 hIg hgs heap3
    (by rw [hσ3, hglen]; simp (disch := omega) only [update_of_ne, update_self]; congr 1)
    (by rw [hσ3, update_self])
    (by rw [hσ3]; simp (disch := omega) only [update_of_ne, update_self]) (by omega)) ?_)
  rintro t4 σ4 ⟨ht4, k4, k4d, heap4, h274, hi4⟩
  have lay4 := lay3.keep k4
  have h274' : σ4 27 = ((B + 1 + (4 + 2 * vs.length + 1 + 2 * gs.length) : ℕ) : ℤ) := by
    rw [h274, hglen]; congr 1; omega
  have ef : σ4 (B + 1 + (4 + 2 * vs.length + 1 + 2 * gs.length)) = (fs.length : ℤ) :=
    lay4.seg.get (pre := [n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++ [gs.length] ++
        pairs gs) (post := pairs fs) (by rw [hIg]; simp)
      (by rw [List.length_append, hglen, pairs_length])
  refine r_seq (r_loadN _ (fs.length : ℤ) h274' ef ?_)
  refine r_seq (r_addN (B + 1 + (4 + 2 * vs.length + 1 + 2 * gs.length)) 1
    (by simp (disch := omega) only [update_of_ne, h274'])
    (by simp (disch := omega) only [update_of_ne]; exact lay4.r3) (by omega) ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_copy ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨P, hP⟩ : ∃ P, P = B + 1 + (4 + 2 * vs.length + 1 + 2 * gs.length) + 1 := ⟨_, rfl⟩
  rw [← hP]
  obtain ⟨σ5, hσ5⟩ : ∃ σ5 : Regs, σ5 = update (update (update (update (update σ4 26
      (fs.length : ℤ)) 27 (P : ℤ)) 112 (fs.length : ℤ)) 111 (P : ℤ)) 28 0 := ⟨_, rfl⟩
  have e5 : update (update (update (update (update σ4 26 (fs.length : ℤ)) 27 (P : ℤ)) 112
      ((update (update σ4 26 (fs.length : ℤ)) 27 (P : ℤ)) 26)) 111
      ((update (update (update σ4 26 (fs.length : ℤ)) 27 (P : ℤ)) 112
        ((update (update σ4 26 (fs.length : ℤ)) 27 (P : ℤ)) 26)) 27)) 28 0 = σ5 := by
    rw [hσ5]
    simp (disch := omega) only [update_of_ne, update_self]
  rw [e5]
  have k5 : ∀ a, a ≠ 26 → a ≠ 27 → a ≠ 28 → a ≠ 111 → a ≠ 112 → σ5 a = σ4 a := by
    intro a a1 a2 a3 a4 a5
    rw [hσ5]
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4,
      update_of_ne a5]
  have lay5 : Lay V n H0 B Len I σ5 := by
    refine ⟨hB, hH0, hV, hlen, lay4.seg.congr (fun b b1 b2 => k5 b (by omega) (by omega)
      (by omega) (by omega) (by omega)), ?_, ?_, ?_, ?_⟩
    · rw [k5 3 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lay4.r3
    · rw [k5 5 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lay4.r5
    · rw [k5 6 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lay4.r6
    · rw [k5 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact lay4.r7
  have heap5 : Heap n H0 (H0 + 15 * n + 8 + 4 * gs.length) (eadj gs) (fun _ => []) σ5 := by
    refine heap4.frame (k5 21 (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun a ha => ?_)
    exact k5 a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hIf : I = ([n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++ [gs.length] ++
      pairs gs ++ [fs.length]) ++ pairs fs ++ [] := by
    rw [hI]; simp [input4]
  have hflen : ([n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++ [gs.length] ++
      pairs gs ++ [fs.length]).length = 4 + 2 * vs.length + 1 + 2 * gs.length + 1 := by
    rw [List.length_append, List.length_append, hglen, pairs_length, List.length_singleton]
  refine r_seq (r_mono (fedges_hi (M := H0 + 15 * n + 8 + 4 * gs.length + 4 * fs.length)
    lay5 hIf hfs heap5 (by omega)
    (by rw [hflen, hσ5, hP]; simp (disch := omega) only [update_of_ne, update_self]; congr 1)
    (by rw [hσ5, update_self])
    (by rw [hσ5]; simp (disch := omega) only [update_of_ne, update_self]) (by omega)) ?_)
  rintro t6 σ6 ⟨ht6, k6, k6d, heap6, h276, _, _, hi6⟩
  have q6 : ∀ a, 84 ≤ a → a < 128 → σ6 a = σ5 a := fun a a1 a2 =>
    k6 a (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 : ∀ a, 84 ≤ a → a < 128 → a ≠ 111 → a ≠ 112 → σ6 a = σ1 a := by
    intro a a1 a2 a3 a4
    rw [q6 a a1 a2, k5 a (by omega) (by omega) (by omega) a3 a4,
      k4 a (by omega) (by omega) (by omega) (by omega) (by omega),
      k3 a (by omega) (by omega) (by omega),
      k2 a (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine r_seq (r_copy ?_)
  refine r_copy ?_
  obtain ⟨σ7, hσ7⟩ : ∃ σ7 : Regs, σ7 = update (update σ6 24 (k : ℤ)) 25 (r : ℤ) := ⟨_, rfl⟩
  have e7 : update (update σ6 24 (σ6 114)) 25 ((update σ6 24 (σ6 114)) 115) = σ7 := by
    rw [hσ7, update_of_ne (by omega : (115 : ℕ) ≠ 24), s4 114 (by omega) (by omega) (by omega)
      (by omega), s4 115 (by omega) (by omega) (by omega) (by omega), q114, q115]
  rw [e7]
  have k7 : ∀ a, a ≠ 24 → a ≠ 25 → σ7 a = σ6 a := by
    intro a a1 a2
    rw [hσ7, update_of_ne a2, update_of_ne a1]
  have hq : QKeep n H0 σ σ7 := by
    intro a a1 a2 a3 a4 a5 a6
    have b : a ≠ 24 ∧ a ≠ 25 ∧ a ≠ 26 ∧ a ≠ 27 ∧ a ≠ 28 ∧ a ≠ 110 ∧ a ≠ 111 ∧ a ≠ 112 ∧
        a ≠ 114 ∧ a ≠ 115 := by
      clear * - a2 a4
      omega
    obtain ⟨b24, b25, b26, b27, b28, b110, b111, b112, b114, b115⟩ := b
    rw [k7 a b24 b25, k6 a a1 a2 a3 a5 a6, k5 a b26 b27 b28 b111 b112, k4 a a1 a2 a3 a5 a6,
      k3 a b26 b27 b28, k2 a a1 a2 a3 a5 a6, k1 a b26 b27 b28 b110 b114 b115]
  have hhi : ∀ a, H0 + 15 * n + 8 + 4 * gs.length + 4 * fs.length ≤ a → σ7 a = σ a := by
    intro a ha
    have b : a ≠ 24 ∧ a ≠ 25 ∧ a ≠ 26 ∧ a ≠ 27 ∧ a ≠ 28 ∧ a ≠ 110 ∧ a ≠ 111 ∧ a ≠ 112 ∧
        a ≠ 114 ∧ a ≠ 115 := by
      clear * - ha hH0 hB
      omega
    obtain ⟨b24, b25, b26, b27, b28, b110, b111, b112, b114, b115⟩ := b
    have ha' : H0 + 15 * n + 8 ≤ a := by clear * - ha; omega
    rw [k7 a b24 b25, hi6 a ha, k5 a b26 b27 b28 b111 b112, hi4 a ha, k3 a b26 b27 b28,
      k2h a ha', k1 a b26 b27 b28 b110 b114 b115]
  refine ⟨by clear * - ht2 ht4 ht6; linarith, hq, ?_, fun v hv => ?_, ?_, ?_, ?_, ?_, ?_, hhi⟩
  · refine heap6.frame (k7 21 (by omega) (by omega)) (fun a ha => ?_)
    exact k7 a (by omega) (by omega)
  · have := hvs v hv
    rw [k7 _ (by omega) (by omega), k6d _ (by omega) (by omega),
      k5 _ (by omega) (by omega) (by omega) (by omega) (by omega), k4d _ (by omega) (by omega),
      k3 _ (by omega) (by omega) (by omega)]
    exact hd2 v hv
  · rw [hσ7, update_of_ne (by omega), update_self]
  · rw [hσ7, update_self]
  · rw [k7 110 (by omega) (by omega), s4 110 (by omega) (by omega) (by omega) (by omega)]
    exact q110
  · rw [k7 112 (by omega) (by omega), q6 112 (by omega) (by omega), hσ5]
    simp (disch := omega) only [update_of_ne, update_self]
  · rw [k7 111 (by omega) (by omega), q6 111 (by omega) (by omega), hσ5]
    simp (disch := omega) only [update_of_ne, update_self]
    rw [hP, hIlen]
    congr 1
    omega

end MinDegST.Red
end

theorem solution : type_of% @MinDegST.Red.chk_parse_spec := @MinDegST.Red.chk_parse_spec

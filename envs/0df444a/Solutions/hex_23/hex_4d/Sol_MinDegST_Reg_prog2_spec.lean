-- Prove2me | solution 1 for MinDegST.Reg.prog2_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:34:20.565722+00:00
-- url     : https://prove2.me/submissions/05901f7f-efd0-4441-a8d5-df2cb2cb2a90

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Theorems.hex_39.hex_87.Thm_MinDegST_Reg_core_spec
import Theorems.hex_b9.hex_ef.Thm_MinDegST_RAM_relocate_spec
import Theorems.hex_fe.hex_fd.Thm_MinDegST_RAM_writeOut_spec

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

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

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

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

/-- **While rule with an indexed invariant**: `I p σ` says that the invariant holds with
remaining potential `p` (for potentials that are not a function of the registers). -/
theorem r_whileP {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (p0 : ℕ) (h0 : I p0 σ)
    (hstep : ∀ p σ, I p σ → σ x < σ y →
      Runs V body σ (fun k σ' => ∃ p', I p' σ' ∧ k + 2 + p' ≤ p))
    (hQ : ∀ k p σ', I p σ' → ¬ σ' x < σ' y → k + p ≤ p0 + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ p σ, I p σ → ∃ k σ' p', Exec V (.whilelt x y body) σ k σ' ∧
      I p' σ' ∧ ¬ σ' x < σ' y ∧ k + p' ≤ p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro σ hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, p1, hI1, hk1⟩ := hstep p σ hI hc
        obtain ⟨k2, σ2, p2, h2, hI2, hc2, hk2⟩ := ih p1 (by omega) σ1 hI1
        exact ⟨k1 + k2 + 2, σ2, p2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, p, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', p', h1, h2, h3, h4⟩ := key p0 σ h0
  exact ⟨k, σ', h1, hQ k p' σ' h2 h3 h4⟩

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

theorem exec_bounded {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    Bounded V σ → Bounded V σ' := by
  induction h with
  | skip σ => exact id
  | const d c σ hv => exact fun hb => bounded_update hb d hv
  | copy d s σ => exact fun hb => bounded_update hb d (hb s)
  | add d a b σ hv => exact fun hb => bounded_update hb d hv
  | sub d a b σ hv => exact fun hb => bounded_update hb d hv
  | mul d a b σ hv => exact fun hb => bounded_update hb d hv
  | div d a b σ hv => exact fun hb => bounded_update hb d hv
  | mod d a b σ hv => exact fun hb => bounded_update hb d hv
  | load d a σ => exact fun hb => bounded_update hb d (hb _)
  | store a s σ => exact fun hb => bounded_update hb _ (hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)
  | ifle_t x y s t σ σ' k _ _ ih => exact ih
  | ifle_f x y s t σ σ' k _ _ ih => exact ih
  | while_done x y body σ _ => exact id
  | while_step x y body σ σ₁ σ₂ k₁ k₂ _ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)

/-- Boundedness of the registers is preserved and may be added to any postcondition. -/
theorem r_bounded {s : Stmt} (hb : Bounded V σ) (h : Runs V s σ Q) :
    Runs V s σ (fun k σ' => Q k σ' ∧ Bounded V σ') := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, h2, exec_bounded h1 hb⟩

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

theorem Const.frame {n H0 k : ℕ} {σ σ' : Regs} (h : Const n H0 k σ)
    (e : ∀ a, a < 20 ∨ a = 24 → σ' a = σ a) : Const n H0 k σ' where
  r2 := by rw [e 2 (by omega)]; exact h.r2
  r3 := by rw [e 3 (by omega)]; exact h.r3
  r4 := by rw [e 4 (by omega)]; exact h.r4
  r5 := by rw [e 5 (by omega)]; exact h.r5
  r6 := by rw [e 6 (by omega)]; exact h.r6
  r7 := by rw [e 7 (by omega)]; exact h.r7
  r8 := by rw [e 8 (by omega)]; exact h.r8
  r9 := by rw [e 9 (by omega)]; exact h.r9
  r10 := by rw [e 10 (by omega)]; exact h.r10
  r11 := by rw [e 11 (by omega)]; exact h.r11
  r12 := by rw [e 12 (by omega)]; exact h.r12
  r13 := by rw [e 13 (by omega)]; exact h.r13
  r14 := by rw [e 14 (by omega)]; exact h.r14
  r15 := by rw [e 15 (by omega)]; exact h.r15
  r16 := by rw [e 16 (by omega)]; exact h.r16
  r17 := by rw [e 17 (by omega)]; exact h.r17
  r18 := by rw [e 18 (by omega)]; exact h.r18
  r19 := by rw [e 19 (by omega)]; exact h.r19
  r24 := by rw [e 24 (by omega)]; exact h.r24

theorem Inst.card_le {n H0 V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    (g : Inst n H0 V T r pr dep) : T.card ≤ n := by
  have : T ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (g.sub v hv)
  simpa using Finset.card_le_card this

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

theorem CFrame.reg {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ' : Regs}
    (h : CFrame n H0 T wp σ σ') (hH : 128 ≤ H0) (hwp : 128 ≤ wp) {a : ℕ}
    (ha : a < 22 ∨ (24 ≤ a ∧ a < 27) ∨ (90 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega) (by omega)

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

theorem Seg.append {σ : Regs} {a : ℕ} {l m : List ℕ} (h : Seg σ a l) (h' : Seg σ (a + l.length) m) :
    Seg σ a (l ++ m) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hil : i < l.length
  · rw [List.getElem_append_left hil]; exact h i hil
  · rw [List.getElem_append_right (by omega), ← h' (i - l.length) (by omega)]
    congr 1; omega

theorem enc_append (L M : List (List ℕ)) : enc (L ++ M) = enc L ++ enc M := by
  simp [enc]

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

/-- The two families of lists in memory: `g` (graph) with heads at `H0`, `f` (forest) with heads
at `H0 + n`, in the heap `[H0 + 15n + 8, free)`. -/
structure Heap (n H0 free : ℕ) (g f : ℕ → List ℕ) (σ : Regs) : Prop where
  r21 : σ 21 = (free : ℤ)
  lo : H0 + 15 * n + 8 ≤ free
  g : ∀ v < n, LList σ (H0 + 15 * n + 8) free (σ (H0 + v)) (g v)
  f : ∀ v < n, LList σ (H0 + 15 * n + 8) free (σ (H0 + n + v)) (f v)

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

theorem setup_spec {V n B L : ℕ} {σ : Regs} (h0 : σ 0 = (L : ℤ)) (h1 : σ 1 = (B : ℤ))
    (hn : σ (B + 1) = (n : ℤ)) (hB : 128 ≤ B) (hV : B + L + 32 + 16 * n + 100 ≤ V)
    {H0 : ℕ} (hH0 : H0 = B + L + 32) :
    Runs V setup σ (fun t σ' => t ≤ 40 ∧ (∀ k : ℕ, ∀ τ : Regs, τ 24 = (k : ℤ) → (∀ a, a < 20 → τ a = σ' a) → Const n H0 k τ) ∧
      σ' 21 = ((H0 + 15 * n + 8 : ℕ) : ℤ) ∧ σ' 22 = ((H0 + 13 * n + 2 : ℕ) : ℤ) ∧
      σ' 23 = ((0 : ℕ) : ℤ) ∧ σ' 1 = (B : ℤ) ∧ (∀ a, 26 ≤ a → σ' a = σ a)) := by
  unfold setup
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne, h1])
    (by simp (disch := omega) only [update_of_ne, update_self]; simp) (by omega) ?_)
  refine r_seq (r_loadN (B + 1) (n : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, hn]) ?_)
  refine r_seq (r_addN B L (by simp (disch := omega) only [update_of_ne, h1])
    (by simp (disch := omega) only [update_of_ne, h0]) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (B + L) 32 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]; simp) (by omega) ?_)
  rw [← hH0]
  refine r_seq (r_copy ?_)
  simp only [update_self]
  refine r_seq (r_addN H0 n (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n + n + n) 8
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]; simp) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n) 2
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]; simp) (by omega) ?_)
  refine r_const (by simp) ?_
  refine ⟨by omega, fun k τ hk e => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals first
      | exact hk
      | (rw [e _ (by omega)]
         simp (disch := omega) only [update_of_ne, update_self]
         try first
          | rfl
          | (congr 1 <;> omega)
          | simp)
  · simp (disch := omega) only [update_of_ne, update_self]
    congr 1; omega
  · simp (disch := omega) only [update_of_ne, update_self]
    congr 1; omega
  · simp (disch := omega) only [update_self]; simp
  · simp (disch := omega) only [update_of_ne, h1]
  · intro a ha
    simp (disch := omega) only [update_of_ne]

theorem finish_spec {V n H0 wp c : ℕ} {σ : Regs} (h18 : σ 18 = ((H0 + 13 * n : ℕ) : ℤ))
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h22 : σ 22 = (wp : ℤ)) (h23 : σ 23 = (c : ℤ))
    (hwp : H0 + 13 * n + 2 ≤ wp) (hH : 128 ≤ H0) (hV : wp ≤ V) :
    Runs V finish σ (fun t σ' => t = 6 ∧ σ' 1 = ((H0 + 13 * n : ℕ) : ℤ) ∧
      σ' (H0 + 13 * n) = ((wp - (H0 + 13 * n) - 1 : ℕ) : ℤ) ∧
      σ' (H0 + 13 * n + 1) = (c : ℤ) ∧
      (∀ a, a ≠ 1 → a ≠ 30 → a ≠ 31 → a ≠ H0 + 13 * n → a ≠ H0 + 13 * n + 1 → σ' a = σ a)) := by
  obtain ⟨O, hO⟩ : ∃ O, O = H0 + 13 * n := ⟨_, rfl⟩
  rw [← hO] at h18 hwp ⊢
  unfold finish
  refine r_seq (r_addN O 1 h18 h3 (by omega) ?_)
  refine r_seq (r_storeN (O + 1) (c : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, h23]) ?_)
  refine r_seq (r_subN wp O (by simp (disch := omega) only [update_of_ne, h22])
    (by simp (disch := omega) only [update_of_ne, h18]) (by omega) hV ?_)
  refine r_seq (r_subN (wp - O) 1 (update_self ..)
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) (by omega) ?_)
  refine r_seq (r_storeN O ((wp - O - 1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, h18]) (update_self ..) ?_)
  refine r_copy ?_
  have e18 : (update (update (update (update (update σ 30 ((O + 1 : ℕ) : ℤ)) (O + 1) (c : ℤ)) 31
      ((wp - O : ℕ) : ℤ)) 31 ((wp - O - 1 : ℕ) : ℤ)) O ((wp - O - 1 : ℕ) : ℤ)) 18 = (O : ℤ) := by
    simp (disch := omega) only [update_of_ne, h18]
  rw [e18]
  refine ⟨rfl, update_self .., ?_, ?_, ?_⟩
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp (disch := omega) only [update_of_ne, update_self]
  · intro a a1 a2 a3 a4 a5
    simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3, update_of_ne a4,
      update_of_ne a5]

end MinDegST.Reg
end

section
/-! Specification of the program for one molecule given by its local data. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem sum_eadj_le (es : List (ℕ × ℕ)) (T : Finset ℕ) :
    ∑ v ∈ T, (eadj es v).length ≤ 2 * es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    have step : ∀ (g : ℕ → List ℕ) (x w : ℕ),
        ∑ v ∈ T, (add1 g x w v).length ≤ (∑ v ∈ T, (g v).length) + 1 := by
      intro g x w
      have : ∀ v ∈ T, (add1 g x w v).length = (g v).length + (if v = x then 1 else 0) := by
        intro v _
        by_cases h : v = x
        · subst h; simp [add1]
        · simp [add1, h]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
      split_ifs <;> omega
    rw [eadj_snoc, List.length_append, List.length_singleton]
    unfold addEdge
    have h1 := step (add1 (eadj es) e.1 e.2) e.2 e.1
    have h2 := step (eadj es) e.1 e.2
    omega

/-! ## The input -/

/-- Registers outside the parsing temporaries, the list heads, the degree array and the heap are
unchanged. -/
def PKeep (n H0 : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 21 → (a < 24 ∨ 40 ≤ a) → (a < 80 ∨ 84 ≤ a) → (a < H0 ∨ H0 + 3 * n ≤ a) →
    a < H0 + 15 * n + 8 → σ' a = σ a

theorem PKeep.refl (n H0 : ℕ) (σ : Regs) : PKeep n H0 σ σ := fun _ _ _ _ _ _ => rfl

section
variable {V n H0 B Len : ℕ}

/-- Facts about the layout during parsing. -/
structure Lay (V n H0 B Len : ℕ) (I : List ℕ) (σ : Regs) : Prop where
  base : 128 ≤ B
  h0 : H0 = B + Len + 32
  bound : H0 + 16 * n + 2 * Len + 100 ≤ V
  len : I.length = Len
  seg : Seg σ (B + 1) I
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r5 : σ 5 = (H0 : ℤ)
  r6 : σ 6 = ((H0 + n : ℕ) : ℤ)
  r7 : σ 7 = ((H0 + 2 * n : ℕ) : ℤ)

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

theorem mem_eadj (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ eadj es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  induction es using List.reverseRecOn with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    have step : ∀ (g : ℕ → List ℕ) (x y v w : ℕ), w ∈ add1 g x y v ↔ (v = x ∧ w = y) ∨ w ∈ g v := by
      intro g x y v w
      unfold add1
      by_cases h : v = x
      · subst h; simp
      · simp [h]
    obtain ⟨a, b⟩ := e
    rw [eadj_snoc]
    unfold addEdge
    rw [step, step, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

/-! ## The input -/

theorem triples_length (ms : List (ℕ × ℕ × ℕ)) : (triples ms).length = 3 * ms.length := by
  induction ms with
  | nil => rfl
  | cons e t ih =>
    simp only [triples, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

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

theorem gedges_spec {I pre post : List ℕ} {es : List (ℕ × ℕ)} {σ : Regs}
    (lay : Lay V n H0 B Len I σ) (hI : I = pre ++ pairs es ++ post)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (heap : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ)
    (h27 : σ 27 = ((B + 1 + pre.length : ℕ) : ℤ)) (h28 : σ 28 = 0)
    (h26 : σ 26 = (es.length : ℤ)) :
    Runs V (.whilelt 28 26 gedgeBody) σ (fun t σ' => t ≤ es.length * 24 + 1 ∧ PKeep n H0 σ σ' ∧
      (∀ a, H0 + 2 * n ≤ a → a < H0 + 3 * n → σ' a = σ a) ∧
      Heap n H0 (H0 + 15 * n + 8 + 4 * es.length) (eadj es) (fun _ => []) σ' ∧
      σ' 27 = ((B + 1 + pre.length + 2 * es.length : ℕ) : ℤ)) := by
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
    τ 27 = ((B + 1 + pre.length + 2 * i : ℕ) : ℤ)) ?_ h28 h26 ?_ ?_
  · refine ⟨by omega, PKeep.refl _ _ _, fun _ _ _ => rfl, ?_, by simpa using h27⟩
    simpa [eadj] using heap
  · rintro i hi τ ⟨_, kτ, kd, hτ, t27⟩ t28 t26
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
    refine r_mono (gedge_spec layτ hτ he1 he2 t27 e1 e2 (by omega) (by omega) t28 (by omega)
      (by omega)) ?_
    rintro t τ1 ⟨ht, h1, h27', h28', k⟩
    refine ⟨ht, ⟨by omega, ?_, ?_, ?_, ?_⟩, h28', ?_⟩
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
  · rintro t τ ht ⟨_, kτ, kd, hτ, t27⟩ _ _
    rw [List.take_length] at hτ
    exact ⟨by omega, kτ, kd, hτ, t27⟩

theorem eadj_length_le (es : List (ℕ × ℕ)) (v : ℕ) : (eadj es v).length ≤ 2 * es.length := by
  have := sum_eadj_le es {v}
  simpa using this

theorem add1_length (g : ℕ → List ℕ) (x w v : ℕ) :
    (add1 g x w v).length = (g v).length + (if v = x then 1 else 0) := by
  by_cases h : v = x
  · subst h; simp [add1]
  · simp [add1, h]

/-- Increase the cell whose address is in register `35`. -/
theorem incr_spec {σ : Regs} {x d : ℕ} (h35 : σ 35 = (x : ℤ)) (hd : σ x = (d : ℤ))
    (h3 : σ 3 = ((1 : ℕ) : ℤ)) (hx : 128 ≤ x) (hV : d + 1 ≤ V) :
    Runs V incr σ (fun t σ' => t = 3 ∧ σ' x = ((d + 1 : ℕ) : ℤ) ∧
      (∀ a, a ≠ x → a ≠ 36 → σ' a = σ a)) := by
  unfold incr
  refine r_seq (r_loadN x (d : ℤ) h35 hd ?_)
  refine r_seq (r_addN d 1 (update_self ..) (by simp (disch := omega) only [update_of_ne, h3])
    hV ?_)
  refine r_storeN x ((d + 1 : ℕ) : ℤ) (by simp (disch := omega) only [update_of_ne, h35])
    (update_self ..) ?_
  refine ⟨rfl, update_self .., fun a a1 a2 => ?_⟩
  simp only [update_of_ne a1, update_of_ne a2]

theorem fdegs_spec {I pre post : List ℕ} {es : List (ℕ × ℕ)} {free : ℕ} {g : ℕ → List ℕ}
    {σ : Regs} (lay : Lay V n H0 B Len I σ) (hI : I = pre ++ pairs es ++ post)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (heap : Heap n H0 free g (fun _ => []) σ)
    (hfree : free + 4 * es.length ≤ H0 + 15 * n + 8 + 2 * Len)
    (h27 : σ 27 = ((B + 1 + pre.length : ℕ) : ℤ)) (h28 : σ 28 = 0)
    (h26 : σ 26 = (es.length : ℤ)) (hd0 : ∀ v < n, σ (H0 + 2 * n + v) = 0) :
    Runs V (.whilelt 28 26 fdegBody) σ (fun t σ' => t ≤ es.length * 34 + 1 ∧ PKeep n H0 σ σ' ∧
      σ' 24 = σ 24 ∧
      (∀ v < n, σ' (H0 + 2 * n + v) = ((eadj es v).length : ℤ)) ∧
      Heap n H0 (free + 4 * es.length) g (eadj es) σ' ∧
      σ' 27 = ((B + 1 + pre.length + 2 * es.length : ℕ) : ℤ)) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have hIlen : pre.length + 2 * es.length ≤ Len := by
    rw [← hlen, hI]
    simp only [List.length_append, pairs_length]
    omega
  refine r_count (c := 32) (N := es.length) (fun i τ => i ≤ es.length ∧ PKeep n H0 σ τ ∧
    τ 24 = σ 24 ∧
    (∀ v < n, τ (H0 + 2 * n + v) = ((eadj (es.take i) v).length : ℤ)) ∧
    Heap n H0 (free + 4 * i) g (eadj (es.take i)) τ ∧
    τ 27 = ((B + 1 + pre.length + 2 * i : ℕ) : ℤ)) ?_ h28 h26 ?_ ?_
  · refine ⟨by omega, PKeep.refl _ _ _, rfl, fun v hv => by simpa [eadj] using hd0 v hv, ?_,
      by simpa using h27⟩
    simpa [eadj] using heap
  · rintro i hi τ ⟨_, kτ, k24, kd, hτ, t27⟩ t28 t26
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
    have hdeg : ∀ v, (eadj (es.take i) v).length ≤ 2 * i := fun v => by
      refine le_trans (eadj_length_le _ v) ?_
      rw [List.length_take]; omega
    unfold fdegBody
    refine r_seq (r_mono (fedge_spec hτ he1 he2 t27 e1 e2 (by omega) (by omega) layτ.r3 layτ.r6
      (by omega) (by omega)) ?_)
    rintro t τ1 ⟨ht, h1, h27', h33, h34, k⟩
    have k1 : ∀ x, x < 20 → τ1 x = τ x := fun x hx =>
      k x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have kd1 : ∀ v < n, τ1 (H0 + 2 * n + v) = ((eadj (es.take i) v).length : ℤ) := by
      intro v hv
      rw [k _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact kd v hv
    have t3 : τ1 3 = ((1 : ℕ) : ℤ) := by rw [k1 3 (by omega)]; exact layτ.r3
    have t7 : τ1 7 = ((H0 + 2 * n : ℕ) : ℤ) := by rw [k1 7 (by omega)]; exact layτ.r7
    refine r_seq (r_addN (H0 + 2 * n) e.1 t7 h33 (by omega) ?_)
    obtain ⟨τ2, hτ2⟩ : ∃ τ2, τ2 = update τ1 35 ((H0 + 2 * n + e.1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ2]
    have k2 : ∀ x, x ≠ 35 → τ2 x = τ1 x := fun x hx => by rw [hτ2, update_of_ne hx]
    refine r_seq (r_mono (incr_spec (V := V) (x := H0 + 2 * n + e.1)
      (d := (eadj (es.take i) e.1).length) (by rw [hτ2, update_self])
      (by rw [k2 _ (by omega)]; exact kd1 _ he1)
      (by rw [k2 3 (by omega)]; exact t3) (by omega)
      (by have := hdeg e.1; omega)) ?_)
    rintro t3' τ3 ⟨ht3, hx3, k3⟩
    have r7 : τ3 7 = ((H0 + 2 * n : ℕ) : ℤ) := by
      rw [k3 7 (by omega) (by omega), k2 7 (by omega)]; exact t7
    have r34 : τ3 34 = (e.2 : ℤ) := by
      rw [k3 34 (by omega) (by omega), k2 34 (by omega)]; exact h34
    have r3 : τ3 3 = ((1 : ℕ) : ℤ) := by
      rw [k3 3 (by omega) (by omega), k2 3 (by omega)]; exact t3
    refine r_seq (r_addN (H0 + 2 * n) e.2 r7 r34 (by omega) ?_)
    obtain ⟨τ4, hτ4⟩ : ∃ τ4, τ4 = update τ3 35 ((H0 + 2 * n + e.2 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ4]
    have k4 : ∀ x, x ≠ 35 → τ4 x = τ3 x := fun x hx => by rw [hτ4, update_of_ne hx]
    have mid : ∀ v < n, τ4 (H0 + 2 * n + v)
        = (((add1 (eadj (es.take i)) e.1 e.2 v).length : ℕ) : ℤ) := by
      intro v hv
      rw [add1_length, k4 _ (by omega)]
      by_cases h : v = e.1
      · rw [if_pos h, h]; exact hx3
      · rw [if_neg h, k3 _ (by omega) (by omega), k2 _ (by omega)]
        exact kd1 v hv
    have hdeg1 : (add1 (eadj (es.take i)) e.1 e.2 e.2).length ≤ 2 * i + 1 := by
      rw [add1_length]
      have := hdeg e.2
      split_ifs <;> omega
    refine r_seq (r_mono (incr_spec (V := V) (x := H0 + 2 * n + e.2)
      (d := (add1 (eadj (es.take i)) e.1 e.2 e.2).length) (by rw [hτ4, update_self])
      (mid _ he2) (by rw [k4 3 (by omega)]; exact r3) (by omega) (by omega)) ?_)
    rintro t5 τ5 ⟨ht5, hx5, k5⟩
    have r28 : τ5 28 = (i : ℤ) := by
      rw [k5 28 (by omega) (by omega), k4 28 (by omega), k3 28 (by omega) (by omega),
        k2 28 (by omega),
        k 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t28
    have r3' : τ5 3 = ((1 : ℕ) : ℤ) := by
      rw [k5 3 (by omega) (by omega), k4 3 (by omega)]; exact r3
    refine r_addN i 1 r28 r3' (by omega) ?_
    obtain ⟨τ6, hτ6⟩ : ∃ τ6, τ6 = update τ5 28 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hτ6]
    have e6 : ∀ x, x ≠ 28 → x ≠ 35 → x ≠ 36 → x ≠ H0 + 2 * n + e.1 → x ≠ H0 + 2 * n + e.2 →
        τ6 x = τ1 x := by
      intro x x1 x2 x3 x4 x5
      rw [hτ6, update_of_ne x1, k5 x x5 x3, k4 x x2, k3 x x4 x3, k2 x x2]
    have hnext : eadj (es.take (i + 1)) = addEdge (eadj (es.take i)) (e.1, e.2) := by
      rw [List.take_succ_eq_append_getElem hi, ← he, eadj_snoc]
    refine ⟨by omega, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, by rw [hτ6, update_self], ?_⟩
    · intro a x1 x2 x3 x4 x5
      rw [e6 a (by omega) (by omega) (by omega) (by omega) (by omega),
        k a x1 (by omega) (by omega) (by omega) x3 (by omega) (by omega)]
      exact kτ a x1 x2 x3 x4 x5
    · rw [e6 24 (by omega) (by omega) (by omega) (by omega) (by omega),
        k 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact k24
    · intro v hv
      rw [hnext]
      unfold addEdge
      rw [add1_length, hτ6, update_of_ne (by omega)]
      by_cases h : v = e.2
      · rw [if_pos h, h]; exact hx5
      · rw [if_neg h, k5 _ (by omega) (by omega)]
        exact mid v hv
    · rw [hnext, show free + 4 * (i + 1) = free + 4 * i + 4 by omega]
      exact h1.frame (e6 21 (by omega) (by omega) (by omega) (by omega) (by omega))
        (fun a ha => e6 a (by omega) (by omega) (by omega) (by omega) (by omega))
    · rw [e6 27 (by omega) (by omega) (by omega) (by omega) (by omega), h27', hp]
      congr 1
    · rw [e6 26 (by omega) (by omega) (by omega) (by omega) (by omega),
        k 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact t26
  · rintro t τ ht ⟨_, kτ, k24, kd, hτ, t27⟩ _ _
    rw [List.take_length] at hτ kd
    exact ⟨by omega, kτ, k24, kd, hτ, t27⟩

set_option maxHeartbeats 2000000 in
theorem parse2_spec {k : ℕ} {es fs : List (ℕ × ℕ)} {ms : List (ℕ × ℕ × ℕ)} {σ : Regs}
    (lay : Lay V n H0 B Len (input2 n es k fs ms) σ) (h1 : σ 1 = (B : ℤ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (heap : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ)
    (hd0 : ∀ v < n, σ (H0 + 2 * n + v) = 0) :
    Runs V parse2 σ (fun t σ' => t ≤ 24 * es.length + 34 * fs.length + 30 ∧
      (∀ a, a ≠ 21 → (a < 24 ∨ 40 ≤ a) → (a < 80 ∨ 84 ≤ a) → (a < 90 ∨ 93 ≤ a) →
        (a < H0 ∨ H0 + 3 * n ≤ a) → a < H0 + 15 * n + 8 → σ' a = σ a) ∧
      (∀ v < n, σ' (H0 + 2 * n + v) = ((eadj fs v).length : ℤ)) ∧
      (∃ free, Heap n H0 free (eadj es) (eadj fs) σ' ∧ free ≤ H0 + 15 * n + 8 + 2 * Len) ∧
      σ' 24 = (k : ℤ) ∧ σ' 90 = ((0 : ℕ) : ℤ) ∧ σ' 91 = (ms.length : ℤ) ∧
      σ' 92 = ((B + 1 + (4 + 2 * es.length + 2 * fs.length + 1) : ℕ) : ℤ)) := by
  have hB := lay.base
  have hH0 := lay.h0
  have hV := lay.bound
  have hlen := lay.len
  have h3 := lay.r3
  have hLen : Len = 5 + 2 * es.length + 2 * fs.length + 3 * ms.length := by
    rw [← hlen]
    simp only [input2, List.length_append, List.length_cons, List.length_nil, pairs_length,
      triples_length]
    omega
  have em : σ (B + 2) = (es.length : ℤ) :=
    lay.seg.get (pre := [n]) (x := es.length)
      (post := pairs es ++ [k, fs.length] ++ pairs fs ++ [ms.length] ++ triples ms)
      (by simp [input2]) (by simp)
  unfold parse2
  refine r_seq (r_addN B 1 h1 h3 (by omega) ?_)
  refine r_seq (r_addN (B + 1) 1 (update_self ..)
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (B + 2) (es.length : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, em]) ?_)
  refine r_seq (r_addN (B + 2) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update (update (update (update (update σ 27 ((B + 1 : ℕ) : ℤ)) 27
      ((B + 1 + 1 : ℕ) : ℤ)) 26 (es.length : ℤ)) 27 ((B + 2 + 1 : ℕ) : ℤ)) 28 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have e1 : ∀ a, a < 26 ∨ 29 ≤ a → σ1 a = σ a := by
    intro a ha
    rw [hσ1]
    simp (disch := omega) only [update_of_ne]
  have k1 : PKeep n H0 σ σ1 := fun a x1 x2 x3 x4 x5 => e1 a (by omega)
  have heap1 : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ1 :=
    heap.frame (e1 21 (by omega)) (fun a ha => e1 a (by omega))
  have q27 : σ1 27 = ((B + 1 + 2 : ℕ) : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have q28 : σ1 28 = 0 := by rw [hσ1, update_self]
  have q26 : σ1 26 = (es.length : ℤ) := by
    rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  refine r_seq (r_mono (gedges_spec (es := es) (pre := [n, es.length])
    (post := [k, fs.length] ++ pairs fs ++ [ms.length] ++ triples ms) (lay.keep k1)
    (by simp [input2]) hes heap1 q27 q28 q26) ?_)
  rintro t2 σ2 ⟨ht2, k2, kd2, h2, h227⟩
  have lay2 := (lay.keep k1).keep k2
  obtain ⟨q, hq⟩ : ∃ q, q = B + 3 + 2 * es.length := ⟨_, rfl⟩
  have h227' : σ2 27 = (q : ℤ) := by
    rw [h227, hq]; congr 1
  have hpl : ([n, es.length] ++ pairs es).length = 2 + 2 * es.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, pairs_length]
  have ek : σ2 q = (k : ℤ) :=
    lay2.seg.get (pre := [n, es.length] ++ pairs es) (x := k)
      (post := fs.length :: (pairs fs ++ [ms.length] ++ triples ms)) (by simp [input2])
      (by rw [hpl]; omega)
  have enf : σ2 (q + 1) = (fs.length : ℤ) :=
    lay2.seg.get (pre := [n, es.length] ++ pairs es ++ [k]) (x := fs.length)
      (post := pairs fs ++ [ms.length] ++ triples ms) (by simp [input2])
      (by rw [List.length_append, List.length_singleton, hpl]; omega)
  have h23 := lay2.r3
  refine r_seq (r_loadN q (k : ℤ) h227' ek ?_)
  refine r_seq (r_addN q 1 (by simp (disch := omega) only [update_of_ne, h227'])
    (by simp (disch := omega) only [update_of_ne, h23]) (by omega) ?_)
  refine r_seq (r_loadN (q + 1) (fs.length : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, enf]) ?_)
  refine r_seq (r_addN (q + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h23]) (by omega) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = update (update (update (update (update σ2 24 (k : ℤ)) 27
      ((q + 1 : ℕ) : ℤ)) 26 (fs.length : ℤ)) 27 ((q + 1 + 1 : ℕ) : ℤ)) 28 0 := ⟨_, rfl⟩
  rw [← hσ3]
  have e3 : ∀ a, a ≠ 24 → a ≠ 26 → a ≠ 27 → a ≠ 28 → σ3 a = σ2 a := by
    intro a x1 x2 x3 x4
    rw [hσ3, update_of_ne x4, update_of_ne x3, update_of_ne x2, update_of_ne x3, update_of_ne x1]
  have k3 : PKeep n H0 σ2 σ3 := fun a x1 x2 x3 x4 x5 =>
    e3 a (by omega) (by omega) (by omega) (by omega)
  have heap3 := h2.frame (σ' := σ3) (e3 21 (by omega) (by omega) (by omega) (by omega))
    (fun a ha => by
      have := h2.lo
      exact e3 a (by omega) (by omega) (by omega) (by omega))
  have q324 : σ3 24 = (k : ℤ) := by
    rw [hσ3]; simp (disch := omega) only [update_of_ne, update_self]
  have hpl3 : ([n, es.length] ++ pairs es ++ [k, fs.length]).length = 4 + 2 * es.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, pairs_length]
    omega
  refine r_seq (r_mono (fdegs_spec (es := fs) (g := eadj es)
    (pre := [n, es.length] ++ pairs es ++ [k, fs.length]) (post := [ms.length] ++ triples ms)
    (lay2.keep k3) (by simp [input2]) hfs heap3 (by omega)
    (by
      rw [hpl3, hσ3]
      simp (disch := omega) only [update_of_ne, update_self]
      congr 1; omega)
    (by rw [hσ3, update_self])
    (by rw [hσ3]; simp (disch := omega) only [update_of_ne, update_self])
    (fun v hv => by
      rw [e3 _ (by omega) (by omega) (by omega) (by omega), kd2 _ (by omega) (by omega),
        e1 _ (by omega)]
      exact hd0 v hv)) ?_)
  rintro t4 σ4 ⟨ht4, k4, k424, kd4, h4, h427⟩
  have lay4 := (lay2.keep k3).keep k4
  obtain ⟨w, hw⟩ : ∃ w, w = B + 5 + 2 * es.length + 2 * fs.length := ⟨_, rfl⟩
  have h427' : σ4 27 = (w : ℤ) := by
    rw [h427, hw, hpl3]; congr 1; omega
  have enm : σ4 w = (ms.length : ℤ) :=
    lay4.seg.get (pre := [n, es.length] ++ pairs es ++ [k, fs.length] ++ pairs fs)
      (x := ms.length) (post := triples ms) (by simp [input2])
      (by rw [List.length_append, hpl3, pairs_length]; omega)
  have h43 := lay4.r3
  refine r_seq (r_loadN w (ms.length : ℤ) h427' enm ?_)
  refine r_seq (r_addN w 1 (by simp (disch := omega) only [update_of_ne, h427'])
    (by simp (disch := omega) only [update_of_ne, h43]) (by omega) ?_)
  refine r_const (by simp) ?_
  obtain ⟨σ5, hσ5⟩ : ∃ σ5, σ5 = update (update (update σ4 91 (ms.length : ℤ)) 92
      ((w + 1 : ℕ) : ℤ)) 90 0 := ⟨_, rfl⟩
  rw [← hσ5]
  have e5 : ∀ a, a ≠ 90 → a ≠ 91 → a ≠ 92 → σ5 a = σ4 a := by
    intro a x1 x2 x3
    rw [hσ5, update_of_ne x1, update_of_ne x3, update_of_ne x2]
  have hlo := h4.lo
  refine ⟨by omega, ?_, ?_,
    ⟨H0 + 15 * n + 8 + 4 * es.length + 4 * fs.length, ?_, by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro a x1 x2 x3 x4 x5 x6
    rw [e5 a (by omega) (by omega) (by omega), k4 a x1 x2 x3 x5 x6,
      e3 a (by omega) (by omega) (by omega) (by omega), k2 a x1 x2 x3 x5 x6,
      e1 a (by omega)]
  · intro v hv
    rw [e5 _ (by omega) (by omega) (by omega)]
    exact kd4 v hv
  · exact h4.frame (e5 21 (by omega) (by omega) (by omega))
      (fun a ha => e5 a (by omega) (by omega) (by omega))
  · rw [e5 24 (by omega) (by omega) (by omega),
      k424]
    exact q324
  · rw [hσ5, update_self]; rfl
  · rw [hσ5]; simp (disch := omega) only [update_of_ne, update_self]
  · rw [hσ5]
    simp (disch := omega) only [update_of_ne, update_self]
    congr 1; omega

end

/-! ## The molecule loop -/

theorem sum_card_le {n N : ℕ} (T : ℕ → Finset ℕ) (hlt : ∀ j < N, ∀ v ∈ T j, v < n)
    (hd : ∀ i < N, ∀ j < N, i ≠ j → Disjoint (T i) (T j)) :
    ∑ j ∈ Finset.range N, (T j).card ≤ n := by
  rw [← Finset.card_biUnion (fun i hi j hj h =>
    hd i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h)]
  have : (Finset.range N).biUnion T ⊆ Finset.range n := by
    intro v hv
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hv
    exact Finset.mem_range.2 (hlt j (Finset.mem_range.1 hj) v hvj)
  simpa using Finset.card_le_card this

section
variable {V n H0 B Len k free N off : ℕ} {es fs : List (ℕ × ℕ)} {ms : List (ℕ × ℕ × ℕ)}
variable {T : ℕ → Finset ℕ} {pr dep : ℕ → ℕ → ℕ} {path : ℕ → ℕ → ℕ → Finset ℕ}

/-- The invariant of the molecule loop after `i` molecules. -/
structure MInvL (n H0 B k free off : ℕ) (es fs : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ))
    (T : ℕ → Finset ℕ) (path : ℕ → ℕ → ℕ → Finset ℕ) (i : ℕ) (f : ℕ → List (List ℕ))
    (σ : Regs) : Prop where
  le : i ≤ ms.length
  cn : Const n H0 k σ
  heap : Heap n H0 free (eadj es) (eadj fs) σ
  deg : ∀ v < n, σ (H0 + 2 * n + v) = ((eadj fs v).length : ℤ)
  r90 : σ 90 = ((i : ℕ) : ℤ)
  r91 : σ 91 = (ms.length : ℤ)
  r92 : σ 92 = ((B + 1 + (off + 3 * i) : ℕ) : ℤ)
  seg : Seg σ (B + 1 + off) (triples ms)
  stamp : ∀ v < n, ∃ s ≤ i, σ (H0 + 3 * n + v) = (s : ℤ)
  clean : ∀ j, i ≤ j → j < ms.length → ∀ v ∈ T j,
    σ (H0 + 6 * n + v) = 0 ∧ σ (H0 + 11 * n + v) = 0
  out : Seg σ (H0 + 13 * n + 2) (enc ((List.range i).flatMap f))
  r22 : σ 22 = ((H0 + 13 * n + 2 + (enc ((List.range i).flatMap f)).length : ℕ) : ℤ)
  r23 : σ 23 = ((((List.range i).flatMap f).length : ℕ) : ℤ)
  olen : (enc ((List.range i).flatMap f)).length ≤ 2 * ∑ j ∈ Finset.range i, (T j).card
  llen : ((List.range i).flatMap f).length ≤ ∑ j ∈ Finset.range i, (T j).card
  regs : ∀ j < i, Regions (eadj es) (path j) (T j) (fun v => (eadj fs v).length ≤ k) (f j)

/-- The cost bound of one iteration of the molecule loop. -/
def molCost (n : ℕ) (es fs : List (ℕ × ℕ)) (T : ℕ → Finset ℕ) (j : ℕ) : ℕ :=
  20 * mc n * wsum (T j) (eadj es) (eadj fs) + 62

theorem flatMap_range_succ (f g : ℕ → List (List ℕ)) (i : ℕ) (h : ∀ j < i, g j = f j) :
    (List.range (i + 1)).flatMap g = (List.range i).flatMap f ++ g i := by
  rw [List.range_succ, List.flatMap_append]
  have : (List.range i).flatMap g = (List.range i).flatMap f := by
    simp only [List.flatMap_def]
    rw [List.map_congr_left (fun j hj => h j (List.mem_range.1 hj))]
  rw [this]
  simp

set_option maxHeartbeats 4000000 in
theorem mol_spec {i : ℕ} {f : ℕ → List (List ℕ)} {σ : Regs}
    (hB : 128 ≤ B) (hH0 : H0 = B + Len + 32) (hbound : H0 + 16 * n + 2 * Len + 100 ≤ V)
    (hoff : off + 3 * ms.length ≤ Len) (hfree : free ≤ H0 + 15 * n + 8 + 2 * Len)
    (hkn : k ≤ n) (hN : ms.length ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (hfsLen : 2 * fs.length ≤ Len) (hfl : ∀ v < n, (eadj fs v).Nodup)
    (hok : ∀ j (h : j < ms.length), MolOK n (eadj fs) (ms[j]) (T j) (pr j) (dep j) (path j))
    (hd : ∀ i < ms.length, ∀ j < ms.length, i ≠ j → Disjoint (T i) (T j))
    (inv : MInvL n H0 B k free off es fs ms T path i f σ) (hi : i < ms.length) :
    Runs V molBody σ (fun t σ' => t + 2 ≤ molCost n es fs T i ∧
      ∃ f', MInvL n H0 B k free off es fs ms T path (i + 1) f' σ') := by
  have M0 := hok i hi
  obtain ⟨m, hm⟩ : ∃ m, m = ms[i]'hi := ⟨_, rfl⟩
  rw [← hm] at M0
  obtain ⟨t, x, y⟩ := m
  have htle : t ≤ 1 := M0.type_le
  have hx : x < n := M0.x_lt
  have hy : y < n := M0.y_lt
  have hlo := inv.heap.lo
  have h3 := inv.cn.r3
  have h19 := inv.cn.r19
  have hsplit : ms = ms.take i ++ (t, x, y) :: ms.drop (i + 1) := by
    rw [hm, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hsp : triples ms = triples (ms.take i) ++ t :: x :: y :: triples (ms.drop (i + 1)) := by
    conv_lhs => rw [hsplit]
    simp [triples]
  have hplen : (triples (ms.take i)).length = 3 * i := by
    rw [triples_length, List.length_take, Nat.min_eq_left hi.le]
  obtain ⟨p, hp⟩ : ∃ p, p = B + 1 + (off + 3 * i) := ⟨_, rfl⟩
  have e0 : σ p = (t : ℤ) :=
    inv.seg.get (pre := triples (ms.take i)) (x := t)
      (post := x :: y :: triples (ms.drop (i + 1))) hsp (by rw [hplen]; omega)
  have e1 : σ (p + 1) = (x : ℤ) :=
    inv.seg.get (pre := triples (ms.take i) ++ [t]) (x := x)
      (post := y :: triples (ms.drop (i + 1))) (by rw [hsp]; simp)
      (by rw [List.length_append, List.length_singleton, hplen]; omega)
  have e2 : σ (p + 1 + 1) = (y : ℤ) :=
    inv.seg.get (pre := triples (ms.take i) ++ [t, x]) (x := y)
      (post := triples (ms.drop (i + 1))) (by rw [hsp]; simp)
      (by simp only [List.length_append, List.length_cons, List.length_nil, hplen]; omega)
  have h92 : σ 92 = (p : ℤ) := by rw [inv.r92, hp]
  have h90 := inv.r90
  unfold molBody
  refine r_seq (r_loadN p (t : ℤ) h92 e0 ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h92])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1) (x : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e1]) ?_)
  refine r_seq (r_addN (p + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_loadN (p + 1 + 1) (y : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, e2]) ?_)
  refine r_seq (r_addN (p + 1 + 1) 1 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update (update (update (update (update (update σ 33 (t : ℤ)) 92
      ((p + 1 : ℕ) : ℤ)) 25 (x : ℤ)) 92 ((p + 1 + 1 : ℕ) : ℤ)) 34 (y : ℤ)) 92
      ((p + 1 + 1 + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 33 → a ≠ 92 → a ≠ 25 → a ≠ 34 → σ1 a = σ a := by
    intro a a1 a2 a3 a4
    rw [hσ1, update_of_ne a2, update_of_ne a4, update_of_ne a2, update_of_ne a3,
      update_of_ne a2, update_of_ne a1]
  have s33 : σ1 33 = (t : ℤ) := by rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have s25 : σ1 25 = (x : ℤ) := by rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have s34 : σ1 34 = (y : ℤ) := by rw [hσ1]; simp (disch := omega) only [update_of_ne, update_self]
  have s92 : σ1 92 = ((p + 3 : ℕ) : ℤ) := by
    rw [hσ1, update_self]
  -- the parent code of the root
  have hif : Runs V (.ifle 33 19 (.add 26 34 3) (.const 26 0)) σ1 (fun c σ2 => c ≤ 3 ∧
      σ2 = update σ1 26 ((pr i x : ℕ) : ℤ)) := by
    have hpr : pr i x = if t = 0 then y + 1 else 0 := M0.pr_root
    have s19 : σ1 19 = ((0 : ℕ) : ℤ) := by
      rw [k1 19 (by omega) (by omega) (by omega) (by omega)]; exact h19
    refine r_ifle (fun h => ?_) (fun h => ?_)
    · have ht0 : t = 0 := by rw [s33, s19] at h; omega
      refine r_addN y 1 s34 (by rw [k1 3 (by omega) (by omega) (by omega) (by omega)]; exact h3)
        (by omega) ?_
      refine ⟨by omega, ?_⟩
      rw [hpr, if_pos ht0]
    · have ht0 : t ≠ 0 := by
        intro e; apply h; rw [s33, s19, e]
      refine r_const (by simp) ?_
      refine ⟨by omega, ?_⟩
      rw [hpr, if_neg ht0]; simp
  refine r_seq (r_mono hif ?_)
  rintro c2 σ2 ⟨hc2, hσ2⟩
  have k2 : ∀ a, a ≠ 26 → σ2 a = σ1 a := fun a ha => by rw [hσ2, update_of_ne ha]
  refine r_seq (r_addN i 1
    (by rw [k2 90 (by omega), k1 90 (by omega) (by omega) (by omega) (by omega)]; exact h90)
    (by rw [k2 3 (by omega), k1 3 (by omega) (by omega) (by omega) (by omega)]; exact h3)
    (by omega) ?_)
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = update σ2 20 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hσ3]
  have k3 : ∀ a, a ≠ 20 → a ≠ 26 → a ≠ 33 → a ≠ 92 → a ≠ 25 → a ≠ 34 → σ3 a = σ a := by
    intro a a0 a1 a2 a3 a4 a5
    rw [hσ3, update_of_ne a0, k2 a a1, k1 a a2 a3 a4 a5]
  have q20 : σ3 20 = ((i + 1 : ℕ) : ℤ) := by rw [hσ3, update_self]
  have q25 : σ3 25 = (x : ℤ) := by
    rw [hσ3, update_of_ne (by omega), k2 25 (by omega)]; exact s25
  have q26 : σ3 26 = ((pr i x : ℕ) : ℤ) := by
    rw [hσ3, update_of_ne (by omega), hσ2, update_self]
  have q92 : σ3 92 = ((p + 3 : ℕ) : ℤ) := by
    rw [hσ3, update_of_ne (by omega), k2 92 (by omega)]; exact s92
  have mem3 : ∀ a, 100 ≤ a → σ3 a = σ a := fun a ha =>
    k3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the molecule
  have hmc : Inst n H0 V (T i) x (pr i) (dep i) :=
    ⟨by omega, by omega, M0.lt, M0.tree, M0.pr_le, M0.dep_le⟩
  have hdegle : ∀ v, (eadj fs v).length ≤ V := fun v => by
    have := eadj_length_le fs v
    omega
  have M : Mol n H0 V k (i + 1) (H0 + 15 * n + 8) free (T i) x (pr i) (dep i) (eadj es) (eadj fs)
      (fun v => (eadj fs v).length) (path i) := by
    refine ⟨hmc, M0.path, le_rfl, by omega, by omega, by omega, fun v _ => hdegle v,
      fun v _ w hw => ?_, fun v _ w _ ha => ?_, fun v hv => hfl v (M0.lt v hv), M0.fl_mem,
      fun v _ w hw => ?_⟩
    · rcases (mem_eadj es v w).1 hw with h | h
      · exact (hes _ h).2
      · exact (hes _ h).1
    · exact (mem_eadj es w v).2 ((mem_eadj es v w).1 ha).symm
    · rcases (mem_eadj fs v w).1 hw with h | h
      · exact (hfs _ h).2
      · exact (hfs _ h).1
  have cn3 : Const n H0 k σ3 := inv.cn.frame (fun a ha =>
    k3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have heap3 : Heap n H0 free (eadj es) (eadj fs) σ3 :=
    inv.heap.frame (k3 21 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun a ha => mem3 a (by omega))
  have S : Stat n H0 k (i + 1) (H0 + 15 * n + 8) free (T i) (eadj es) (eadj fs)
      (fun v => (eadj fs v).length) σ3 := by
    refine ⟨cn3, q20, fun v hv => heap3.g v (M0.lt v hv), fun v hv => heap3.f v (M0.lt v hv),
      fun v hv => ?_⟩
    have := M0.lt v hv
    rw [mem3 _ (by omega)]
    exact inv.deg v this
  have hsum := sum_card_le (n := n) (N := ms.length) T (fun j hj => (hok j hj).lt) hd
  have hpart : ∑ j ∈ Finset.range i, (T j).card + (T i).card ≤ n := by
    rw [← Finset.sum_range_succ (fun j => (T j).card)]
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hi)) hsum
  have holen := inv.olen
  have hllen := inv.llen
  have hTcard : (T i).card ≤ n := hmc.card_le
  obtain ⟨Lacc, hLacc⟩ : ∃ Lacc, Lacc = (List.range i).flatMap f := ⟨_, rfl⟩
  rw [← hLacc] at holen hllen
  have q22 : σ3 22 = ((H0 + 13 * n + 2 + (enc Lacc).length : ℕ) : ℤ) := by
    rw [k3 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hLacc]
    exact inv.r22
  have q23 : σ3 23 = ((Lacc.length : ℕ) : ℤ) := by
    rw [k3 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hLacc]
    exact inv.r23
  refine r_seq (r_mono (core_spec M S q25 q26
    (fun v hv _ e => by
      obtain ⟨s, hs, es'⟩ := inv.stamp v hv
      rw [mem3 _ (by omega), es'] at e
      have : s = i + 1 := by exact_mod_cast e
      omega)
    (fun v hv => by
      have := M0.lt v hv
      rw [mem3 _ (by omega)]
      exact (inv.clean i le_rfl hi v hv).1)
    (fun v hv => by
      have := M0.lt v hv
      rw [mem3 _ (by omega)]
      exact (inv.clean i le_rfl hi v hv).2)
    q22 q23 (by omega) (by omega) (by omega)) ?_)
  rintro c5 σ5 ⟨hc5, f5, hstamp, L, hLnd, hLfs, hout, hLne, henc, hLlen, hLseg, h522, h523⟩
  have reg5 : ∀ a, a < 22 ∨ (24 ≤ a ∧ a < 27) ∨ (90 ≤ a ∧ a < 128) → σ5 a = σ3 a :=
    fun a ha => f5.reg hmc.base (by omega) ha
  have r90 : σ5 90 = ((i : ℕ) : ℤ) := by
    rw [reg5 90 (by omega),
      k3 90 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h90
  have r3 : σ5 3 = ((1 : ℕ) : ℤ) := by rw [reg5 3 (by omega)]; exact cn3.r3
  refine r_addN i 1 r90 r3 (by omega) ?_
  obtain ⟨σ6, hσ6⟩ : ∃ σ6, σ6 = update σ5 90 ((i + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hσ6]
  have k6 : ∀ a, a ≠ 90 → σ6 a = σ5 a := fun a ha => by rw [hσ6, update_of_ne ha]
  obtain ⟨f', hf'⟩ : ∃ f' : ℕ → List (List ℕ), f' = update f i L := ⟨_, rfl⟩
  have hf'i : f' i = L := by rw [hf', update_self]
  have hf'j : ∀ j < i, f' j = f j := fun j hj => by rw [hf', update_of_ne (by omega)]
  have hacc : (List.range (i + 1)).flatMap f' = Lacc ++ L := by
    rw [flatMap_range_succ f f' i hf'j, hf'i, hLacc]
  refine ⟨?_, f', ⟨hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold molCost
    omega
  · refine cn3.frame (fun a ha => ?_)
    rw [k6 a (by omega), reg5 a (by omega)]
  · have h5 : Heap n H0 free (eadj es) (eadj fs) σ5 := by
      refine heap3.frame (reg5 21 (by omega)) (fun a ha => ?_)
      refine f5 a (by omega) (fun v hv => ?_) (by omega) (by omega)
      have := M0.lt v hv
      omega
    exact h5.frame (k6 21 (by omega)) (fun a ha => k6 a (by omega))
  · intro v hv
    have e : σ5 (H0 + 2 * n + v) = σ3 (H0 + 2 * n + v) := by
      refine f5 _ (by omega) (fun u hu => ?_) (by omega) (by omega)
      have := M0.lt u hu
      omega
    rw [k6 _ (by omega), e, mem3 _ (by omega)]
    exact inv.deg v hv
  · rw [hσ6, update_self]
  · rw [k6 91 (by omega), reg5 91 (by omega),
      k3 91 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact inv.r91
  · rw [k6 92 (by omega), reg5 92 (by omega), q92, hp]
    congr 1
  · refine inv.seg.congr (fun b h1 h2 => ?_)
    rw [triples_length] at h2
    have e : σ5 b = σ3 b := by
      refine f5 b (by omega) (fun u _ => ?_) (by omega) (by omega)
      omega
    rw [k6 b (by omega), e, mem3 b (by omega)]
  · intro v hv
    by_cases hvT : v ∈ T i
    · refine ⟨i + 1, le_rfl, ?_⟩
      rw [k6 _ (by omega)]
      exact hstamp v hvT
    · obtain ⟨s, hs, es'⟩ := inv.stamp v hv
      refine ⟨s, by omega, ?_⟩
      have e : σ5 (H0 + 3 * n + v) = σ3 (H0 + 3 * n + v) := by
        refine f5 _ (by omega) (fun u hu => ?_) (by omega) (by omega)
        have := M0.lt u hu
        have : v ≠ u := fun h => hvT (h ▸ hu)
        omega
      rw [k6 _ (by omega), e, mem3 _ (by omega)]
      exact es'
  · intro j hij hj v hv
    have hvn : v < n := (hok j hj).lt v hv
    have hvT : v ∉ T i := fun h =>
      Finset.disjoint_left.1 (hd j hj i hi (by omega)) hv h
    have e : ∀ c, c = 6 ∨ c = 11 → σ6 (H0 + c * n + v) = σ (H0 + c * n + v) := by
      intro c hc
      have hca : 128 ≤ H0 + c * n + v := by omega
      have e : σ5 (H0 + c * n + v) = σ3 (H0 + c * n + v) := by
        refine f5 _ (by omega) (fun u hu => ?_) (by rcases hc with rfl | rfl <;> omega)
          (by rcases hc with rfl | rfl <;> omega)
        have := M0.lt u hu
        have : v ≠ u := fun h => hvT (h ▸ hu)
        rcases hc with rfl | rfl <;> omega
      rw [k6 _ (by omega), e, mem3 _ (by omega)]
    rw [e 6 (Or.inl rfl), e 11 (Or.inr rfl)]
    exact inv.clean j (by omega) hj v hv
  · rw [hacc, enc_append]
    refine Seg.append ?_ ?_
    · rw [hLacc]
      refine inv.out.congr (fun b h1 h2 => ?_)
      rw [← hLacc] at h2
      have e : σ5 b = σ3 b := by
        refine f5 b (by omega) (fun u hu => ?_) (by omega) (by omega)
        have := M0.lt u hu
        omega
      rw [k6 b (by omega), e, mem3 b (by omega)]
    · exact hLseg.congr (fun b h1 h2 => k6 b (by omega))
  · rw [hacc, enc_append, k6 22 (by omega), h522, List.length_append]
    congr 1; omega
  · rw [hacc, k6 23 (by omega), h523, List.length_append]
  · rw [hacc, enc_append, List.length_append, Finset.sum_range_succ]
    omega
  · rw [hacc, List.length_append, Finset.sum_range_succ]
    omega
  · intro j hj
    by_cases hji : j = i
    · subst hji
      rw [hf'i]
      exact ⟨hLnd, hLfs, hout, hLne⟩
    · rw [hf'j j (by omega)]
      exact inv.regs j (by omega)

theorem mols_spec {σ : Regs} {f0 : ℕ → List (List ℕ)}
    (hB : 128 ≤ B) (hH0 : H0 = B + Len + 32) (hbound : H0 + 16 * n + 2 * Len + 100 ≤ V)
    (hoff : off + 3 * ms.length ≤ Len) (hfree : free ≤ H0 + 15 * n + 8 + 2 * Len)
    (hkn : k ≤ n) (hN : ms.length ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (hfsLen : 2 * fs.length ≤ Len) (hfl : ∀ v < n, (eadj fs v).Nodup)
    (hok : ∀ j (h : j < ms.length), MolOK n (eadj fs) (ms[j]) (T j) (pr j) (dep j) (path j))
    (hd : ∀ i < ms.length, ∀ j < ms.length, i ≠ j → Disjoint (T i) (T j))
    (inv : MInvL n H0 B k free off es fs ms T path 0 f0 σ) :
    Runs V (.whilelt 90 91 molBody) σ (fun t σ' =>
      t ≤ ∑ j ∈ Finset.range ms.length, molCost n es fs T j + 1 ∧
      ∃ f, MInvL n H0 B k free off es fs ms T path ms.length f σ') := by
  refine r_whileP (fun p τ => ∃ i f, MInvL n H0 B k free off es fs ms T path i f τ ∧
      p = ∑ j ∈ Finset.Ico i ms.length, molCost n es fs T j)
    (∑ j ∈ Finset.range ms.length, molCost n es fs T j)
    ⟨0, f0, inv, by rw [Finset.range_eq_Ico]⟩ ?_ ?_
  · rintro p τ ⟨i, f, hI, hp⟩ hlt
    have hi : i < ms.length := by
      rw [hI.r90, hI.r91] at hlt; exact_mod_cast hlt
    refine r_mono (mol_spec hB hH0 hbound hoff hfree hkn hN hes hfs hfsLen hfl hok hd hI hi) ?_
    rintro t τ' ⟨ht, f', hI'⟩
    refine ⟨_, ⟨i + 1, f', hI', rfl⟩, ?_⟩
    rw [hp, Finset.sum_eq_sum_Ico_succ_bot hi]
    omega
  · rintro t p τ ⟨i, f, hI, hp⟩ hlt ht
    have hi : i = ms.length := by
      have := hI.le
      rw [hI.r90, hI.r91] at hlt
      have : ¬ i < ms.length := fun h => hlt (by exact_mod_cast h)
      omega
    subst hi
    exact ⟨by omega, f, hI⟩

end

/-! ## The whole program -/

theorem nodup_flatMap_toFinset (N : ℕ) (f : ℕ → List (List ℕ)) (T : ℕ → Finset ℕ)
    (hfs : ∀ j < N, ((f j).map List.toFinset).Nodup)
    (hne : ∀ j < N, ∀ R ∈ f j, R ≠ [] ∧ ∀ v ∈ R, v ∈ T j)
    (hd : ∀ i < N, ∀ j < N, i ≠ j → Disjoint (T i) (T j)) :
    (((List.range N).flatMap f).map List.toFinset).Nodup := by
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun j hj => hfs j (List.mem_range.1 hj), ?_⟩
  refine List.Nodup.pairwise_of_forall_ne List.nodup_range (fun i hi j hj hij => ?_)
  intro S hSi hSj
  have hi' := List.mem_range.1 hi
  have hj' := List.mem_range.1 hj
  obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hSi
  obtain ⟨R', hR', e⟩ := List.mem_map.1 hSj
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil R (hne i hi' R hR).1
  have hv' : v ∈ R' := by
    have : v ∈ R'.toFinset := by rw [e]; exact List.mem_toFinset.2 hv
    exact List.mem_toFinset.1 this
  exact Finset.disjoint_left.1 (hd i hi' j hj' hij) ((hne i hi' R hR).2 v hv)
    ((hne j hj' R' hR').2 v hv')

theorem sum_wsum_le {n N : ℕ} (es fs : List (ℕ × ℕ)) (T : ℕ → Finset ℕ)
    (hlt : ∀ j < N, ∀ v ∈ T j, v < n) (hd : ∀ i < N, ∀ j < N, i ≠ j → Disjoint (T i) (T j)) :
    ∑ j ∈ Finset.range N, wsum (T j) (eadj es) (eadj fs) ≤ 2 * es.length + 2 * fs.length + n := by
  unfold wsum
  have hdis : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint T := fun i hi j hj h =>
    hd i (by simpa using hi) j (by simpa using hj) h
  rw [← Finset.sum_biUnion hdis, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := sum_eadj_le es ((Finset.range N).biUnion T)
  have h2 := sum_eadj_le fs ((Finset.range N).biUnion T)
  have h3 : ∑ _v ∈ (Finset.range N).biUnion T, 1 ≤ n := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_biUnion hdis]
    exact sum_card_le T hlt hd
  omega

set_option maxHeartbeats 2000000 in
theorem chk_prog2_spec {V n k : ℕ} {es fs : List (ℕ × ℕ)} {ms : List (ℕ × ℕ × ℕ)}
    {T : ℕ → Finset ℕ} {pr dep : ℕ → ℕ → ℕ} {path : ℕ → ℕ → ℕ → Finset ℕ}
    (hkn : k ≤ n) (hN : ms.length ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (hfl : ∀ v < n, (eadj fs v).Nodup)
    (hok : ∀ j (h : j < ms.length), MolOK n (eadj fs) (ms[j]) (T j) (pr j) (dep j) (path j))
    (hd : ∀ i < ms.length, ∀ j < ms.length, i ≠ j → Disjoint (T i) (T j))
    (I : List ℕ) (hI : I = input2 n es k fs ms)
    (σ : Regs) (h0 : σ 0 = (I.length : ℤ)) (hseg : Seg σ 1 I) (hzero : ∀ a, I.length < a → σ a = 0)
    (hb : Bounded V σ) (hV : 200 * (n + I.length) + 2000 ≤ V) :
    Runs V prog2 σ (fun t σ' =>
      t ≤ 20000 * (Nat.size n + 2) * (n + es.length + fs.length) + 20000 ∧
      ∃ f : ℕ → List (List ℕ),
        (∀ j < ms.length,
          Regions (eadj es) (path j) (T j) (fun v => (eadj fs v).length ≤ k) (f j)) ∧
        (∀ R ∈ (List.range ms.length).flatMap f, R.Nodup ∧ ∀ v ∈ R, v < n) ∧
        (((List.range ms.length).flatMap f).map List.toFinset).Nodup ∧
        σ' 0 = ((((List.range ms.length).flatMap f).length ::
          enc ((List.range ms.length).flatMap f)).length : ℤ) ∧
        Seg σ' 1 (((List.range ms.length).flatMap f).length ::
          enc ((List.range ms.length).flatMap f))) := by
  have hIlen : I.length = 5 + 2 * es.length + 2 * fs.length + 3 * ms.length := by
    rw [hI]
    simp only [input2, List.length_append, List.length_cons, List.length_nil, pairs_length,
      triples_length]
    omega
  obtain ⟨Len, hLen⟩ : ∃ Len, Len = I.length := ⟨_, rfl⟩
  have hn : σ 1 = (n : ℤ) := by
    have := hseg 0 (by omega)
    simpa [hI, input2] using this
  have hk : σ 2 = (es.length : ℤ) := by
    have := hseg 1 (by omega)
    simpa [hI, input2] using this
  unfold prog2
  refine r_seq (relocate_spec σ Len es.length (by omega) (hLen ▸ h0) hk hb (by omega) _ ?_)
  intro t1 σ1 B ht1 hBdef c0 c1 ccopy czero hb1
  obtain ⟨H0, hH0⟩ : ∃ H0, H0 = B + Len + 32 := ⟨_, rfl⟩
  have hB : 128 ≤ B := by omega
  have hbound : H0 + 16 * n + 2 * Len + 100 ≤ V := by omega
  have hseg1 : Seg σ1 (B + 1) I := by
    intro i hi
    have e := ccopy (i + 1) (Or.inl (by omega))
    rw [show B + 1 + i = B + (i + 1) by omega, e, Nat.add_comm i 1]
    exact hseg i hi
  have hz : ∀ a, H0 ≤ a → σ1 a = 0 := fun a ha =>
    czero a (by omega) (hzero a (by omega))
  have e1n : σ1 (B + 1) = (n : ℤ) := by
    have e := ccopy 1 (Or.inl (by omega))
    rw [e]; exact hn
  have main : Runs V main2 σ1 (fun t σ' =>
      t ≤ 24 * es.length + 34 * fs.length +
          (∑ j ∈ Finset.range ms.length, molCost n es fs T j) + 100 ∧
      ∃ f : ℕ → List (List ℕ),
        (∀ j < ms.length,
          Regions (eadj es) (path j) (T j) (fun v => (eadj fs v).length ≤ k) (f j)) ∧
        (enc ((List.range ms.length).flatMap f)).length ≤ 2 * n ∧
        σ' 1 = ((H0 + 13 * n : ℕ) : ℤ) ∧
        σ' (H0 + 13 * n) = (((((List.range ms.length).flatMap f).length ::
          enc ((List.range ms.length).flatMap f)).length : ℕ) : ℤ) ∧
        Seg σ' (H0 + 13 * n + 1) (((List.range ms.length).flatMap f).length ::
          enc ((List.range ms.length).flatMap f))) := by
    unfold main2
    refine r_seq (r_mono (setup_spec (n := n) c0 c1 e1n hB (by omega) hH0) ?_)
    rintro t2 σ2 ⟨ht2, hcn, h21, h22, h23, h2_1, k2⟩
    have mem2 : ∀ a, 26 ≤ a → σ2 a = σ1 a := k2
    have hC := hcn 0 (update σ2 24 0) (by rw [update_self]; simp)
      (fun a ha => update_of_ne (by omega) ..)
    have creg : ∀ a, a < 20 → a ≠ 24 → (update σ2 24 0) a = σ2 a :=
      fun a _ ha => update_of_ne ha ..
    have lay2 : Lay V n H0 B Len I σ2 := by
      refine ⟨hB, hH0, hbound, hLen.symm, hseg1.congr (fun b h1 h2 => mem2 b (by omega)),
        ?_, ?_, ?_, ?_⟩
      · rw [← creg 3 (by omega) (by omega)]; exact hC.r3
      · rw [← creg 5 (by omega) (by omega)]; exact hC.r5
      · rw [← creg 6 (by omega) (by omega)]; exact hC.r6
      · rw [← creg 7 (by omega) (by omega)]; exact hC.r7
    have heap2 : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ2 := by
      refine ⟨h21, le_rfl, fun v hv => ?_, fun v hv => ?_⟩
      · show σ2 (H0 + v) = 0
        rw [mem2 _ (by omega)]; exact hz _ (by omega)
      · show σ2 (H0 + n + v) = 0
        rw [mem2 _ (by omega)]; exact hz _ (by omega)
    have hd2 : ∀ v < n, σ2 (H0 + 2 * n + v) = 0 := fun v hv => by
      rw [mem2 _ (by omega)]; exact hz _ (by omega)
    subst hI
    refine r_seq (r_mono (parse2_spec lay2 h2_1 hes hfs heap2 hd2) ?_)
    rintro t3 σ3 ⟨ht3, k3, hd3, ⟨free, heap3, hfree⟩, h324, h390, h391, h392⟩
    have hmem3 : ∀ a, H0 + 3 * n ≤ a → a < H0 + 15 * n + 8 → σ3 a = 0 := by
      intro a h1 h2
      rw [k3 a (by omega) (by omega) (by omega) (by omega) (by omega) h2, mem2 a (by omega)]
      exact hz a (by omega)
    have kreg : ∀ a, a < 20 → σ3 a = σ2 a := fun a ha =>
      k3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have cn3 : Const n H0 k σ3 := hcn k σ3 h324 kreg
    have inv0 : MInvL n H0 B k free (5 + 2 * es.length + 2 * fs.length) es fs ms T path 0
        (fun _ => []) σ3 := by
      refine ⟨by omega, cn3, heap3, hd3, h390, h391, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [enc],
        by simp, fun j hj => absurd hj (by omega)⟩
      · rw [h392]; congr 1; omega
      · have e : input2 n es k fs ms
            = ([n, es.length] ++ pairs es ++ [k, fs.length] ++ pairs fs ++ [ms.length])
              ++ triples ms := rfl
        have el : ([n, es.length] ++ pairs es ++ [k, fs.length] ++ pairs fs ++ [ms.length]).length
            = 5 + 2 * es.length + 2 * fs.length := by
          simp only [List.length_append, List.length_cons, List.length_nil, pairs_length]
          omega
        intro i hi
        have hi' : i < (triples ms).length := hi
        have := lay2.seg (5 + 2 * es.length + 2 * fs.length + i) (by
          rw [e, List.length_append, el]; omega)
        have hel : (input2 n es k fs ms)[5 + 2 * es.length + 2 * fs.length + i]'(by
            rw [e, List.length_append, el]; omega) = (triples ms)[i] := by
          simp only [e]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hel] at this
        have hrl := triples_length ms
        rw [k3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          show B + 1 + (5 + 2 * es.length + 2 * fs.length) + i
            = B + 1 + (5 + 2 * es.length + 2 * fs.length + i) by omega]
        exact this
      · intro v hv
        exact ⟨0, le_rfl, by rw [hmem3 _ (by omega) (by omega)]; rfl⟩
      · intro j _ hj v hv
        have := (hok j hj).lt v hv
        exact ⟨hmem3 _ (by omega) (by omega), hmem3 _ (by omega) (by omega)⟩
      · intro i hi
        exact absurd hi (by simp [enc])
      · rw [k3 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h22]
        simp [enc]
      · rw [k3 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h23]
        simp
    have hfsL : 2 * fs.length ≤ Len := by omega
    refine r_seq (r_mono (mols_spec hB hH0 hbound (by omega) hfree hkn hN hes hfs hfsL hfl hok hd
      inv0) ?_)
    rintro t4 σ4 ⟨ht4, f, inv⟩
    have hsum := sum_card_le (n := n) (N := ms.length) T (fun j hj => (hok j hj).lt) hd
    have holen := inv.olen
    have hlo := inv.heap.lo
    refine r_mono (finish_spec inv.cn.r18 inv.cn.r3 inv.r22 inv.r23 (by omega) (by omega)
      (by omega)) ?_
    rintro t6 σ6 ⟨ht6, h61, h6O, h6c, k6⟩
    refine ⟨by omega, f, inv.regs, by omega, h61, ?_, ?_⟩
    · rw [h6O, List.length_cons]
      congr 1
      omega
    · intro i hi
      cases i with
      | zero => simpa using h6c
      | succ i =>
        rw [List.length_cons] at hi
        rw [k6 _ (by omega) (by omega) (by omega) (by omega) (by omega), List.getElem_cons_succ,
          show H0 + 13 * n + 1 + (i + 1) = H0 + 13 * n + 2 + i by omega]
        exact inv.out i (by omega)
  refine r_seq (r_mono (r_bounded hb1 main) ?_)
  rintro t2 σ2 ⟨⟨ht2, f, hregs, henc, h21, h2O, h2seg⟩, hb2⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (List.range ms.length).flatMap f := ⟨_, rfl⟩
  rw [← hL] at henc h2O h2seg
  have hc : (L.length :: enc L).length = (enc L).length + 1 := rfl
  refine writeOut_spec σ2 (H0 + 13 * n) (L.length :: enc L).length h21 h2O (by omega) (by omega)
    hb2 (by omega) _ ?_
  intro t3 σ3 ht3 o0 oj
  refine ⟨?_, f, hregs, ?_, ?_, ?_, ?_⟩
  · have hws := sum_wsum_le (n := n) (N := ms.length) es fs T (fun j hj => (hok j hj).lt) hd
    have hmc : mc n ≤ 98 * (Nat.size n + 2) := by unfold mc fc; omega
    have hcost : ∑ j ∈ Finset.range ms.length, molCost n es fs T j
        ≤ 20 * mc n * (2 * es.length + 2 * fs.length + n) + 62 * ms.length := by
      unfold molCost
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ hws) ?_
      simp [Nat.mul_comm]
    have h1 : 20 * mc n * (2 * es.length + 2 * fs.length + n)
        ≤ 3920 * ((Nat.size n + 2) * (n + es.length + fs.length)) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hmc)
        (show 2 * es.length + 2 * fs.length + n ≤ 2 * (n + es.length + fs.length) by omega)
      refine le_trans this (le_of_eq ?_)
      ring
    have hX : n + es.length + fs.length ≤ (Nat.size n + 2) * (n + es.length + fs.length) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_assoc]
    omega
  · rw [← hL]
    intro R hR
    rw [hL] at hR
    obtain ⟨j, hj, hRj⟩ := List.mem_flatMap.1 hR
    have hj' := List.mem_range.1 hj
    exact ⟨(hregs j hj').1 R hRj, fun v hv =>
      (hok j hj').lt v (((hregs j hj').2.2.2 R hRj).2 v hv)⟩
  · exact nodup_flatMap_toFinset ms.length f T (fun j hj => (hregs j hj).2.1)
      (fun j hj => (hregs j hj).2.2.2) hd
  · rw [← hL]; exact o0
  · rw [← hL]
    intro i hi
    rw [oj (1 + i) (by omega) (by omega),
      show H0 + 13 * n + (1 + i) = H0 + 13 * n + 1 + i by omega]
    exact h2seg i hi

end MinDegST.Reg
end

theorem solution : type_of% @MinDegST.Reg.chk_prog2_spec := @MinDegST.Reg.chk_prog2_spec

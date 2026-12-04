-- Prove2me | solution 1 for MinDegST.Reg.bfs_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:27:22.242922+00:00
-- url     : https://prove2.me/submissions/fe5ca75d-befb-4d31-81f4-2fff1bf17e7e

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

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

/-- `b` is the parent of `a` inside `S`. -/
def PStep (pr : ℕ → ℕ) (S : Finset ℕ) (a b : ℕ) : Prop := pr a = b + 1 ∧ a ∈ S ∧ b ∈ S

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

theorem IsRooted.dep_step (h : IsRooted T r pr dep) {a b : ℕ} (s : PStep pr T a b) :
    dep a = dep b + 1 := by
  obtain ⟨e, ha, hb⟩ := s
  by_cases har : a = r
  · subst har
    rcases h.pr_root with h0 | ⟨c, hc, h1⟩
    · omega
    · have : c = b := by omega
      exact absurd (this ▸ hb) hc
  · obtain ⟨p, _, e1, e2⟩ := h.par a ha har
    have : p = b := by omega
    rw [← this]; exact e2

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

theorem Stat.frame {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (h : Stat n H0 k j lo hi T adj fl dF σ) (hT : ∀ v ∈ T, v < n)
    (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (er : ∀ a, a < 21 ∨ a = 24 → σ' a = σ a)
    (em : ∀ a, (H0 ≤ a ∧ a < H0 + 3 * n) ∨ lo ≤ a → σ' a = σ a) :
    Stat n H0 k j lo hi T adj fl dF σ' where
  cn := h.cn.frame (fun a ha => er a (by omega))
  r20 := by rw [er 20 (by omega)]; exact h.r20
  g v hv := by
    have := hT v hv
    rw [em _ (by omega)]
    exact (h.g v hv).mono le_rfl (fun a ha _ => em a (Or.inr ha))
  f v hv := by
    have := hT v hv
    rw [em _ (by omega)]
    exact (h.f v hv).mono le_rfl (fun a ha _ => em a (Or.inr ha))
  d v hv := by
    have := hT v hv
    rw [em _ (by omega)]; exact h.d v hv

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Breadth-first search -/

theorem nodup_len_le {l : List ℕ} {T : Finset ℕ} (h : l.Nodup) (s : ∀ v ∈ l, v ∈ T) :
    l.length ≤ T.card := by
  rw [← List.toFinset_card_of_nodup h]
  exact Finset.card_le_card (fun v hv => s v (List.mem_toFinset.1 hv))

theorem QMem.frame {n H0 j : ℕ} {pr dep : ℕ → ℕ} {T : Finset ℕ} {ql : List ℕ} {σ σ' : Regs}
    (h : QMem n H0 j pr dep T ql σ) (hT : ∀ v ∈ T, v < n) (hc : T.card ≤ n) (hH : 128 ≤ H0)
    (e31 : σ' 31 = σ 31)
    (e : ∀ a, (H0 + 3 * n ≤ a ∧ a < H0 + 6 * n) ∨ (H0 + 9 * n ≤ a ∧ a < H0 + 10 * n) →
      σ' a = σ a) : QMem n H0 j pr dep T ql σ' where
  nodup := h.nodup
  sub := h.sub
  q i hi := by
    have := nodup_len_le h.nodup h.sub
    rw [e _ (by omega)]; exact h.q i hi
  cnt := by rw [e31]; exact h.cnt
  par v hv := by
    have := hT v (h.sub v hv)
    rw [e _ (by omega)]; exact h.par v hv
  dp v hv := by
    have := hT v (h.sub v hv)
    rw [e _ (by omega)]; exact h.dp v hv
  st v hv := by
    have := hT v (h.sub v hv)
    rw [e _ (by omega)]; exact h.st v hv

theorem BFrame.trans {n H0 : ℕ} {T : Finset ℕ} {σ σ₁ σ₂ : Regs} (h1 : BFrame n H0 T σ σ₁)
    (h2 : BFrame n H0 T σ₁ σ₂) : BFrame n H0 T σ σ₂ :=
  fun a x y z => (h2 a x y z).trans (h1 a x y z)

theorem BFrame.reg {n H0 : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : BFrame n H0 T σ σ')
    (hH : 128 ≤ H0) {a : ℕ} (ha : a < 31 ∨ (41 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega)

theorem BFrame.stat {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (h : BFrame n H0 T σ σ') (s : Stat n H0 k j lo hi T adj fl dF σ)
    (hT : ∀ v ∈ T, v < n) (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo) :
    Stat n H0 k j lo hi T adj fl dF σ' := by
  refine s.frame hT hH hlo (fun a ha => h.reg hH (by omega)) (fun a ha => ?_)
  refine h a (by omega) (fun v hv => ?_) (by omega)
  have := hT v hv
  omega

theorem bfsInit_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) (h25 : σ 25 = (r : ℤ)) (h26 : σ 26 = (pr r : ℤ)) :
    Runs V bfsInit σ (fun t σ' => t = 9 ∧ QMem n H0 j pr dep T [r] σ' ∧ σ' 32 = ((0 : ℕ) : ℤ) ∧
      BFrame n H0 T σ σ') := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hrT := g.tree.root_mem
  have hrn := g.sub r hrT
  have h14 := S.cn.r14
  have h9 := S.cn.r9
  have h10 := S.cn.r10
  have h8 := S.cn.r8
  have h19 := S.cn.r19
  have h20 := S.r20
  unfold bfsInit
  refine r_seq (r_storeN (H0 + 9 * n) (r : ℤ) h14 h25 ?_)
  refine r_seq (r_addN (H0 + 4 * n) r (by simp (disch := omega) only [update_of_ne, h9])
    (by simp (disch := omega) only [update_of_ne, h25]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 4 * n + r) (pr r : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h26]) ?_)
  refine r_seq (r_addN (H0 + 5 * n) r (by simp (disch := omega) only [update_of_ne, h10])
    (by simp (disch := omega) only [update_of_ne, h25]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 5 * n + r) ((0 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h19]) ?_)
  refine r_seq (r_addN (H0 + 3 * n) r (by simp (disch := omega) only [update_of_ne, h8])
    (by simp (disch := omega) only [update_of_ne, h25]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 3 * n + r) (j : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h20]) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_const (by simp) ?_
  refine ⟨rfl, ?_, by rw [update_self]; simp, ?_⟩
  · constructor
    · exact List.nodup_singleton r
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]; exact hrT
    · intro i hi
      have : i = 0 := by simpa using hi
      subst this
      simp (disch := omega) only [update_of_ne, Nat.add_zero, List.getElem_cons_zero]
      have e : H0 + 9 * n ≠ H0 + 3 * n + r := by omega
      have e' : H0 + 9 * n ≠ H0 + 4 * n + r := by omega
      have e'' : H0 + 9 * n ≠ H0 + 5 * n + r := by omega
      simp (disch := omega) only [update_of_ne, update_self]
    · simp (disch := omega) only [update_of_ne, update_self]
      simp
    · intro v hv
      rw [List.mem_singleton] at hv
      subst hv
      simp (disch := omega) only [update_of_ne, update_self]
    · intro v hv
      rw [List.mem_singleton] at hv
      subst hv
      simp (disch := omega) only [update_of_ne, update_self]
      rw [g.tree.dep_root]
    · intro v hv
      rw [List.mem_singleton] at hv
      subst hv
      simp (disch := omega) only [update_of_ne, update_self]
  · intro a h1 h2 h3
    have := h2 r hrT
    have : a ≠ H0 + 9 * n := by omega
    simp (disch := omega) only [update_of_ne]

/-- The children of `v` found in the part `l` of its forest list. -/
def kids (pr : ℕ → ℕ) (v : ℕ) (l : List ℕ) : List ℕ := l.filter fun w => w + 1 ≠ pr v

set_option maxHeartbeats 2000000 in
/-- The inner loop of the search: scan the forest list of `v`. -/
theorem bfsScan_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) {v : ℕ} (hv : v ∈ T) {ql : List ℕ}
    (Q : QMem n H0 j pr dep T ql σ) (hvq : v ∈ ql)
    (hfresh : ∀ w ∈ T, pr w = v + 1 → w ∉ ql)
    (h33 : σ 33 = (v : ℤ)) (h35 : σ 35 = (pr v : ℤ)) (h36 : σ 36 = ((dep v + 1 : ℕ) : ℤ))
    (h37 : LList σ lo hi (σ 37) (fl v)) :
    Runs V (.whilelt 19 37 bfsNb) σ (fun t σ' => t ≤ 25 * (fl v).length + 1 ∧
      QMem n H0 j pr dep T (ql ++ kids pr v (fl v)) σ' ∧ BFrame n H0 T σ σ' ∧
      (∀ b, 32 ≤ b → b ≤ 36 → σ' b = σ b)) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hhi := M.hi_le
  have hvn := g.sub v hv
  have hdv := g.dep_le v hv
  have hkidT : ∀ w ∈ kids pr v (fl v), w ∈ T ∧ pr w = v + 1 ∧ dep w = dep v + 1 := by
    intro w hw
    rw [kids, List.mem_filter] at hw
    obtain ⟨hw, hne⟩ := hw
    have hne : w + 1 ≠ pr v := by simpa using hne
    rcases (M.fl_mem v hv w).1 hw with ⟨hwT, e⟩ | e
    · have st : PStep pr T w v := ⟨e, hwT, hv⟩
      exact ⟨hwT, e, g.tree.dep_step st⟩
    · exact absurd e.symm hne
  refine r_whileP (fun p τ => BFrame n H0 T σ τ ∧ (∀ b, 32 ≤ b → b ≤ 36 → τ b = σ b) ∧ ∃ done todo,
      fl v = done ++ todo ∧ LList τ lo hi (τ 37) todo ∧
      QMem n H0 j pr dep T (ql ++ kids pr v done) τ ∧ 25 * todo.length ≤ p)
    (25 * (fl v).length) ?_ ?_ ?_
  · exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, [], fl v, rfl, h37, by simpa [kids] using Q, le_rfl⟩
  · rintro p τ ⟨fτ, h32, done, todo, hsplit, hl, Qτ, hp⟩ hlt
    have Sτ := fτ.stat S g.sub hH hlo
    have h19 : τ 19 = 0 := Sτ.cn.r19
    cases todo with
    | nil =>
      simp only [LList] at hl
      rw [h19, hl] at hlt
      exact absurd hlt (lt_irrefl _)
    | cons w rest =>
      obtain ⟨a, ha, hloa, hahi, haw, hrest⟩ := hl
      have hw : w ∈ fl v := by rw [hsplit]; simp
      have hwn := M.fl_lt v hv w hw
      have h3 := Sτ.cn.r3
      have h9 := Sτ.cn.r9
      have h10 := Sτ.cn.r10
      have h8 := Sτ.cn.r8
      have h14 := Sτ.cn.r14
      have h20 := Sτ.r20
      have e33 : τ 33 = (v : ℤ) := by rw [h32 33 (by omega) (by omega)]; exact h33
      have e35 : τ 35 = (pr v : ℤ) := by rw [h32 35 (by omega) (by omega)]; exact h35
      have e36 : τ 36 = ((dep v + 1 : ℕ) : ℤ) := by rw [h32 36 (by omega) (by omega)]; exact h36
      have hprv := g.pr_le v hv
      have hnd : (done ++ w :: rest).Nodup := hsplit ▸ M.fl_nodup v hv
      have hwdone : w ∉ done := by
        intro h
        exact (List.nodup_append.1 hnd).2.2 w h w (by simp) rfl
      have hsplit' : fl v = (done ++ [w]) ++ rest := by rw [hsplit]; simp
      have hnext : ∀ τ' : Regs, (∀ b, lo ≤ b → b < hi → τ' b = τ b) →
          LList τ' lo hi (τ' (a + 1)) rest := by
        intro τ' e
        rw [e (a + 1) (by omega) (by omega)]
        exact hrest.mono le_rfl (fun b h1 h2 => e b h1 h2)
      -- the two instructions that advance the list pointer
      have tail : ∀ τ' : Regs, τ' 37 = (a : ℤ) → τ' 3 = ((1 : ℕ) : ℤ) →
          (∀ b, lo ≤ b → b < hi → τ' b = τ b) → BFrame n H0 T σ τ' → (∀ b, 32 ≤ b → b ≤ 36 → τ' b = σ b) →
          QMem n H0 j pr dep T (ql ++ kids pr v (done ++ [w])) τ' →
          Runs V (.seq (.add 40 37 3) (.load 37 40)) τ' (fun t σ' => t = 2 ∧
            BFrame n H0 T σ σ' ∧ (∀ b, 32 ≤ b → b ≤ 36 → σ' b = σ b) ∧ ∃ done todo,
            fl v = done ++ todo ∧ LList σ' lo hi (σ' 37) todo ∧
            QMem n H0 j pr dep T (ql ++ kids pr v done) σ' ∧ todo.length = rest.length) := by
        intro τ' t37 t3 tm tf t32 tq
        refine r_seq (r_addN a 1 t37 t3 (by omega) ?_)
        refine r_loadN (a + 1) (τ' (a + 1)) (update_self ..)
          (by simp (disch := omega) only [update_of_ne]) ?_
        have f2 : BFrame n H0 T τ' (update (update τ' 40 ((a + 1 : ℕ) : ℤ)) 37 (τ' (a + 1))) := by
          intro b h1 _ _
          simp (disch := omega) only [update_of_ne]
        refine ⟨rfl, tf.trans f2, fun b h1 h2 => by
            simp (disch := omega) only [update_of_ne]; exact t32 b h1 h2,
          done ++ [w], rest, hsplit', ?_, ?_, rfl⟩
        · rw [update_self]
          have := hnext (update (update τ' 40 ((a + 1 : ℕ) : ℤ)) 37 (τ' (a + 1)))
            (fun b h1 h2 => by simp (disch := omega) only [update_of_ne]; exact tm b h1 h2)
          simpa (disch := omega) only [update_of_ne] using this
        · exact tq.frame g.sub hTn hH (by simp (disch := omega) only [update_of_ne])
            (fun b hb => by simp (disch := omega) only [update_of_ne])
      unfold bfsNb
      refine r_seq (r_loadN a (w : ℤ) ha haw ?_)
      refine r_seq (r_addN w 1 (update_self ..) (by simp (disch := omega) only [update_of_ne, h3])
        (by omega) ?_)
      obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update τ 38 (w : ℤ)) 39 ((w + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
      rw [← hτ1]
      have k1 : ∀ b, b ≠ 38 → b ≠ 39 → τ1 b = τ b := by
        intro b h1 h2
        rw [hτ1]
        simp only [update_of_ne h2, update_of_ne h1]
      have f1 : BFrame n H0 T σ τ1 :=
        fτ.trans (fun b h1 _ _ => k1 b (by omega) (by omega))
      have q38 : τ1 38 = (w : ℤ) := by
        rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
      have q39 : τ1 39 = ((w + 1 : ℕ) : ℤ) := by rw [hτ1, update_self]
      have q35 : τ1 35 = (pr v : ℤ) := by rw [k1 35 (by omega) (by omega)]; exact e35
      have Q1 : QMem n H0 j pr dep T (ql ++ kids pr v done) τ1 :=
        Qτ.frame g.sub hTn hH (k1 31 (by omega) (by omega))
          (fun b hb => k1 b (by omega) (by omega))
      -- the child case
      have hkid : w + 1 ≠ pr v → Runs V bfsKid τ1 (fun t σ' => t = 10 ∧ BFrame n H0 T σ σ' ∧
          (∀ b, 32 ≤ b → b ≤ 36 → σ' b = σ b) ∧ σ' 37 = (a : ℤ) ∧ σ' 3 = ((1 : ℕ) : ℤ) ∧
          (∀ b, lo ≤ b → b < hi → σ' b = τ b) ∧
          QMem n H0 j pr dep T (ql ++ kids pr v (done ++ [w])) σ') := by
        intro hne
        have hwk : w ∈ kids pr v (fl v) := List.mem_filter.2 ⟨hw, by simpa using hne⟩
        obtain ⟨hwT, hpw, hdw⟩ := hkidT w hwk
        have hkids : kids pr v (done ++ [w]) = kids pr v done ++ [w] := by
          simp [kids, List.filter_append, hne]
        have hwq : w ∉ ql ++ kids pr v done := by
          rw [List.mem_append, not_or]
          refine ⟨hfresh w hwT hpw, fun h => hwdone ?_⟩
          exact (List.mem_filter.1 h).1
        have hlen : (ql ++ kids pr v done).length < n := by
          have h1 : (ql ++ kids pr v done ++ [w]).Nodup :=
            Qτ.nodup.append (List.nodup_singleton _) (fun x hx hx' => by
              rw [List.mem_singleton] at hx'; exact hwq (hx' ▸ hx))
          have h2 := nodup_len_le h1 (T := T) (fun x hx => by
            rcases List.mem_append.1 hx with hx | hx
            · exact Qτ.sub x hx
            · rw [List.mem_singleton] at hx; rw [hx]; exact hwT)
          rw [List.length_append, List.length_singleton] at h2
          omega
        obtain ⟨L, hL⟩ : ∃ L, L = ql ++ kids pr v done := ⟨_, rfl⟩
        rw [← hL] at Q1 hlen hwq
        have c31 : τ1 31 = (L.length : ℤ) := Q1.cnt
        have c9 : τ1 9 = ((H0 + 4 * n : ℕ) : ℤ) := by rw [k1 9 (by omega) (by omega)]; exact h9
        have c33 : τ1 33 = (v : ℤ) := by rw [k1 33 (by omega) (by omega)]; exact e33
        have c36 : τ1 36 = ((dep v + 1 : ℕ) : ℤ) := by rw [k1 36 (by omega) (by omega)]; exact e36
        have c3 : τ1 3 = ((1 : ℕ) : ℤ) := by rw [k1 3 (by omega) (by omega)]; exact h3
        have c10 : τ1 10 = ((H0 + 5 * n : ℕ) : ℤ) := by rw [k1 10 (by omega) (by omega)]; exact h10
        have c8 : τ1 8 = ((H0 + 3 * n : ℕ) : ℤ) := by rw [k1 8 (by omega) (by omega)]; exact h8
        have c14 : τ1 14 = ((H0 + 9 * n : ℕ) : ℤ) := by rw [k1 14 (by omega) (by omega)]; exact h14
        have c20 : τ1 20 = (j : ℤ) := by rw [k1 20 (by omega) (by omega)]; exact h20
        unfold bfsKid
        refine r_seq (r_addN (H0 + 4 * n) w c9 q38 (by omega) ?_)
        refine r_seq (r_addN v 1 (by simp (disch := omega) only [update_of_ne, c33])
          (by simp (disch := omega) only [update_of_ne, c3]) (by omega) ?_)
        refine r_seq (r_storeN (H0 + 4 * n + w) ((v + 1 : ℕ) : ℤ)
          (by simp (disch := omega) only [update_of_ne, update_self])
          (by simp (disch := omega) only [update_self]) ?_)
        refine r_seq (r_addN (H0 + 5 * n) w (by simp (disch := omega) only [update_of_ne, c10])
          (by simp (disch := omega) only [update_of_ne, q38]) (by omega) ?_)
        refine r_seq (r_storeN (H0 + 5 * n + w) ((dep v + 1 : ℕ) : ℤ)
          (by simp (disch := omega) only [update_self])
          (by simp (disch := omega) only [update_of_ne, c36]) ?_)
        refine r_seq (r_addN (H0 + 3 * n) w (by simp (disch := omega) only [update_of_ne, c8])
          (by simp (disch := omega) only [update_of_ne, q38]) (by omega) ?_)
        refine r_seq (r_storeN (H0 + 3 * n + w) (j : ℤ)
          (by simp (disch := omega) only [update_self])
          (by simp (disch := omega) only [update_of_ne, c20]) ?_)
        refine r_seq (r_addN (H0 + 9 * n) L.length (by simp (disch := omega) only [update_of_ne, c14])
          (by simp (disch := omega) only [update_of_ne, c31]) (by omega) ?_)
        refine r_seq (r_storeN (H0 + 9 * n + L.length) (w : ℤ)
          (by simp (disch := omega) only [update_self])
          (by simp (disch := omega) only [update_of_ne, q38]) ?_)
        refine r_addN L.length 1 (by simp (disch := omega) only [update_of_ne, c31])
          (by simp (disch := omega) only [update_of_ne, c3]) (by omega) ?_
        have hLq : ∀ x ∈ L, x ≠ w := fun x hx e => hwq (e ▸ hx)
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine f1.trans (fun b h1 h2 h3 => ?_)
          have := h2 w hwT
          simp (disch := omega) only [update_of_ne]
        · intro b h1 h2
          simp (disch := omega) only [update_of_ne]
          rw [k1 b (by omega) (by omega)]; exact h32 b h1 h2
        · simp (disch := omega) only [update_of_ne]
          rw [k1 37 (by omega) (by omega)]; exact ha
        · simp (disch := omega) only [update_of_ne, c3]
        · intro b h1 h2
          simp (disch := omega) only [update_of_ne]
          exact k1 b (by omega) (by omega)
        · rw [hkids, ← List.append_assoc, ← hL]
          constructor
          · refine Q1.nodup.append (List.nodup_singleton _) (fun x hx hx' => ?_)
            rw [List.mem_singleton] at hx'
            exact hwq (hx' ▸ hx)
          · intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact Q1.sub x hx
            · rw [List.mem_singleton] at hx; rw [hx]; exact hwT
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases e : i = L.length
            · subst e
              rw [List.getElem_append_right (le_refl _)]
              simp (disch := omega) only [update_of_ne, update_self]
              simp
            · have hi' : i < L.length := by omega
              rw [List.getElem_append_left hi']
              simp (disch := omega) only [update_of_ne]
              exact Q1.q i hi'
          · rw [update_self, List.length_append, List.length_singleton]
          · intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · have := g.sub x (Q1.sub x hx)
              have := hLq x hx
              simp (disch := omega) only [update_of_ne]
              exact Q1.par x hx
            · rw [List.mem_singleton] at hx
              subst hx
              simp (disch := omega) only [update_of_ne, update_self]
              rw [hpw]
          · intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · have := g.sub x (Q1.sub x hx)
              have := hLq x hx
              simp (disch := omega) only [update_of_ne]
              exact Q1.dp x hx
            · rw [List.mem_singleton] at hx
              subst hx
              simp (disch := omega) only [update_of_ne, update_self]
              rw [hdw]
          · intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · have := g.sub x (Q1.sub x hx)
              have := hLq x hx
              simp (disch := omega) only [update_of_ne]
              exact Q1.st x hx
            · rw [List.mem_singleton] at hx
              subst hx
              simp (disch := omega) only [update_of_ne, update_self]
      have hskip : w + 1 = pr v → QMem n H0 j pr dep T (ql ++ kids pr v (done ++ [w])) τ1 := by
        intro e
        have : kids pr v (done ++ [w]) = kids pr v done := by
          simp [kids, List.filter_append, e]
        rw [this]; exact Q1
      have hif : Runs V (.ifle 39 35 (.ifle 35 39 .skip bfsKid) bfsKid) τ1 (fun t σ' => t ≤ 14 ∧
          BFrame n H0 T σ σ' ∧ (∀ b, 32 ≤ b → b ≤ 36 → σ' b = σ b) ∧ σ' 37 = (a : ℤ) ∧
          σ' 3 = ((1 : ℕ) : ℤ) ∧
          (∀ b, lo ≤ b → b < hi → σ' b = τ b) ∧
          QMem n H0 j pr dep T (ql ++ kids pr v (done ++ [w])) σ') := by
        refine r_ifle (fun h1 => ?_) (fun h1 => ?_)
        · refine r_ifle (fun h2 => ?_) (fun h2 => ?_)
          · have e : w + 1 = pr v := by
              rw [q39, q35] at h1
              rw [q39, q35] at h2
              omega
            refine r_skip ⟨by omega, f1, ?_, ?_, ?_, ?_, hskip e⟩
            · intro b h1 h2
              rw [k1 b (by omega) (by omega)]; exact h32 b h1 h2
            · rw [k1 37 (by omega) (by omega)]; exact ha
            · rw [k1 3 (by omega) (by omega)]; exact h3
            · intro b h1 h2
              exact k1 b (by omega) (by omega)
          · have e : w + 1 ≠ pr v := by
              intro e
              rw [q39, q35, e] at h2
              exact h2 le_rfl
            refine r_mono (hkid e) ?_
            rintro t σ' ⟨ht, h⟩
            exact ⟨by omega, h⟩
        · have e : w + 1 ≠ pr v := by
            intro e
            rw [q39, q35, e] at h1
            exact h1 le_rfl
          refine r_mono (hkid e) ?_
          rintro t σ' ⟨ht, h⟩
          exact ⟨by omega, h⟩
      refine r_seq (r_mono hif ?_)
      rintro t σ' ⟨ht, f', h32', h37', h3', hm', Q'⟩
      refine r_mono (tail σ' h37' h3' hm' f' h32' Q') ?_
      rintro t2 σ'' ⟨ht2, f'', h32'', done', todo', e1, e2, e3, e4⟩
      refine ⟨25 * todo'.length, ⟨f'', h32'', done', todo', e1, e2, e3, le_rfl⟩, ?_⟩
      rw [List.length_cons] at hp
      rw [e4]; omega
  · rintro t p τ ⟨fτ, h32, done, todo, hsplit, hl, Qτ, hp⟩ hnlt ht
    have Sτ := fτ.stat S g.sub hH hlo
    have h19 : τ 19 = 0 := Sτ.cn.r19
    cases todo with
    | nil =>
      rw [List.append_nil] at hsplit
      rw [← hsplit] at Qτ
      exact ⟨by omega, Qτ, fτ, h32⟩
    | cons w rest =>
      obtain ⟨a, ha, hloa, _⟩ := hl
      rw [h19, ha] at hnlt
      exact absurd (show (0 : ℤ) < (a : ℤ) by omega) hnlt

/-- The state of the search after `i` nodes have been expanded. -/
structure BInv (r : ℕ) (pr : ℕ → ℕ) (T : Finset ℕ) (ql : List ℕ) (i : ℕ) : Prop where
  le : i ≤ ql.length
  mem : ∀ w, w ∈ ql ↔ w = r ∨ ∃ v ∈ ql.take i, w ∈ T ∧ pr w = v + 1

theorem chk_bfs_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) (h25 : σ 25 = (r : ℤ)) (h26 : σ 26 = (pr r : ℤ)) :
    Runs V bfs σ (fun t σ' => t ≤ (∑ v ∈ T, (25 * (fl v).length + 20)) + 15 ∧
      BFrame n H0 T σ σ' ∧ ∃ ql : List ℕ, QMem n H0 j pr dep T ql σ' ∧ ql.toFinset = T) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have hrT := g.tree.root_mem
  unfold bfs
  refine r_seq (r_mono (bfsInit_spec M S h25 h26) ?_)
  rintro t0 σ0 ⟨ht0, Q0, h32, f0⟩
  refine r_whileP (fun p τ => BFrame n H0 T σ τ ∧ ∃ ql i, QMem n H0 j pr dep T ql τ ∧
      BInv r pr T ql i ∧ τ 32 = (i : ℤ) ∧
      (∑ v ∈ T \ (ql.take i).toFinset, (25 * (fl v).length + 20)) ≤ p)
    (∑ v ∈ T, (25 * (fl v).length + 20)) ?_ ?_ ?_
  · refine ⟨f0, [r], 0, Q0, ⟨by simp, by simp⟩, h32, ?_⟩
    simp
  · rintro p τ ⟨fτ, ql, i, Q, I, h32, hp⟩ hlt
    have Sτ := fτ.stat S g.sub hH hlo
    have hilt : i < ql.length := by
      rw [h32, Q.cnt] at hlt; exact_mod_cast hlt
    obtain ⟨v, hv⟩ : ∃ v, v = ql[i]'hilt := ⟨_, rfl⟩
    have hvq : v ∈ ql := hv ▸ List.getElem_mem hilt
    have hvT := Q.sub v hvq
    have hvn := g.sub v hvT
    have hin : i < n := lt_of_lt_of_le hilt (le_trans (nodup_len_le Q.nodup Q.sub) hTn)
    have hdv := g.dep_le v hvT
    have h14 := Sτ.cn.r14
    have h9 := Sτ.cn.r9
    have h10 := Sτ.cn.r10
    have h6 := Sτ.cn.r6
    have h3 := Sτ.cn.r3
    have eq : τ (H0 + 9 * n + i) = (v : ℤ) := by rw [Q.q i hilt, hv]
    have epar : τ (H0 + 4 * n + v) = (pr v : ℤ) := Q.par v hvq
    have edep : τ (H0 + 5 * n + v) = (dep v : ℤ) := Q.dp v hvq
    unfold bfsNode
    refine r_seq (r_addN (H0 + 9 * n) i h14 h32 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 9 * n + i) (v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, eq]) ?_)
    refine r_seq (r_addN (H0 + 4 * n) v (by simp (disch := omega) only [update_of_ne, h9])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 4 * n + v) (pr v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, epar]) ?_)
    refine r_seq (r_addN (H0 + 5 * n) v (by simp (disch := omega) only [update_of_ne, h10])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 5 * n + v) (dep v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, edep]) ?_)
    refine r_seq (r_addN (dep v) 1 (by simp (disch := omega) only [update_self])
      (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
    refine r_seq (r_addN (H0 + n) v (by simp (disch := omega) only [update_of_ne, h6])
      (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + n + v) (τ (H0 + n + v)) (update_self ..)
      (by simp (disch := omega) only [update_of_ne]) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update (update (update (update (update (update
        (update τ 34 ((H0 + 9 * n + i : ℕ) : ℤ)) 33 (v : ℤ)) 34 ((H0 + 4 * n + v : ℕ) : ℤ)) 35
        (pr v : ℤ)) 34 ((H0 + 5 * n + v : ℕ) : ℤ)) 36 (dep v : ℤ)) 36 ((dep v + 1 : ℕ) : ℤ)) 34
        ((H0 + n + v : ℕ) : ℤ)) 37 (τ (H0 + n + v)) := ⟨_, rfl⟩
    rw [← hτ1]
    have k1 : ∀ b, b < 33 ∨ 38 ≤ b → τ1 b = τ b := by
      intro b hb
      rw [hτ1]
      simp (disch := omega) only [update_of_ne]
    have f1 : BFrame n H0 T τ τ1 := fun b h1 _ _ => k1 b (by omega)
    have S1 := f1.stat Sτ g.sub hH hlo
    have Q1 : QMem n H0 j pr dep T ql τ1 :=
      Q.frame g.sub hTn hH (k1 31 (by omega)) (fun b hb => k1 b (by omega))
    have q33 : τ1 33 = (v : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q35 : τ1 35 = (pr v : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q36 : τ1 36 = ((dep v + 1 : ℕ) : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q37 : LList τ1 lo hi (τ1 37) (fl v) := by
      have : τ1 37 = τ1 (H0 + n + v) := by
        rw [k1 (H0 + n + v) (by omega), hτ1, update_self]
      rw [this]; exact S1.f v hvT
    -- the children of `v` are new
    have hvtake : v ∉ ql.take i := by
      have h := Q.nodup
      rw [← List.take_append_drop i ql, List.nodup_append] at h
      intro hm
      refine h.2.2 v hm v ?_ rfl
      rw [List.drop_eq_getElem_cons hilt, ← hv]; exact List.mem_cons_self
    have hfresh : ∀ w ∈ T, pr w = v + 1 → w ∉ ql := by
      intro w hwT hpw hwq
      rcases (I.mem w).1 hwq with e | ⟨u, hu, _, e⟩
      · rcases g.tree.pr_root with h0 | ⟨b, hb, h1⟩
        · rw [← e] at h0; omega
        · rw [← e] at h1
          have : b = v := by omega
          exact hb (this ▸ hvT)
      · have : u = v := by omega
        exact hvtake (this ▸ hu)
    refine r_seq (r_mono (bfsScan_spec M S1 hvT Q1 hvq hfresh q33 q35 q36 q37) ?_)
    rintro t2 σ2 ⟨ht2, Q2, f2, e32⟩
    replace e32 := e32 32 le_rfl (by omega)
    have S2 := f2.stat S1 g.sub hH hlo
    have q32 : σ2 32 = (i : ℤ) := by rw [e32, k1 32 (by omega)]; exact h32
    refine r_addN i 1 q32 S2.cn.r3 (by omega) ?_
    have f3 : BFrame n H0 T σ2 (update σ2 32 ((i + 1 : ℕ) : ℤ)) :=
      fun b h1 _ _ => update_of_ne (by omega) ..
    have htake : (ql ++ kids pr v (fl v)).take (i + 1) = ql.take i ++ [v] := by
      rw [List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem hilt, ← hv]
    refine ⟨∑ w ∈ T \ (ql.take i ++ [v]).toFinset, (25 * (fl w).length + 20),
      ⟨((fτ.trans f1).trans f2).trans f3, ql ++ kids pr v (fl v), i + 1,
        Q2.frame g.sub hTn hH (by rw [update_of_ne (by omega)])
          (fun b hb => update_of_ne (by omega) ..), ⟨?_, ?_⟩, update_self .., ?_⟩, ?_⟩
    · rw [List.length_append]; omega
    · intro w
      rw [htake, List.mem_append, I.mem w]
      have hk : w ∈ kids pr v (fl v) ↔ w ∈ T ∧ pr w = v + 1 := by
        unfold kids
        rw [List.mem_filter, M.fl_mem v hvT]
        constructor
        · rintro ⟨h | h, hne⟩
          · exact h
          · have : w + 1 ≠ pr v := by simpa using hne
            exact absurd h.symm this
        · rintro ⟨hwT, e⟩
          refine ⟨Or.inl ⟨hwT, e⟩, ?_⟩
          have d1 := g.tree.dep_step (show PStep pr T w v from ⟨e, hwT, hvT⟩)
          simp only [ne_eq, decide_eq_true_eq]
          intro h
          have d2 := g.tree.dep_step (show PStep pr T v w from ⟨h.symm, hvT, hwT⟩)
          omega
      rw [hk]
      constructor
      · rintro ((h | ⟨u, hu, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨u, List.mem_append_left _ hu, h⟩
        · exact Or.inr ⟨v, by simp, h⟩
      · rintro (h | ⟨u, hu, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_append.1 hu with hu | hu
          · exact Or.inl (Or.inr ⟨u, hu, h⟩)
          · rw [List.mem_singleton] at hu
            subst hu
            exact Or.inr h
    · rw [htake]
    · have e : T \ (ql.take i).toFinset = insert v (T \ (ql.take i ++ [v]).toFinset) := by
        ext w
        simp only [Finset.mem_insert, Finset.mem_sdiff, List.mem_toFinset, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hw : w = v
          · exact Or.inl hw
          · exact Or.inr ⟨h1, fun h => h.elim h2 hw⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hvT, hvtake⟩
          · exact ⟨h1, fun h => h2 (Or.inl h)⟩
      have hnot : v ∉ T \ (ql.take i ++ [v]).toFinset := by simp
      rw [e, Finset.sum_insert hnot] at hp
      omega
  · rintro t p τ ⟨fτ, ql, i, Q, I, h32, hp⟩ hnlt ht
    have hi : i = ql.length := by
      rw [h32, Q.cnt] at hnlt
      have : ¬ i < ql.length := by exact_mod_cast hnlt
      have := I.le
      omega
    refine ⟨by omega, fτ, ql, Q, ?_⟩
    refine Finset.Subset.antisymm (fun v hv => Q.sub v (List.mem_toFinset.1 hv)) ?_
    intro v hv
    rw [List.mem_toFinset]
    induction hd : dep v using Nat.strong_induction_on generalizing v with
    | _ d ih =>
      rw [I.mem]
      by_cases e : v = r
      · exact Or.inl e
      · obtain ⟨u, hu, e1, e2⟩ := g.tree.par v hv e
        refine Or.inr ⟨u, ?_, hv, e1⟩
        rw [hi, List.take_length]
        exact ih (dep u) (by omega) hu rfl

end
end MinDegST.Reg
end

theorem solution : type_of% @MinDegST.Reg.chk_bfs_spec := @MinDegST.Reg.chk_bfs_spec

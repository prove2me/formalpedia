-- Prove2me | Definitions.hex_ea.hex_85.Def_DetPermanentApprox_P_04_ramoptA
-- name    : DetPermanentApprox_P_04_ramoptA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:18:47.171123+00:00
-- url     : https://prove2.me/theorems/ea8508b6-1a46-4791-a868-f547dbac7d44
-- title:
--   Phase B on the real RAM, part 1: straight-line blocks, Hoare triples, floors, loops
-- statement:
--   Program-logic infrastructure for phase B: straight-line blocks, Hoare-style triples with cost bounds and frame conditions, floor/ceiling/$\lceil\log_2\rceil$/power-of-two programs, array loops, row folds, transposition and degree computation, each with explicit costs and written-value sets.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_a8.hex_3b.Def_DetPermanentApprox_RAM_Macros

-- ===== Sol_RAMOPT_base =====
section

/-!
RAMOPT base: straight-line automation (`ops`, `runOps`, `OpsOK`) for invariants of the form
`RegBound okR okP`, and small structural lemmas.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

/-- Straight-line code. -/
def ops (l : List RAMInstr) : Stmt := seqs (l.map op)

/-- Effect of straight-line code. -/
noncomputable def runOps : List RAMInstr → St → St
  | [], σ => σ
  | i :: l, σ => runOps l (opEff i σ)

/-- The value written by a straight-line instruction is admissible (and divisions are legal);
`False` for control instructions. -/
def WOK (okR : ℝ → Prop) (okP : ℤ → Prop) : RAMInstr → St → Prop
  | .const _ c, _ => okR c
  | .add _ i j, s => okR (s.regs i + s.regs j)
  | .sub _ i j, s => okR (s.regs i - s.regs j)
  | .mul _ i j, s => okR (s.regs i * s.regs j)
  | .div _ i j, s => okR (s.regs i / s.regs j) ∧ s.regs j ≠ 0
  | .load _ _, _ => True
  | .store _ _, _ => True
  | .pset _ c, _ => okP c
  | .pcopy _ _, _ => True
  | .pinc q, s => okP (s.ptrs q + 1)
  | .pdec q, s => okP (s.ptrs q - 1)
  | _, _ => False

/-- Every instruction of straight-line code writes admissible values. -/
def OpsOK (okR : ℝ → Prop) (okP : ℤ → Prop) : List RAMInstr → St → Prop
  | [], _ => True
  | i :: l, σ => WOK okR okP i σ ∧ OpsOK okR okP l (opEff i σ)

@[simp] theorem runOps_nil (σ : St) : runOps [] σ = σ := rfl
@[simp] theorem runOps_cons (i : RAMInstr) (l : List RAMInstr) (σ : St) :
    runOps (i :: l) σ = runOps l (opEff i σ) := rfl
@[simp] theorem OpsOK_nil {okR okP} (σ : St) : OpsOK okR okP [] σ = True := rfl
@[simp] theorem OpsOK_cons {okR okP} (i : RAMInstr) (l : List RAMInstr) (σ : St) :
    OpsOK okR okP (i :: l) σ = (WOK okR okP i σ ∧ OpsOK okR okP l (opEff i σ)) := rfl

theorem WOK.straight {okR okP i σ} (h : WOK okR okP i σ) : IsStraight i := by
  cases i <;> simp_all [WOK, IsStraight]

theorem WOK.divOK {okR okP i σ} (h : WOK okR okP i σ) : DivOK i σ := by
  cases i <;> simp_all [WOK, DivOK]

theorem RegBound.op_eff {okR okP σ i} (hσ : RegBound okR okP σ) (h : WOK okR okP i σ) :
    RegBound okR okP (opEff i σ) := by
  cases i with
  | const d c => exact hσ.setReg h
  | add d a b => exact hσ.setReg h
  | sub d a b => exact hσ.setReg h
  | mul d a b => exact hσ.setReg h
  | div d a b => exact hσ.setReg h.1
  | load d q => exact hσ.setReg (hσ.2.1 _)
  | store q a => exact hσ.setMem (hσ.1 _)
  | pset q c => exact hσ.setPtr h
  | pcopy q q' => exact hσ.setPtr (hσ.2.2 _)
  | pinc q => exact hσ.setPtr h
  | pdec q => exact hσ.setPtr h
  | jle _ _ => exact h.elim
  | pjle _ _ _ => exact h.elim
  | accept => exact h.elim
  | reject => exact h.elim

theorem RegBound.run_ops {okR okP} (l : List RAMInstr) : ∀ {σ : St},
    RegBound okR okP σ → OpsOK okR okP l σ → RegBound okR okP (DetPermanentApprox.RAM.runOps l σ) := by
  induction l with
  | nil => intro σ hσ _; exact hσ
  | cons i l ih => intro σ hσ h; exact ih (hσ.op_eff h.1) h.2

theorem exec_ops {okR okP} : ∀ {l : List RAMInstr} {σ : St},
    RegBound okR okP σ → OpsOK okR okP l σ →
      Exec (RegBound okR okP) (ops l) σ (runOps l σ) l.length
  | [], _, hσ, _ => .skip hσ
  | i :: l, σ, hσ, ⟨h1, h2⟩ => by
    have e1 : Exec (RegBound okR okP) (.op i) σ (opEff i σ) 1 :=
      .op h1.straight hσ (hσ.op_eff h1) h1.divOK
    have e2 := exec_ops (hσ.op_eff h1) h2
    have : Exec (RegBound okR okP) (ops (i :: l)) σ (runOps l (opEff i σ)) (1 + l.length) :=
      Exec.seq e1 e2
    exact this.of_eq rfl (by simp; omega)

@[simp] theorem ops_len (l : List RAMInstr) : (ops l).len = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ops, seqs, Stmt.len] at ih ⊢; rw [ih]; omega

/-- Exec with an explicit target state and step count given by equations. -/
theorem exec_ops_eq {okR okP} {l : List RAMInstr} {σ σ' : St} {t : ℕ}
    (hσ : RegBound okR okP σ) (h : OpsOK okR okP l σ) (he : runOps l σ = σ')
    (ht : l.length = t) : Exec (RegBound okR okP) (ops l) σ σ' t :=
  he ▸ ht ▸ exec_ops hσ h

/-! ## Simp normal form of states -/

@[simp] theorem St.mk_regs (r : ℕ → ℝ) (p : ℕ → ℤ) (m : ℤ → ℝ) : (St.mk r p m).regs = r := rfl
@[simp] theorem St.mk_ptrs (r : ℕ → ℝ) (p : ℕ → ℤ) (m : ℤ → ℝ) : (St.mk r p m).ptrs = p := rfl
@[simp] theorem St.mk_mem (r : ℕ → ℝ) (p : ℕ → ℤ) (m : ℤ → ℝ) : (St.mk r p m).mem = m := rfl
@[simp] theorem St.eta' (σ : St) : St.mk σ.regs σ.ptrs σ.mem = σ := rfl

/-! ## Array layout (RAMPLAN): array `k`, element `i` at `-(2+k) - 64 i`. -/

/-- Address of element `i` of array `k`. -/
def addr (k : ℕ) (i : ℕ) : ℤ := -(2 + (k : ℤ)) - 64 * (i : ℤ)

/-- Address `a` belongs to array `k`. -/
def InArray (k : ℕ) (a : ℤ) : Prop := ∃ i : ℕ, a = addr k i

theorem addr_injective {k k' i i' : ℕ} (hk : k < 64) (hk' : k' < 64)
    (h : addr k i = addr k' i') : k = k' ∧ i = i' := by
  unfold addr at h; omega

theorem addr_ne_of_ne_k {k k' i i' : ℕ} (hk : k < 64) (hk' : k' < 64) (h : k ≠ k') :
    addr k i ≠ addr k' i' := fun e => h (addr_injective hk hk' e).1

theorem addr_ne_of_ne_i {k i i' : ℕ} (h : i ≠ i') : addr k i ≠ addr k i' := by
  unfold addr; omega

theorem addr_neg (k i : ℕ) : addr k i < -1 := by unfold addr; omega

theorem addr_succ (k i : ℕ) : addr k (i + 1) = addr k i - 64 := by unfold addr; push_cast; ring

/-- Move pointer `q` to the next element (64 decrements). -/
def pstep (q : ℕ) : Stmt := ops (List.replicate 64 (.pdec q))

theorem runOps_pdec_rep (q : ℕ) : ∀ (k : ℕ) (σ : St),
    runOps (List.replicate k (.pdec q)) σ = ⟨σ.regs, update σ.ptrs q (σ.ptrs q - k), σ.mem⟩
  | 0, σ => by simp
  | k + 1, σ => by
    rw [List.replicate_succ, runOps_cons, runOps_pdec_rep q k]
    simp only [opEff_pdec, update_self, update_idem]
    congr 2; push_cast; ring

theorem OpsOK_pdec_rep {okR okP} (q : ℕ) : ∀ (k : ℕ) (σ : St),
    (∀ j : ℕ, j ≤ k → okP (σ.ptrs q - j)) → OpsOK okR okP (List.replicate k (.pdec q)) σ
  | 0, _, _ => trivial
  | k + 1, σ, h => by
    rw [List.replicate_succ, OpsOK_cons]
    refine ⟨by simpa [WOK] using h 1 (by omega), OpsOK_pdec_rep q k _ fun j hj => ?_⟩
    simp only [opEff_pdec, update_self]
    have := h (j + 1) (by omega); push_cast at this; convert this using 1; ring

theorem pstep_spec {okR okP} {q : ℕ} {σ : St} (hσ : RegBound okR okP σ)
    (hP : ∀ j : ℕ, j ≤ 64 → okP (σ.ptrs q - j)) :
    Exec (RegBound okR okP) (pstep q) σ ⟨σ.regs, update σ.ptrs q (σ.ptrs q - 64), σ.mem⟩ 64 := by
  have := exec_ops (l := List.replicate 64 (.pdec q)) hσ (OpsOK_pdec_rep q 64 σ hP)
  rw [runOps_pdec_rep] at this
  exact this

end DetPermanentApprox.RAM

/-! ## Hoare triples with a constant cost bound -/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

/-- `{P} s {Q}` with at most `c` steps, invariant `G`. -/
def Triple (G : St → Prop) (s : Stmt) (P Q : St → Prop) (c : ℕ) : Prop :=
  ∀ σ, P σ → ∃ σ' t, Exec G s σ σ' t ∧ Q σ' ∧ t ≤ c

namespace Triple
variable {G : St → Prop}

theorem conseq {s P Q P' Q' c c'} (h : Triple G s P Q c) (hP : ∀ σ, P' σ → P σ)
    (hQ : ∀ σ, Q σ → Q' σ) (hc : c ≤ c') : Triple G s P' Q' c' := fun σ hσ => by
  obtain ⟨σ', t, e, hq, ht⟩ := h σ (hP σ hσ)
  exact ⟨σ', t, e, hQ σ' hq, ht.trans hc⟩

theorem seq {a b P Q R c₁ c₂} (h₁ : Triple G a P Q c₁) (h₂ : Triple G b Q R c₂) :
    Triple G (.seq a b) P R (c₁ + c₂) := fun σ hσ => by
  obtain ⟨σ₁, t₁, e₁, hq, ht₁⟩ := h₁ σ hσ
  obtain ⟨σ₂, t₂, e₂, hr, ht₂⟩ := h₂ σ₁ hq
  exact ⟨σ₂, t₁ + t₂, .seq e₁ e₂, hr, by omega⟩

theorem seqs_cons {a l P Q R c₁ c₂} (h₁ : Triple G a P Q c₁) (h₂ : Triple G (seqs l) Q R c₂) :
    Triple G (seqs (a :: l)) P R (c₁ + c₂) := seq h₁ h₂

theorem seqs_nil {P} (hG : ∀ σ, P σ → G σ) : Triple G (seqs []) P P 0 :=
  fun σ hσ => ⟨σ, 0, .skip (hG σ hσ), hσ, le_rfl⟩

theorem skip {P} (hG : ∀ σ, P σ → G σ) : Triple G .skip P P 0 :=
  fun σ hσ => ⟨σ, 0, .skip (hG σ hσ), hσ, le_rfl⟩

theorem ifle {r a b P Q c} (hT : Triple G a (fun σ => P σ ∧ σ.regs r ≤ 0) Q c)
    (hF : Triple G b (fun σ => P σ ∧ ¬ σ.regs r ≤ 0) Q c) :
    Triple G (.ifle r a b) P Q (c + 2) := fun σ hσ => by
  by_cases hc : σ.regs r ≤ 0
  · obtain ⟨σ', t, e, hq, ht⟩ := hT σ ⟨hσ, hc⟩
    exact ⟨σ', t + 1, .ifleT hc e, hq, by omega⟩
  · obtain ⟨σ', t, e, hq, ht⟩ := hF σ ⟨hσ, hc⟩
    exact ⟨σ', t + 2, .ifleF hc e, hq, by omega⟩

theorem ifple {q q' a b P Q c} (hT : Triple G a (fun σ => P σ ∧ σ.ptrs q ≤ σ.ptrs q') Q c)
    (hF : Triple G b (fun σ => P σ ∧ ¬ σ.ptrs q ≤ σ.ptrs q') Q c) :
    Triple G (.ifple q q' a b) P Q (c + 2) := fun σ hσ => by
  by_cases hc : σ.ptrs q ≤ σ.ptrs q'
  · obtain ⟨σ', t, e, hq, ht⟩ := hT σ ⟨hσ, hc⟩
    exact ⟨σ', t + 1, .ifpleT hc e, hq, by omega⟩
  · obtain ⟨σ', t, e, hq, ht⟩ := hF σ ⟨hσ, hc⟩
    exact ⟨σ', t + 2, .ifpleF hc e, hq, by omega⟩

/-- `while 0 < regs r` with an indexed invariant, exactly `N` iterations. -/
theorem whileGt {r body} (N c : ℕ) (I : ℕ → St → Prop)
    (hbody : ∀ i < N, Triple G body (fun σ => I i σ ∧ ¬ σ.regs r ≤ 0) (I (i + 1)) c)
    (hcont : ∀ i < N, ∀ σ, I i σ → ¬ σ.regs r ≤ 0)
    (hstop : ∀ σ, I N σ → σ.regs r ≤ 0 ∧ G σ) :
    Triple G (.whileGt r body) (I 0) (I N) (N * (c + 2) + 1) := fun σ hσ =>
  whileGt_count N c I (fun i hi x hx => ⟨hcont i hi x hx, hbody i hi x ⟨hx, hcont i hi x hx⟩⟩)
    hstop σ hσ

/-- `while ptrs q' < ptrs q` with an indexed invariant, exactly `N` iterations. -/
theorem whilePgt {q q' body} (N c : ℕ) (I : ℕ → St → Prop)
    (hbody : ∀ i < N, Triple G body (fun σ => I i σ ∧ ¬ σ.ptrs q ≤ σ.ptrs q') (I (i + 1)) c)
    (hcont : ∀ i < N, ∀ σ, I i σ → ¬ σ.ptrs q ≤ σ.ptrs q')
    (hstop : ∀ σ, I N σ → σ.ptrs q ≤ σ.ptrs q' ∧ G σ) :
    Triple G (.whilePgt q q' body) (I 0) (I N) (N * (c + 2) + 1) := fun σ hσ =>
  whilePgt_count N c I (fun i hi x hx => ⟨hcont i hi x hx, hbody i hi x ⟨hx, hcont i hi x hx⟩⟩)
    hstop σ hσ

/-- Straight-line code under `RegBound`. -/
theorem ops {okR okP} {l : List RAMInstr} {P Q : St → Prop}
    (h : ∀ σ, P σ → RegBound okR okP σ ∧ OpsOK okR okP l σ ∧ Q (runOps l σ)) :
    Triple (RegBound okR okP) (DetPermanentApprox.RAM.ops l) P Q l.length := fun σ hσ => by
  obtain ⟨h1, h2, h3⟩ := h σ hσ
  exact ⟨_, _, exec_ops h1 h2, h3, le_rfl⟩

theorem op {okR okP} {i : RAMInstr} {P Q : St → Prop}
    (h : ∀ σ, P σ → RegBound okR okP σ ∧ WOK okR okP i σ ∧ Q (opEff i σ)) :
    Triple (RegBound okR okP) (.op i) P Q 1 := fun σ hσ => by
  obtain ⟨h1, h2, h3⟩ := h σ hσ
  exact ⟨_, _, .op h2.straight h1 (h1.op_eff h2) h2.divOK, h3, le_rfl⟩

/-- Existential pre-condition (fix a witness). -/
theorem exists_pre {α : Type} {s : Stmt} {P : α → St → Prop} {Q : St → Prop} {c : ℕ}
    (h : ∀ a, Triple G s (P a) Q c) : Triple G s (fun σ => ∃ a, P a σ) Q c := fun σ ⟨a, ha⟩ =>
  h a σ ha

end Triple
end DetPermanentApprox.RAM

namespace DetPermanentApprox.RAM
namespace Triple
variable {G : St → Prop}

/-- Ghost-state rule: a specification proved for each fixed start state. -/
theorem ghost {s : Stmt} {P Q : St → Prop} {R : St → St → Prop} {c : ℕ}
    (h : ∀ σ0, P σ0 → Triple G s (· = σ0) (R σ0) c)
    (hQ : ∀ σ0 σ, P σ0 → R σ0 σ → Q σ) : Triple G s P Q c := fun σ hσ => by
  obtain ⟨σ', t, e, hr, ht⟩ := h σ hσ σ rfl
  exact ⟨σ', t, e, hQ σ σ' hσ hr, ht⟩

end Triple
end DetPermanentApprox.RAM

namespace DetPermanentApprox.RAM
open Function

/-- Frame: pointers and memory unchanged, registers outside `W` unchanged. -/
def Fr (σ0 σ : St) (W : ℕ → Prop) : Prop :=
  σ.ptrs = σ0.ptrs ∧ σ.mem = σ0.mem ∧ ∀ r, ¬ W r → σ.regs r = σ0.regs r

theorem Fr.refl (σ : St) (W : ℕ → Prop) : Fr σ σ W := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Fr.trans {σ0 σ1 σ2 : St} {W : ℕ → Prop} (h1 : Fr σ0 σ1 W) (h2 : Fr σ1 σ2 W) :
    Fr σ0 σ2 W :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2 r hr).trans (h1.2.2 r hr)⟩

theorem Fr.mono {σ0 σ : St} {W W' : ℕ → Prop} (h : Fr σ0 σ W) (hW : ∀ r, W r → W' r) :
    Fr σ0 σ W' := ⟨h.1, h.2.1, fun r hr => h.2.2 r (fun h' => hr (hW r h'))⟩

theorem Fr.setReg {σ0 x : St} {W : ℕ → Prop} {d : ℕ} {v : ℝ} (hf : Fr σ0 x W) (hd : W d) :
    Fr σ0 ⟨update x.regs d v, x.ptrs, x.mem⟩ W :=
  ⟨hf.1, hf.2.1, fun r hr => by
    have : r ≠ d := fun h => hr (h ▸ hd)
    simp [this, hf.2.2 r hr]⟩

theorem Fr.reg {σ0 x : St} {W : ℕ → Prop} (hf : Fr σ0 x W) {r : ℕ} (hr : ¬ W r) :
    x.regs r = σ0.regs r := hf.2.2 r hr

end DetPermanentApprox.RAM

namespace DetPermanentApprox.RAM

/-- Normalize register/memory reads through `update` chains produced by straight-line code;
side conditions `a ≠ a'` are discharged by `omega`. -/

example (σ : St) (b out : ℕ) (h : out < b ∨ b + 2 < out) (v w : ℝ) :
    (opEff (.const (b + 1) v) (opEff (.const out w) σ)).regs out = w ∧
    (opEff (.const (b + 1) v) (opEff (.const out w) σ)).regs (b + 1) = v := by
  simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]

end DetPermanentApprox.RAM

namespace DetPermanentApprox.RAM
open SmaleNinth Function

/-- Destination register of a register-writing instruction. -/
def RegWrite : RAMInstr → Option ℕ
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .div d _ _ | .load d _ => some d
  | _ => none

theorem Fr.op_eff {σ0 x : St} {W : ℕ → Prop} (hf : Fr σ0 x W) {i : RAMInstr} {d : ℕ}
    (hi : RegWrite i = some d) (hd : W d) : Fr σ0 (opEff i x) W := by
  cases i <;> simp only [RegWrite, Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;>
    exact hf.setReg hd

theorem Fr.run_ops {σ0 : St} {W : ℕ → Prop} (l : List RAMInstr)
    (hl : ∀ i ∈ l, ∃ d, RegWrite i = some d ∧ W d) : ∀ {x : St}, Fr σ0 x W →
    Fr σ0 (runOps l x) W := by
  induction l with
  | nil => intro x hf; exact hf
  | cons i l ih =>
    intro x hf
    obtain ⟨d, hd, hW⟩ := hl i List.mem_cons_self
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (hf.op_eff hd hW)

namespace Triple
/-- Call a sub-program specified with a ghost start state and a frame `W'`. -/
theorem call {G : St → Prop} {s : Stmt} {P Q post : St → Prop} {W' : ℕ → Prop} {c : ℕ}
    (hspec : ∀ σ1, P σ1 → Triple G s (· = σ1) (fun σ => G σ ∧ Fr σ1 σ W' ∧ post σ) c)
    (hQ : ∀ σ1 σ, P σ1 → Fr σ1 σ W' → G σ → post σ → Q σ) : Triple G s P Q c :=
  ghost hspec (fun σ1 σ h1 h2 => hQ σ1 σ h1 h2.2.1 h2.1 h2.2.2)
end Triple

end DetPermanentApprox.RAM

namespace DetPermanentApprox.RAM

/-- Listed registers hold the listed values. -/
def Live (x : St) : List (ℕ × ℝ) → Prop
  | [] => True
  | (r, v) :: l => x.regs r = v ∧ Live x l

@[simp] theorem Live_nil (x : St) : Live x [] = True := rfl
@[simp] theorem Live_cons (x : St) (r : ℕ) (v : ℝ) (l : List (ℕ × ℝ)) :
    Live x ((r, v) :: l) = (x.regs r = v ∧ Live x l) := rfl

theorem Live.of_fr {σ1 σ : St} {W : ℕ → Prop} : ∀ {l : List (ℕ × ℝ)}, Live σ1 l → Fr σ1 σ W →
    (∀ p ∈ l, ¬ W p.1) → Live σ l
  | [], _, _, _ => trivial
  | (r, v) :: l, ⟨h1, h2⟩, hf, hW =>
    ⟨(hf.reg (hW (r, v) List.mem_cons_self)).trans h1,
      Live.of_fr h2 hf (fun p hp => hW p (List.mem_cons_of_mem _ hp))⟩

theorem Live.get {x : St} : ∀ {l : List (ℕ × ℝ)}, Live x l → ∀ p ∈ l, ∀ r v, p = (r, v) →
    (∀ q ∈ l, q.1 = r → q.2 = v) → x.regs r = v
  | [], _, p, hp, _, _, _, _ => absurd hp List.not_mem_nil
  | (r', v') :: l, ⟨h1, h2⟩, p, hp, r, v, hpe, huniq => by
    by_cases hr : r' = r
    · subst hr; rw [h1]; exact huniq _ List.mem_cons_self rfl
    · rcases List.mem_cons.1 hp with h | h
      · subst h; simp at hpe; exact absurd hpe.1 hr
      · exact Live.get h2 p h r v hpe (fun q hq => huniq q (List.mem_cons_of_mem _ hq))

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_floor =====
section

/-!
RAMOPT: floor of a nonnegative real register by exponential + binary search.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

/-- `regs out := ⌊regs y⌋₊` (for `regs y ≥ 0`); scratch registers `b … b+4`. -/
def floorNat (y out b : ℕ) : Stmt :=
  seqs [ops [.const (b + 1) 1, .const (b + 2) (1 / 2), .const b 1, .const (b + 4) 1],
    whileGt (b + 4) (seq (op (.sub (b + 3) b y))
      (ifle (b + 3) (op (.add b b b)) (op (.const (b + 4) 0)))),
    ops [.const out 0, .sub (b + 4) b (b + 1)],
    whileGt (b + 4) (seq (ops [.mul b b (b + 2), .add (b + 3) out b, .sub (b + 3) (b + 3) y])
      (seq (ifle (b + 3) (op (.add out out b)) skip) (op (.sub (b + 4) b (b + 1)))))]

/-- Values written by `floorNat` on input `Y`. -/
def FloorVals (Y : ℝ) : Set ℝ :=
  {v | v = 1 / 2 ∨ ∃ a : ℕ, (a : ℝ) ≤ 2 * Y + 2 ∧ (v = a ∨ v = a - Y ∨ v = a - 1)}

theorem floorVals_nat {Y : ℝ} {a : ℕ} (h : (a : ℝ) ≤ 2 * Y + 2) : (a : ℝ) ∈ FloorVals Y :=
  Or.inr ⟨a, h, Or.inl rfl⟩
theorem floorVals_subY {Y : ℝ} {a : ℕ} (h : (a : ℝ) ≤ 2 * Y + 2) :
    (a : ℝ) - Y ∈ FloorVals Y := Or.inr ⟨a, h, Or.inr (Or.inl rfl)⟩
theorem floorVals_sub1 {Y : ℝ} {a : ℕ} (h : (a : ℝ) ≤ 2 * Y + 2) :
    (a : ℝ) - 1 ∈ FloorVals Y := Or.inr ⟨a, h, Or.inr (Or.inr rfl)⟩

theorem div_step (N e : ℕ) :
    (N / 2 ^ e) * 2 ^ e = (N / 2 ^ (e + 1)) * 2 ^ (e + 1) +
      (if (N / 2 ^ (e + 1)) * 2 ^ (e + 1) + 2 ^ e ≤ N then 2 ^ e else 0) := by
  set q := N / 2 ^ e with hq
  have h1 : N / 2 ^ (e + 1) = q / 2 := by
    rw [hq, Nat.div_div_eq_div_mul, pow_succ]
  have h2 : q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
  have hpos : 0 < 2 ^ e := by positivity
  have hle : q * 2 ^ e ≤ N := Nat.div_mul_le_self N (2 ^ e)
  have hlt : N < q * 2 ^ e + 2 ^ e := Nat.lt_div_mul_add hpos
  rw [h1, pow_succ]
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · rw [if_neg]
    · rw [h] at h2; nlinarith
    · rw [h] at h2; intro h3; nlinarith
  · rw [if_pos]
    · rw [h] at h2; nlinarith
    · rw [h] at h2; nlinarith

theorem floorNat_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {y out b : ℕ}
    (hyb : y < b ∨ b + 4 < y) (hob : out < b ∨ b + 4 < out) (hyo : y ≠ out)
    {Y : ℝ} (hY : 0 ≤ Y) (hR : ∀ v ∈ FloorVals Y, okR v) (σ0 : St)
    (hσ0 : RegBound okR okP σ0) (hy0 : σ0.regs y = Y) :
    Triple (RegBound okR okP) (floorNat y out b) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ Fr σ0 σ (fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 4)) ∧
        σ.regs out = (⌊Y⌋₊ : ℝ))
      (15 * Nat.size ⌊Y⌋₊ + 14) := by
  set N := ⌊Y⌋₊ with hN
  set k := N.size with hk
  set W : ℕ → Prop := fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 4) with hW
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le hY
  have hfl : ∀ a : ℕ, (a : ℝ) ≤ Y ↔ a ≤ N := fun a => (Nat.le_floor_iff hY).symm
  have hpk : 2 ^ k ≤ 2 * N + 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; omega
    · have : 2 ^ (k - 1) ≤ N := Nat.lt_size.1 (by omega)
      have e : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      omega
  have hNk : N < 2 ^ k := Nat.lt_size_self N
  have hpkR : ∀ i ≤ k, ((2 ^ i : ℕ) : ℝ) ≤ 2 * Y + 2 := fun i hi => by
    have h1 : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : ((2 ^ i : ℕ) : ℝ) ≤ 2 * N + 1 := by exact_mod_cast (show 2 ^ i ≤ 2 * N + 1 by omega)
    linarith
  have hR0 : okR 0 := by simpa using hR _ (floorVals_nat (a := 0) (by simp; linarith))
  have hR1 : okR 1 := by simpa using hR _ (floorVals_nat (a := 1) (by simp; linarith))
  have hRh : okR (1 / 2) := hR _ (Or.inl rfl)
  have hRh' : okR 2⁻¹ := by simpa using hRh
  have hy : ∀ i, i ≤ 4 → y ≠ b + i := fun i hi => by omega
  have hyb' : y ≠ b := by omega
  have ho : ∀ i, i ≤ 4 → out ≠ b + i := fun i hi => by omega
  have hob' : out ≠ b := by omega
  have hWy : ¬ W y := by simp only [hW]; omega
  have hWb : ∀ i, i ≤ 4 → W (b + i) := fun i hi => Or.inr ⟨by omega, by omega⟩
  have hWb0 : W b := Or.inr ⟨le_rfl, by omega⟩
  have hWo : W out := Or.inl rfl
  -- phase 1 invariant
  let I1 : ℕ → St → Prop := fun j x => RegBound okR okP x ∧ Fr σ0 x W ∧
    x.regs (b + 1) = 1 ∧ x.regs (b + 2) = 1 / 2 ∧ x.regs b = ((2 ^ (min j k) : ℕ) : ℝ) ∧
    x.regs (b + 4) = (if j ≤ k then 1 else 0)
  have hinit : Triple (RegBound okR okP)
      (ops [.const (b + 1) 1, .const (b + 2) (1 / 2), .const b 1, .const (b + 4) 1])
      (· = σ0) (I1 0) 4 := by
    refine Triple.ops fun σ hσ => ?_
    subst hσ
    have hok : OpsOK okR okP [.const (b + 1) 1, .const (b + 2) (1 / 2), .const b 1,
        .const (b + 4) 1] σ := by simp [OpsOK, WOK, hR1, hRh']
    refine ⟨hσ0, hok, RegBound.run_ops _ hσ0 hok, ?_, by simp [update_apply],
      by simp [update_apply], by simp [update_apply], by simp [update_apply]⟩
    simp only [runOps_cons, runOps_nil, opEff_const]
    exact ((((Fr.refl σ W).setReg (hWb 1 (by omega))).setReg (hWb 2 (by omega))).setReg
      hWb0).setReg (hWb 4 le_rfl)
  -- phase 1 body pieces
  have hb1 : ∀ i ≤ k, Triple (RegBound okR okP) (op (.sub (b + 3) b y))
      (fun x => I1 i x ∧ ¬ x.regs (b + 4) ≤ 0)
      (fun x => I1 i x ∧ x.regs (b + 3) = ((2 ^ i : ℕ) : ℝ) - Y) 1 := by
    intro i hik
    refine Triple.op fun x hx => ?_
    obtain ⟨⟨hb, hf, h1, h2, h3, h4⟩, _⟩ := hx
    have hyx : x.regs y = Y := by rw [hf.reg hWy, hy0]
    have hv : x.regs b - x.regs y = ((2 ^ i : ℕ) : ℝ) - Y := by
      rw [h3, hyx, min_eq_left hik]
    have hw : WOK okR okP (.sub (b + 3) b y) x := by
      simp only [WOK]; rw [hv]; exact hR _ (floorVals_subY (hpkR i hik))
    refine ⟨hb, hw, ⟨hb.op_eff hw, hf.setReg (hWb 3 (by omega)), ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [update_apply, h1, h2, h3, h4, hv, hyx, min_eq_left hik]
  have hbT : ∀ i ≤ k, Triple (RegBound okR okP) (op (.add b b b))
      (fun x => (I1 i x ∧ x.regs (b + 3) = ((2 ^ i : ℕ) : ℝ) - Y) ∧ x.regs (b + 3) ≤ 0)
      (I1 (i + 1)) 1 := by
    intro i hik
    refine Triple.op fun x hx => ?_
    obtain ⟨⟨⟨hb, hf, h1, h2, h3, h4⟩, h5⟩, hc⟩ := hx
    have hlt : i < k := by
      by_contra hcon
      have hik' : i = k := by omega
      rw [h5, hik'] at hc
      have h6 : (N : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hNk
      have h7 := Nat.lt_floor_add_one Y
      linarith
    have hv : x.regs b + x.regs b = ((2 ^ (i + 1) : ℕ) : ℝ) := by
      rw [h3, min_eq_left hik]; push_cast; ring
    have hw : WOK okR okP (.add b b b) x := by
      simp only [WOK]; rw [hv]; exact hR _ (floorVals_nat (hpkR (i + 1) hlt))
    refine ⟨hb, hw, hb.op_eff hw, hf.setReg hWb0, ?_, ?_, ?_, ?_⟩
    · simp [update_apply, h1]
    · simp [update_apply, h2]
    · simp only [opEff_add, update_self]; rw [hv, min_eq_left (by omega)]
    · simp [update_apply, h4, hik, show i + 1 ≤ k by omega]
  have hbF : ∀ i ≤ k, Triple (RegBound okR okP) (op (.const (b + 4) 0))
      (fun x => (I1 i x ∧ x.regs (b + 3) = ((2 ^ i : ℕ) : ℝ) - Y) ∧ ¬ x.regs (b + 3) ≤ 0)
      (I1 (i + 1)) 1 := by
    intro i hik
    refine Triple.op fun x hx => ?_
    obtain ⟨⟨⟨hb, hf, h1, h2, h3, h4⟩, h5⟩, hc⟩ := hx
    have hik' : i = k := by
      by_contra hcon
      have hlt : i < k := by omega
      have h6 : 2 ^ i ≤ N := Nat.lt_size.1 hlt
      have h7 : ((2 ^ i : ℕ) : ℝ) ≤ Y := (hfl _).2 h6
      rw [h5] at hc; exact hc (by linarith)
    have hw : WOK okR okP (.const (b + 4) 0) x := hR0
    refine ⟨hb, hw, hb.op_eff hw, hf.setReg (hWb 4 le_rfl), ?_, ?_, ?_, ?_⟩
    · simp [update_apply, h1]
    · simp [update_apply, h2]
    · simp [update_apply, h3, hik']
    · simp [hik']
  have hphase1 : Triple (RegBound okR okP) (whileGt (b + 4) (seq (op (.sub (b + 3) b y))
      (ifle (b + 3) (op (.add b b b)) (op (.const (b + 4) 0))))) (I1 0) (I1 (k + 1))
      ((k + 1) * (4 + 2) + 1) := by
    refine Triple.whileGt (k + 1) 4 I1 (fun i hi => ?_) (fun i hi x hx => ?_) (fun x hx => ?_)
    · have hik : i ≤ k := by omega
      exact (Triple.seq (hb1 i hik) (Triple.ifle (hbT i hik) (hbF i hik))).conseq
        (fun _ h => h) (fun _ h => h) (by omega)
    · obtain ⟨-, -, -, -, -, h4⟩ := hx
      rw [h4, if_pos (by omega)]; norm_num
    · obtain ⟨hb, -, -, -, -, h4⟩ := hx
      exact ⟨by rw [h4, if_neg (by omega)], hb⟩
  -- phase 2
  let I2 : ℕ → St → Prop := fun j x => RegBound okR okP x ∧ Fr σ0 x W ∧
    x.regs (b + 1) = 1 ∧ x.regs (b + 2) = 1 / 2 ∧ x.regs b = ((2 ^ (k - j) : ℕ) : ℝ) ∧
    x.regs out = (((N / 2 ^ (k - j)) * 2 ^ (k - j) : ℕ) : ℝ) ∧
    x.regs (b + 4) = ((2 ^ (k - j) : ℕ) : ℝ) - 1
  have e1 : out ≠ b + 1 := ho 1 (by omega)
  have e2 : out ≠ b + 2 := ho 2 (by omega)
  have e3 : out ≠ b + 3 := ho 3 (by omega)
  have e4 : out ≠ b + 4 := ho 4 (by omega)
  have hmid : Triple (RegBound okR okP) (ops [.const out 0, .sub (b + 4) b (b + 1)])
      (I1 (k + 1)) (I2 0) 2 := by
    refine Triple.ops fun x hx => ?_
    obtain ⟨hb, hf, h1, h2, h3, h4⟩ := hx
    have h3' : x.regs b = ((2 ^ k : ℕ) : ℝ) := by rw [h3, min_eq_right (by omega)]
    have hok : OpsOK okR okP [.const out 0, .sub (b + 4) b (b + 1)] x := by
      simp only [OpsOK, WOK, opEff_const]
      refine ⟨hR0, ?_, trivial⟩
      simp only [update_apply, Ne.symm hob', Ne.symm e1, if_false, h1, h3']
      exact hR _ (floorVals_sub1 (hpkR k le_rfl))
    refine ⟨hb, hok, RegBound.run_ops _ hb hok, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [runOps_cons, runOps_nil, opEff_const, opEff_sub]
      exact (hf.setReg hWo).setReg (hWb 4 le_rfl)
    · simp [update_apply, Ne.symm e1, h1]
    · simp [update_apply, Ne.symm e2, h2]
    · simp [update_apply, Ne.symm hob', h3']
    · simp [update_apply, e4, Nat.div_eq_of_lt hNk]
    · simp [update_apply, Ne.symm hob', Ne.symm e1, h3', h1]
  have hphase2 : Triple (RegBound okR okP)
      (whileGt (b + 4) (seq (ops [.mul b b (b + 2), .add (b + 3) out b, .sub (b + 3) (b + 3) y])
        (seq (ifle (b + 3) (op (.add out out b)) skip) (op (.sub (b + 4) b (b + 1))))))
      (I2 0) (I2 k) (k * (7 + 2) + 1) := by
    refine Triple.whileGt k 7 I2 (fun i hi => ?_) (fun i hi x hx => ?_) (fun x hx => ?_)
    · set e := k - (i + 1) with he
      have hke : k - i = e + 1 := by omega
      have he1 : ((2 ^ (e + 1) : ℕ) : ℝ) * (1 / 2) = ((2 ^ e : ℕ) : ℝ) := by
        push_cast; rw [pow_succ]; ring
      set o := N / 2 ^ (e + 1) * 2 ^ (e + 1) with ho'
      have hoN : o ≤ N := Nat.div_mul_le_self _ _
      have h2ek : 2 ^ e ≤ N := by
        have h8 : 2 ^ (k - 1) ≤ N := Nat.lt_size.1 (by omega)
        exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h8
      have hos : ((o + 2 ^ e : ℕ) : ℝ) ≤ 2 * Y + 2 := by
        have h8 : o + 2 ^ e ≤ 2 * N := by omega
        have h9 : ((o + 2 ^ e : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast h8
        linarith
      have hstep := div_step N e
      let Q1 : St → Prop := fun x => RegBound okR okP x ∧ Fr σ0 x W ∧
        x.regs (b + 1) = 1 ∧ x.regs (b + 2) = 1 / 2 ∧ x.regs b = ((2 ^ e : ℕ) : ℝ) ∧
        x.regs out = (o : ℝ) ∧ x.regs (b + 3) = ((o + 2 ^ e : ℕ) : ℝ) - Y
      let Q2 : St → Prop := fun x => RegBound okR okP x ∧ Fr σ0 x W ∧
        x.regs (b + 1) = 1 ∧ x.regs (b + 2) = 1 / 2 ∧ x.regs b = ((2 ^ e : ℕ) : ℝ) ∧
        x.regs out = ((N / 2 ^ e * 2 ^ e : ℕ) : ℝ)
      have hA : Triple (RegBound okR okP)
          (ops [.mul b b (b + 2), .add (b + 3) out b, .sub (b + 3) (b + 3) y])
          (fun x => I2 i x ∧ ¬ x.regs (b + 4) ≤ 0) Q1 3 := by
        refine Triple.ops fun x hx => ?_
        obtain ⟨⟨hb, hf, h1, h2, h3, h4, h5⟩, _⟩ := hx
        have hyx : x.regs y = Y := by rw [hf.reg hWy, hy0]
        rw [hke] at h3 h4
        rw [← ho'] at h4
        have hm : x.regs b * x.regs (b + 2) = ((2 ^ e : ℕ) : ℝ) := by rw [h3, h2, he1]
        have hok : OpsOK okR okP [.mul b b (b + 2), .add (b + 3) out b,
            .sub (b + 3) (b + 3) y] x := by
          simp only [OpsOK, WOK, opEff_mul, opEff_add, St.mk_regs, update_self]
          refine ⟨?_, ?_, ?_, trivial⟩
          · rw [hm]; exact hR _ (floorVals_nat (hpkR e (by omega)))
          · simp only [update_apply, hob', if_false, if_true, h4, hm]
            have := hR _ (floorVals_nat hos); push_cast at this ⊢; exact this
          · simp only [update_apply, hyb', hy 3 (by omega), if_false, if_true, hob', h4, hm, hyx]
            have := hR _ (floorVals_subY hos); push_cast at this ⊢; exact this
        refine ⟨hb, hok, RegBound.run_ops _ hb hok, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [runOps_cons, runOps_nil, opEff_mul, opEff_add, opEff_sub]
          exact ((hf.setReg hWb0).setReg (hWb 3 (by omega))).setReg (hWb 3 (by omega))
        · simp [update_apply, h1]
        · simp [update_apply, h2]
        · simp only [runOps_cons, runOps_nil, opEff_mul, opEff_add, opEff_sub, St.mk_regs,
            update_apply]; simp [hm]
        · simp [update_apply, e3, hob', h4]
        · simp only [runOps_cons, runOps_nil, opEff_mul, opEff_add, opEff_sub, St.mk_regs,
            update_apply]
          simp [hob', hyb', hy 3 (by omega), h4, hm, hyx]
      have hT : Triple (RegBound okR okP) (op (.add out out b))
          (fun x => Q1 x ∧ x.regs (b + 3) ≤ 0) Q2 1 := by
        refine Triple.op fun x hx => ?_
        obtain ⟨⟨hb, hf, h1, h2, h3, h4, h5⟩, hc⟩ := hx
        have hc' : o + 2 ^ e ≤ N := (hfl (o + 2 ^ e)).1 (by rw [h5] at hc; linarith)
        have he' : N / 2 ^ e * 2 ^ e = o + 2 ^ e := by rw [hstep, if_pos hc']
        have hv : x.regs out + x.regs b = ((N / 2 ^ e * 2 ^ e : ℕ) : ℝ) := by
          rw [h4, h3, he']; push_cast; ring
        have hw : WOK okR okP (.add out out b) x := by
          simp only [WOK]; rw [hv, he']; exact hR _ (floorVals_nat hos)
        refine ⟨hb, hw, hb.op_eff hw, hf.setReg hWo, ?_, ?_, ?_, ?_⟩
        · simp [update_apply, Ne.symm e1, h1]
        · simp [update_apply, Ne.symm e2, h2]
        · simp [update_apply, Ne.symm hob', h3]
        · simp only [opEff_add, St.mk_regs, update_self]; exact hv
      have hF : Triple (RegBound okR okP) skip (fun x => Q1 x ∧ ¬ x.regs (b + 3) ≤ 0) Q2 1 := by
        refine (Triple.skip (fun x h => h.1.1)).conseq (fun _ h => h) (fun x hx => ?_) (by omega)
        obtain ⟨⟨hb, hf, h1, h2, h3, h4, h5⟩, hc⟩ := hx
        have hc' : ¬ o + 2 ^ e ≤ N := fun h' => hc (by
          rw [h5]; have h9 := (hfl _).2 h'; linarith)
        refine ⟨hb, hf, h1, h2, h3, ?_⟩
        rw [h4, hstep, if_neg hc', ho']; simp
      have hC : Triple (RegBound okR okP) (op (.sub (b + 4) b (b + 1))) Q2 (I2 (i + 1)) 1 := by
        refine Triple.op fun x hx => ?_
        obtain ⟨hb, hf, h1, h2, h3, h4⟩ := hx
        have hv : x.regs b - x.regs (b + 1) = ((2 ^ (k - (i + 1)) : ℕ) : ℝ) - 1 := by
          rw [h3, h1]
        have hw : WOK okR okP (.sub (b + 4) b (b + 1)) x := by
          simp only [WOK]; rw [hv]; exact hR _ (floorVals_sub1 (hpkR _ (by omega)))
        refine ⟨hb, hw, hb.op_eff hw, hf.setReg (hWb 4 le_rfl), ?_, ?_, ?_, ?_, ?_⟩
        · simp [update_apply, h1]
        · simp [update_apply, h2]
        · simp [update_apply, h3, ← he]
        · simp [update_apply, e4, h4, ← he]
        · simp only [opEff_sub, St.mk_regs, update_self]; exact hv
      exact (hA.seq ((Triple.ifle hT hF).seq hC)).conseq (fun _ h => h) (fun _ h => h)
        (by omega)
    · obtain ⟨-, -, -, -, -, -, h5⟩ := hx
      rw [h5]
      have h8 : 2 ≤ 2 ^ (k - i) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h9 : (2 : ℝ) ≤ ((2 ^ (k - i) : ℕ) : ℝ) := by exact_mod_cast h8
      linarith
    · obtain ⟨hb, -, -, -, -, -, h5⟩ := hx
      exact ⟨by rw [h5]; simp, hb⟩
  refine (((hinit.seqs_cons (hphase1.seqs_cons (hmid.seqs_cons (hphase2.seqs_cons
    (Triple.seqs_nil (P := I2 k) fun x h => h.1)))))).conseq (fun _ h => h) ?_ ?_)
  · rintro x ⟨hb, hf, -, -, -, h4, -⟩
    refine ⟨hb, hf, ?_⟩
    rw [h4]; simp
  · nlinarith

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_macros =====
section

/-!
RAMOPT macros: `clogProg` (Nat.clog 2), `pow2Prog` (2^K), `ceilNat`, `floorInt`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

/-! ## clog -/

/-- `regs out := Nat.clog 2 N` for `regs Nr = N ∈ ℕ`; scratch `b, b+1, b+2`. -/
def clogProg (Nr out b : ℕ) : Stmt :=
  seq (ops [.const out 0, .const b 1, .const (b + 1) 1, .sub (b + 2) Nr b])
    (whileGt (b + 2) (ops [.add b b b, .add out out (b + 1), .sub (b + 2) Nr b]))

def ClogVals (N : ℕ) : Set ℝ :=
  {v | ∃ j ≤ Nat.clog 2 N, v = ((2 ^ j : ℕ) : ℝ) ∨ v = (j : ℝ) ∨ v = (N : ℝ) - ((2 ^ j : ℕ) : ℝ)}

theorem clogProg_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {Nr out b : ℕ}
    (hNb : Nr < b ∨ b + 2 < Nr) (hob : out < b ∨ b + 2 < out) (hNo : Nr ≠ out)
    {N : ℕ} (hR : ∀ v ∈ ClogVals N, okR v) (σ0 : St)
    (hσ0 : RegBound okR okP σ0) (hN0 : σ0.regs Nr = N) :
    Triple (RegBound okR okP) (clogProg Nr out b) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ Fr σ0 σ (fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 2)) ∧
        σ.regs out = (Nat.clog 2 N : ℝ))
      (5 * Nat.clog 2 N + 5) := by
  set c := Nat.clog 2 N with hc
  set W : ℕ → Prop := fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 2) with hW
  have hWN : ¬ W Nr := by simp only [hW]; omega
  have hWb : ∀ i, i ≤ 2 → W (b + i) := fun i hi => Or.inr ⟨by omega, by omega⟩
  have hWb0 : W b := Or.inr ⟨le_rfl, by omega⟩
  have hWo : W out := Or.inl rfl
  have ho0 : out ≠ b := by omega
  have ho1 : out ≠ b + 1 := by omega
  have ho2 : out ≠ b + 2 := by omega
  have hN1 : Nr ≠ b := by omega
  have hN2 : Nr ≠ b + 2 := by omega
  have hRp : ∀ j ≤ c, okR ((2 ^ j : ℕ) : ℝ) := fun j hj => hR _ ⟨j, hj, Or.inl rfl⟩
  have hRj : ∀ j ≤ c, okR (j : ℝ) := fun j hj => hR _ ⟨j, hj, Or.inr (Or.inl rfl)⟩
  have hRd : ∀ j ≤ c, okR ((N : ℝ) - ((2 ^ j : ℕ) : ℝ)) := fun j hj =>
    hR _ ⟨j, hj, Or.inr (Or.inr rfl)⟩
  let I : ℕ → St → Prop := fun j x => RegBound okR okP x ∧ Fr σ0 x W ∧
    x.regs b = ((2 ^ j : ℕ) : ℝ) ∧ x.regs out = (j : ℝ) ∧ x.regs (b + 1) = 1 ∧
    x.regs (b + 2) = (N : ℝ) - ((2 ^ j : ℕ) : ℝ)
  have hinit : Triple (RegBound okR okP)
      (ops [.const out 0, .const b 1, .const (b + 1) 1, .sub (b + 2) Nr b]) (· = σ0) (I 0) 4 := by
    refine Triple.ops fun σ hσ => ?_
    subst hσ
    have hok : OpsOK okR okP [.const out 0, .const b 1, .const (b + 1) 1, .sub (b + 2) Nr b] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hN0]
      exact ⟨by simpa using hRj 0 (Nat.zero_le _), by simpa using hRp 0 (Nat.zero_le _),
        by simpa using hRp 0 (Nat.zero_le _), by simpa using hRd 0 (Nat.zero_le _)⟩
    refine ⟨hσ0, hok, RegBound.run_ops _ hσ0 hok, ?_, ?_⟩
    · simp only [runOps_cons, runOps_nil, opEff_const, opEff_sub]
      exact (((Fr.refl σ W).setReg hWo).setReg hWb0).setReg (hWb 1 (by omega)) |>.setReg
        (hWb 2 le_rfl)
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hN0]; simp
  have hloop : Triple (RegBound okR okP)
      (whileGt (b + 2) (ops [.add b b b, .add out out (b + 1), .sub (b + 2) Nr b])) (I 0) (I c)
      (c * (3 + 2) + 1) := by
    refine Triple.whileGt c 3 I (fun i hi => ?_) (fun i hi x hx => ?_) (fun x hx => ?_)
    · refine Triple.ops fun x hx => ?_
      obtain ⟨⟨hb, hf, h1, h2, h3, h4⟩, _⟩ := hx
      have hNx : x.regs Nr = N := by rw [hf.reg hWN, hN0]
      have hv1 : ((2 ^ i : ℕ) : ℝ) + ((2 ^ i : ℕ) : ℝ) = ((2 ^ (i + 1) : ℕ) : ℝ) := by
        push_cast; ring
      have hv2 : (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      have hok : OpsOK okR okP [.add b b b, .add out out (b + 1), .sub (b + 2) Nr b] x := by
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1, h2, h3, hNx, hv1, hv2]
        exact ⟨hRp _ hi, hRj _ hi, hRd _ hi⟩
      refine ⟨hb, hok, RegBound.run_ops _ hb hok, ?_, ?_⟩
      · simp only [runOps_cons, runOps_nil, opEff_add, opEff_sub]
        exact ((hf.setReg hWb0).setReg hWo).setReg (hWb 2 le_rfl)
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1, h2, h3, hNx, hv1, hv2]
    · obtain ⟨-, -, -, -, -, h4⟩ := hx
      rw [h4]
      have h5 := Nat.pow_lt_of_lt_clog hi
      have h6 : ((2 ^ i : ℕ) : ℝ) < N := by exact_mod_cast h5
      linarith
    · obtain ⟨hb, -, -, -, -, h4⟩ := hx
      refine ⟨?_, hb⟩
      rw [h4]
      have h5 := Nat.le_pow_clog (by norm_num : 1 < 2) N
      have h6 : (N : ℝ) ≤ ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast h5
      linarith
  refine (hinit.seq hloop).conseq (fun _ h => h) ?_ (by omega)
  rintro x ⟨hb, hf, -, h2, -, -⟩
  exact ⟨hb, hf, h2⟩

/-! ## powers of two -/

/-- `regs out := 2 ^ K` for `regs Kr = K ∈ ℕ`; scratch `b, b+1`. -/
def pow2Prog (Kr out b : ℕ) : Stmt :=
  seq (ops [.const out 1, .const (b + 1) 1, .const b 0, .add b b Kr])
    (whileGt b (ops [.add out out out, .sub b b (b + 1)]))

def Pow2Vals (K : ℕ) : Set ℝ :=
  {v | ∃ j ≤ K, v = ((2 ^ j : ℕ) : ℝ) ∨ v = ((K - j : ℕ) : ℝ)}

theorem pow2Prog_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {Kr out b : ℕ}
    (hKb : Kr < b ∨ b + 1 < Kr) (hob : out < b ∨ b + 1 < out) (hKo : Kr ≠ out)
    {K : ℕ} (hR : ∀ v ∈ Pow2Vals K, okR v) (σ0 : St)
    (hσ0 : RegBound okR okP σ0) (hK0 : σ0.regs Kr = K) :
    Triple (RegBound okR okP) (pow2Prog Kr out b) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ Fr σ0 σ (fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 1)) ∧
        σ.regs out = ((2 ^ K : ℕ) : ℝ))
      (4 * K + 5) := by
  set W : ℕ → Prop := fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 1) with hW
  have hWK : ¬ W Kr := by simp only [hW]; omega
  have hWb1 : W (b + 1) := Or.inr ⟨by omega, le_rfl⟩
  have hWb0 : W b := Or.inr ⟨le_rfl, by omega⟩
  have hWo : W out := Or.inl rfl
  have ho0 : out ≠ b := by omega
  have ho1 : out ≠ b + 1 := by omega
  have hK1 : Kr ≠ b := by omega
  have hK2 : Kr ≠ b + 1 := by omega
  have hRp : ∀ j ≤ K, okR ((2 ^ j : ℕ) : ℝ) := fun j hj => hR _ ⟨j, hj, Or.inl rfl⟩
  have hRd : ∀ j ≤ K, okR ((K - j : ℕ) : ℝ) := fun j hj => hR _ ⟨j, hj, Or.inr rfl⟩
  let I : ℕ → St → Prop := fun j x => RegBound okR okP x ∧ Fr σ0 x W ∧
    x.regs out = ((2 ^ j : ℕ) : ℝ) ∧ x.regs b = ((K - j : ℕ) : ℝ) ∧ x.regs (b + 1) = 1
  have hinit : Triple (RegBound okR okP)
      (ops [.const out 1, .const (b + 1) 1, .const b 0, .add b b Kr]) (· = σ0) (I 0) 4 := by
    refine Triple.ops fun σ hσ => ?_
    subst hσ
    have hok : OpsOK okR okP [.const out 1, .const (b + 1) 1, .const b 0, .add b b Kr] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hK0]
      exact ⟨by simpa using hRp 0 (Nat.zero_le _), by simpa using hRp 0 (Nat.zero_le _),
        by simpa using hRd K le_rfl, by simpa using hRd 0 (Nat.zero_le _)⟩
    refine ⟨hσ0, hok, RegBound.run_ops _ hσ0 hok, ?_, ?_⟩
    · simp only [runOps_cons, runOps_nil, opEff_const, opEff_add]
      exact ((((Fr.refl σ W).setReg hWo).setReg hWb1).setReg hWb0).setReg hWb0
    · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hK0]; simp
  have hloop : Triple (RegBound okR okP)
      (whileGt b (ops [.add out out out, .sub b b (b + 1)])) (I 0) (I K) (K * (2 + 2) + 1) := by
    refine Triple.whileGt K 2 I (fun i hi => ?_) (fun i hi x hx => ?_) (fun x hx => ?_)
    · refine Triple.ops fun x hx => ?_
      obtain ⟨⟨hb, hf, h1, h2, h3⟩, _⟩ := hx
      have hv1 : ((2 ^ i : ℕ) : ℝ) + ((2 ^ i : ℕ) : ℝ) = ((2 ^ (i + 1) : ℕ) : ℝ) := by
        push_cast; ring
      have hv2 : ((K - i : ℕ) : ℝ) - 1 = ((K - (i + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hok : OpsOK okR okP [.add out out out, .sub b b (b + 1)] x := by
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1, h2, h3, hv1, hv2]
        exact ⟨hRp _ hi, hRd _ (by omega)⟩
      refine ⟨hb, hok, RegBound.run_ops _ hb hok, ?_, ?_⟩
      · simp only [runOps_cons, runOps_nil, opEff_add, opEff_sub]
        exact (hf.setReg hWo).setReg hWb0
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, h1, h2, h3, hv1, hv2]
    · obtain ⟨-, -, -, h2, -⟩ := hx
      rw [h2]; push Not; exact_mod_cast (show 0 < K - i by omega)
    · obtain ⟨hb, -, -, h2, -⟩ := hx
      exact ⟨by rw [h2]; simp, hb⟩
  refine (hinit.seq hloop).conseq (fun _ h => h) ?_ (by omega)
  rintro x ⟨hb, hf, h1, -, -⟩
  exact ⟨hb, hf, h1⟩

/-! ## ceiling -/

/-- `regs out := ⌈regs y⌉₊` for `regs y ≥ 0`; scratch `b … b+5`. -/
def ceilNat (y out b : ℕ) : Stmt :=
  seqs [floorNat y out b, op (.sub (b + 5) y out),
    ifle (b + 5) skip (ops [.const (b + 5) 1, .add out out (b + 5)])]

def CeilVals (Y : ℝ) : Set ℝ := FloorVals Y ∪ {Y - ⌊Y⌋₊, 1, ((⌊Y⌋₊ + 1 : ℕ) : ℝ)}

theorem ceil_eq_floor_add_one {Y : ℝ} (hY : 0 ≤ Y) (h : ¬ Y - ⌊Y⌋₊ ≤ 0) :
    ⌈Y⌉₊ = ⌊Y⌋₊ + 1 := by
  rw [Nat.ceil_eq_iff (by omega)]
  refine ⟨by simpa using lt_of_not_ge (fun h' => h (by linarith)), ?_⟩
  push_cast; linarith [Nat.lt_floor_add_one Y]

theorem ceil_eq_floor {Y : ℝ} (hY : 0 ≤ Y) (h : Y - ⌊Y⌋₊ ≤ 0) : ⌈Y⌉₊ = ⌊Y⌋₊ := by
  have : Y = ⌊Y⌋₊ := le_antisymm (by linarith) (Nat.floor_le hY)
  rw [this, Nat.ceil_natCast, Nat.floor_natCast]

theorem ceilNat_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {y out b : ℕ}
    (hyb : y < b ∨ b + 5 < y) (hob : out < b ∨ b + 5 < out) (hyo : y ≠ out)
    {Y : ℝ} (hY : 0 ≤ Y) (hR : ∀ v ∈ CeilVals Y, okR v) (σ0 : St)
    (hσ0 : RegBound okR okP σ0) (hy0 : σ0.regs y = Y) :
    Triple (RegBound okR okP) (ceilNat y out b) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ Fr σ0 σ (fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 5)) ∧
        σ.regs out = (⌈Y⌉₊ : ℝ))
      (15 * Nat.size ⌊Y⌋₊ + 20) := by
  set W : ℕ → Prop := fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 5) with hW
  have hWy : ¬ W y := by simp only [hW]; omega
  have hW5 : W (b + 5) := Or.inr ⟨by omega, le_rfl⟩
  have hWo : W out := Or.inl rfl
  have ho5 : out ≠ b + 5 := by omega
  have hy5 : y ≠ b + 5 := by omega
  have h1 := floorNat_spec (okR := okR) (okP := okP) (y := y) (out := out) (b := b)
    (by omega) (by omega) hyo hY (fun v hv => hR v (Or.inl hv)) σ0 hσ0 hy0
  let Q1 : St → Prop := fun x => RegBound okR okP x ∧ Fr σ0 x W ∧ x.regs out = (⌊Y⌋₊ : ℝ)
  let Q2 : St → Prop := fun x => Q1 x ∧ x.regs (b + 5) = Y - ⌊Y⌋₊
  have h1' := h1.conseq (Q' := Q1) (fun _ h => h)
    (fun x ⟨hb, hf, ho⟩ => ⟨hb, hf.mono (fun r hr => by simp only [hW]; omega), ho⟩) le_rfl
  have h2 : Triple (RegBound okR okP) (op (.sub (b + 5) y out)) Q1 Q2 1 := by
    refine Triple.op fun x ⟨hb, hf, ho⟩ => ?_
    have hyx : x.regs y = Y := by rw [hf.reg hWy, hy0]
    have hv : x.regs y - x.regs out = Y - ⌊Y⌋₊ := by rw [hyx, ho]
    have hw : WOK okR okP (.sub (b + 5) y out) x := by
      simp only [WOK]; rw [hv]; exact hR _ (Or.inr (Or.inl rfl))
    exact ⟨hb, hw, ⟨hb.op_eff hw, hf.setReg hW5, by simp [update_apply, ho5, ho]⟩,
      by simp [hv]⟩
  have hT : Triple (RegBound okR okP) skip (fun x => Q2 x ∧ x.regs (b + 5) ≤ 0)
      (fun σ => RegBound okR okP σ ∧ Fr σ0 σ W ∧ σ.regs out = (⌈Y⌉₊ : ℝ)) 3 := by
    refine (Triple.skip (fun x h => h.1.1.1)).conseq (fun _ h => h) (fun x ⟨⟨⟨hb, hf, ho⟩, h5⟩, hc⟩ =>
      ⟨hb, hf, ?_⟩) (by omega)
    rw [ho, ceil_eq_floor hY (by rw [h5] at hc; exact hc)]
  have hF : Triple (RegBound okR okP) (ops [.const (b + 5) 1, .add out out (b + 5)])
      (fun x => Q2 x ∧ ¬ x.regs (b + 5) ≤ 0)
      (fun σ => RegBound okR okP σ ∧ Fr σ0 σ W ∧ σ.regs out = (⌈Y⌉₊ : ℝ)) 3 := by
    refine (Triple.ops fun x ⟨⟨⟨hb, hf, ho⟩, h5⟩, hc⟩ => ?_).conseq (fun _ h => h) (fun _ h => h)
      (by simp)
    have hce := ceil_eq_floor_add_one hY (by rw [h5] at hc; exact hc)
    have hok : OpsOK okR okP [.const (b + 5) 1, .add out out (b + 5)] x := by
      simp only [OpsOK, WOK, opEff_const, St.mk_regs]
      refine ⟨hR _ (Or.inr (Or.inr (Or.inl rfl))), ?_, trivial⟩
      simp only [update_apply, ho5, if_false, if_true, ho]
      have := hR _ (Or.inr (Or.inr (Or.inr rfl)) : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ∈ CeilVals Y)
      push_cast at this; exact this
    refine ⟨hb, hok, RegBound.run_ops _ hb hok, ?_, ?_⟩
    · simp only [runOps_cons, runOps_nil, opEff_const, opEff_add]
      exact (hf.setReg hW5).setReg hWo
    · simp [update_apply, ho5, ho, hce]
  have := (h1'.seqs_cons (h2.seqs_cons ((Triple.ifle hT hF).seqs_cons
    (Triple.seqs_nil (P := fun σ => RegBound okR okP σ ∧ Fr σ0 σ W ∧ σ.regs out = (⌈Y⌉₊ : ℝ))
      fun x h => h.1))))
  exact this.conseq (fun _ h => h) (fun _ h => h) (by omega)

/-! ## integer floor -/

/-- `regs out := ⌊regs y⌋` (integer floor, any sign); scratch `b … b+7`. -/
def floorInt (y out b : ℕ) : Stmt :=
  seq (ops [.const (b + 6) 0, .sub (b + 6) (b + 6) y])
    (ifle (b + 6) (floorNat y out b)
      (seq (ceilNat (b + 6) (b + 7) b) (ops [.const out 0, .sub out out (b + 7)])))

def FloorIntVals (Y : ℝ) : Set ℝ :=
  {0, -Y, -((⌈-Y⌉₊ : ℕ) : ℝ)} ∪ FloorVals Y ∪ CeilVals (-Y)

theorem floor_eq_neg_ceil {Y : ℝ} (h : Y < 0) : ((⌊Y⌋ : ℤ) : ℝ) = -((⌈-Y⌉₊ : ℕ) : ℝ) := by
  have h1 : ((⌈-Y⌉₊ : ℕ) : ℤ) = ⌈-Y⌉ := Int.natCast_ceil_eq_ceil (by linarith)
  have h2 : ⌈-Y⌉ = -⌊Y⌋ := Int.ceil_neg
  have : (⌊Y⌋ : ℤ) = -((⌈-Y⌉₊ : ℕ) : ℤ) := by rw [h1, h2]; ring
  rw [this]; push_cast; ring

theorem floorInt_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {y out b : ℕ}
    (hyb : y < b ∨ b + 7 < y) (hob : out < b ∨ b + 7 < out) (hyo : y ≠ out)
    {Y : ℝ} (hR : ∀ v ∈ FloorIntVals Y, okR v) (σ0 : St)
    (hσ0 : RegBound okR okP σ0) (hy0 : σ0.regs y = Y) :
    Triple (RegBound okR okP) (floorInt y out b) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ Fr σ0 σ (fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 7)) ∧
        σ.regs out = ((⌊Y⌋ : ℤ) : ℝ))
      (15 * Nat.size ⌊|Y|⌋₊ + 30) := by
  set W : ℕ → Prop := fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 7) with hW
  have hWy : ¬ W y := by simp only [hW]; omega
  have hW6 : W (b + 6) := Or.inr ⟨by omega, by omega⟩
  have hW7 : W (b + 7) := Or.inr ⟨by omega, le_rfl⟩
  have hWo : W out := Or.inl rfl
  have hy6 : y ≠ b + 6 := by omega
  have ho6 : out ≠ b + 6 := by omega
  have ho7 : out ≠ b + 7 := by omega
  let P1 : St → Prop := fun x => RegBound okR okP x ∧ Fr σ0 x W ∧ x.regs (b + 6) = -Y
  let Q : St → Prop := fun σ => RegBound okR okP σ ∧ Fr σ0 σ W ∧ σ.regs out = ((⌊Y⌋ : ℤ) : ℝ)
  have h1 : Triple (RegBound okR okP) (ops [.const (b + 6) 0, .sub (b + 6) (b + 6) y])
      (· = σ0) P1 2 := by
    refine Triple.ops fun σ hσ => ?_
    subst hσ
    have hok : OpsOK okR okP [.const (b + 6) 0, .sub (b + 6) (b + 6) y] σ := by
      simp only [OpsOK, WOK, opEff_const, St.mk_regs]
      refine ⟨hR _ (Or.inl (Or.inl (Or.inl rfl))), ?_, trivial⟩
      simp only [update_apply, hy6, if_false, if_true, hy0, zero_sub]
      exact hR _ (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
    refine ⟨hσ0, hok, RegBound.run_ops _ hσ0 hok, ?_, ?_⟩
    · simp only [runOps_cons, runOps_nil, opEff_const, opEff_sub]
      exact ((Fr.refl σ W).setReg hW6).setReg hW6
    · simp [update_apply, hy6, hy0]
  have hT : Triple (RegBound okR okP) (floorNat y out b) (fun x => P1 x ∧ x.regs (b + 6) ≤ 0) Q
      (15 * Nat.size ⌊|Y|⌋₊ + 26) := by
    refine Triple.ghost (R := fun σ1 σ => RegBound okR okP σ ∧
        Fr σ1 σ (fun r => r = out ∨ (b ≤ r ∧ r ≤ b + 4)) ∧ σ.regs out = (⌊Y⌋₊ : ℝ))
      (fun σ1 ⟨⟨hb, hf, h6⟩, hc⟩ => ?_) (fun σ1 σ ⟨⟨hb, hf, h6⟩, hc⟩ ⟨hb', hf', ho⟩ => ?_)
    · have hY : 0 ≤ Y := by rw [h6] at hc; linarith
      have hyx : σ1.regs y = Y := by rw [hf.reg hWy, hy0]
      refine (floorNat_spec (okR := okR) (okP := okP) (by omega) (by omega) hyo hY
        (fun v hv => hR v (Or.inl (Or.inr hv))) σ1 hb hyx).conseq (fun _ h => h) (fun _ h => h) ?_
      rw [abs_of_nonneg hY]; omega
    · have hY : 0 ≤ Y := by rw [h6] at hc; linarith
      refine ⟨hb', hf.trans (hf'.mono fun r hr => by simp only [hW]; omega), ?_⟩
      rw [ho, ← Int.natCast_floor_eq_floor hY]; simp
  have hF : Triple (RegBound okR okP)
      (seq (ceilNat (b + 6) (b + 7) b) (ops [.const out 0, .sub out out (b + 7)]))
      (fun x => P1 x ∧ ¬ x.regs (b + 6) ≤ 0) Q (15 * Nat.size ⌊|Y|⌋₊ + 26) := by
    let Q1 : St → Prop := fun σ => RegBound okR okP σ ∧ Fr σ0 σ W ∧
      σ.regs (b + 7) = (⌈-Y⌉₊ : ℝ) ∧ Y < 0
    have hc1 : Triple (RegBound okR okP) (ceilNat (b + 6) (b + 7) b)
        (fun x => P1 x ∧ ¬ x.regs (b + 6) ≤ 0) Q1 (15 * Nat.size ⌊|Y|⌋₊ + 20) := by
      refine Triple.ghost (R := fun σ1 σ => RegBound okR okP σ ∧
          Fr σ1 σ (fun r => r = b + 7 ∨ (b ≤ r ∧ r ≤ b + 5)) ∧ σ.regs (b + 7) = (⌈-Y⌉₊ : ℝ))
        (fun σ1 ⟨⟨hb, hf, h6⟩, hc⟩ => ?_) (fun σ1 σ ⟨⟨hb, hf, h6⟩, hc⟩ ⟨hb', hf', ho⟩ => ?_)
      · have hY : 0 ≤ -Y := by rw [h6] at hc; linarith
        refine (ceilNat_spec (okR := okR) (okP := okP) (y := b + 6) (out := b + 7) (b := b)
          (by omega) (by omega) (by omega) hY (fun v hv => hR v (Or.inr hv)) σ1 hb h6).conseq
          (fun _ h => h) (fun _ h => h) ?_
        rw [abs_of_nonpos (by linarith)]
      · refine ⟨hb', hf.trans (hf'.mono fun r hr => by simp only [hW]; omega), ho, ?_⟩
        rw [h6] at hc; linarith
    have hc2 : Triple (RegBound okR okP) (ops [.const out 0, .sub out out (b + 7)]) Q1 Q 2 := by
      refine Triple.ops fun x ⟨hb, hf, h7, hY⟩ => ?_
      have hok : OpsOK okR okP [.const out 0, .sub out out (b + 7)] x := by
        simp only [OpsOK, WOK, opEff_const, St.mk_regs]
        refine ⟨hR _ (Or.inl (Or.inl (Or.inl rfl))), ?_, trivial⟩
        simp only [update_apply, ho7.symm, if_false, if_true, h7, zero_sub]
        exact hR _ (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
      refine ⟨hb, hok, RegBound.run_ops _ hb hok, ?_, ?_⟩
      · simp only [runOps_cons, runOps_nil, opEff_const, opEff_sub]
        exact (hf.setReg hWo).setReg hWo
      · simp [update_apply, ho7.symm, h7, floor_eq_neg_ceil hY]
    exact (hc1.seq hc2).conseq (fun _ h => h) (fun _ h => h) (by omega)
  exact (h1.seq (Triple.ifle hT hF)).conseq (fun _ h => h) (fun _ h => h) (by omega)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_loops =====
section

/-!
RAMOPT: generic array loops in the RAMPLAN layout.
- `stepAll ps`: advance every pointer of `ps` by one element (64 decrements each).
- `mapLoop`: for `z < N`: run `body` (computes a register `rv`), store it to the output array
  through pointer `pout`, advance all pointers of `ps`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

theorem runOps_append (l₁ l₂ : List RAMInstr) (σ : St) :
    runOps (l₁ ++ l₂) σ = runOps l₂ (runOps l₁ σ) := by
  induction l₁ generalizing σ with
  | nil => rfl
  | cons i l ih => exact ih _

theorem OpsOK_append {okR okP} (l₁ l₂ : List RAMInstr) (σ : St) :
    OpsOK okR okP (l₁ ++ l₂) σ ↔ OpsOK okR okP l₁ σ ∧ OpsOK okR okP l₂ (runOps l₁ σ) := by
  induction l₁ generalizing σ with
  | nil => simp
  | cons i l ih => simp only [List.cons_append, OpsOK_cons, ih, runOps_cons, and_assoc]

/-- Code advancing all pointers of `ps` by one array element. -/
def stepCode (ps : List ℕ) : List RAMInstr := ps.flatMap (fun q => List.replicate 64 (.pdec q))

def stepAll (ps : List ℕ) : Stmt := ops (stepCode ps)

theorem stepCode_length (ps : List ℕ) : (stepCode ps).length = 64 * ps.length := by
  induction ps with
  | nil => rfl
  | cons q l ih => simp [stepCode] at ih ⊢; omega

theorem runOps_stepCode (ps : List ℕ) (σ : St) :
    runOps (stepCode ps) σ = ⟨σ.regs, fun q => σ.ptrs q - 64 * (ps.count q : ℤ), σ.mem⟩ := by
  induction ps generalizing σ with
  | nil => simp [stepCode]
  | cons q l ih =>
    rw [stepCode, List.flatMap_cons, runOps_append, runOps_pdec_rep]
    rw [stepCode] at ih
    rw [ih]
    congr 1
    funext q'
    by_cases h : q' = q
    · subst h; simp [List.count_cons]; ring
    · simp [update_of_ne h, List.count_cons, Ne.symm h, h]

theorem OpsOK_stepCode {okR okP} (ps : List ℕ) (σ : St)
    (hP : ∀ q ∈ ps, ∀ j : ℕ, j ≤ 64 * ps.count q → okP (σ.ptrs q - j)) :
    OpsOK okR okP (stepCode ps) σ := by
  induction ps generalizing σ with
  | nil => trivial
  | cons q l ih =>
    rw [stepCode, List.flatMap_cons, OpsOK_append]
    refine ⟨OpsOK_pdec_rep q 64 σ fun j hj => hP q List.mem_cons_self j (by
      simp [List.count_cons]; omega), ?_⟩
    rw [runOps_pdec_rep]
    refine ih _ fun q' hq' j hj => ?_
    by_cases h : q' = q
    · subst h
      have := hP q' List.mem_cons_self (j + 64) (by simp [List.count_cons]; omega)
      simp only [update_self]
      convert this using 1; push_cast; ring
    · simp only [update_of_ne h]
      exact hP q' (List.mem_cons_of_mem _ hq') j (by simp [List.count_cons, h]; omega)

/-- Iterated stores into consecutive cells of array `k` starting at index `o`. -/
def updMany (m : ℤ → ℝ) (k o : ℕ) (f : ℕ → ℝ) : ℕ → ℤ → ℝ
  | 0 => m
  | z + 1 => update (updMany m k o f z) (addr k (o + z)) (f z)

theorem updMany_of_not {m : ℤ → ℝ} {k o : ℕ} {f : ℕ → ℝ} {z : ℕ} {a : ℤ}
    (h : ∀ z' < z, a ≠ addr k (o + z')) : updMany m k o f z a = m a := by
  induction z with
  | zero => rfl
  | succ z ih =>
    simp only [updMany]
    rw [update_of_ne (h z (by omega)), ih fun z' hz' => h z' (by omega)]

theorem updMany_addr {m : ℤ → ℝ} {k o : ℕ} {f : ℕ → ℝ} {z z' : ℕ} (hz : z' < z) :
    updMany m k o f z (addr k (o + z')) = f z' := by
  induction z with
  | zero => omega
  | succ z ih =>
    simp only [updMany]
    by_cases h : z' = z
    · subst h; simp
    · rw [update_of_ne (addr_ne_of_ne_i (by omega)), ih (by omega)]

theorem updMany_other_array {m : ℤ → ℝ} {k o : ℕ} {f : ℕ → ℝ} {z : ℕ} {k' i : ℕ}
    (hk : k < 64) (hk' : k' < 64) (hne : k' ≠ k) :
    updMany m k o f z (addr k' i) = m (addr k' i) :=
  updMany_of_not fun _ _ => addr_ne_of_ne_k hk' hk hne

theorem addr_add (k o z : ℕ) : addr k o - 64 * (z : ℤ) = addr k (o + z) := by
  unfold addr; push_cast; ring

/-- `for z < N` (pointer `cnt` from 0 to `ptrs hi`): `body`; store `regs rv` through `pout`;
advance all pointers of `ps`. -/
def mapLoop (cnt hi : ℕ) (ps : List ℕ) (pout rv : ℕ) (body : Stmt) : Stmt :=
  seq (op (.pset cnt 0)) (forUp cnt hi (seqs [body, op (.store pout rv), stepAll ps]))

/-- Invariant of `mapLoop` before iteration `z`. -/
def MapInv (okR : ℝ → Prop) (okP : ℤ → Prop) (σ0 : St) (cnt : ℕ) (ps : List ℕ)
    (kout o : ℕ) (f : ℕ → ℝ) (WB : ℕ → Prop) (z : ℕ) (x : St) : Prop :=
  RegBound okR okP x ∧ (∀ r, ¬ WB r → x.regs r = σ0.regs r) ∧ x.ptrs cnt = z ∧
    (∀ q ∈ ps, x.ptrs q = σ0.ptrs q - 64 * (z : ℤ)) ∧
    (∀ q, q ∉ ps → q ≠ cnt → x.ptrs q = σ0.ptrs q) ∧ x.mem = updMany σ0.mem kout o f z

theorem mapLoop_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {cnt hi pout rv : ℕ} {ps : List ℕ}
    {body : Stmt} {WB : ℕ → Prop} {kout o N cb : ℕ} {f : ℕ → ℝ} (σ0 : St)
    (hnd : ps.Nodup) (hout : pout ∈ ps) (hcnt : cnt ∉ ps) (hhi : hi ∉ ps) (hch : cnt ≠ hi)
    (hrv : WB rv) (hσ0 : RegBound okR okP σ0) (hN : σ0.ptrs hi = N)
    (hpo : σ0.ptrs pout = addr kout o)
    (hPc : ∀ j : ℕ, j ≤ N → okP j)
    (hPq : ∀ q ∈ ps, ∀ j : ℕ, j ≤ 64 * N → okP (σ0.ptrs q - j))
    (hbody : ∀ z < N, ∀ σ1, MapInv okR okP σ0 cnt ps kout o f WB z σ1 →
      Triple (RegBound okR okP) body (· = σ1)
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ WB ∧ σ.regs rv = f z) cb) :
    Triple (RegBound okR okP) (mapLoop cnt hi ps pout rv body) (· = σ0)
      (MapInv okR okP σ0 cnt ps kout o f WB N) (N * (cb + 64 * ps.length + 4) + 2) := by
  have hcount : ∀ q ∈ ps, ps.count q = 1 := fun q hq => List.count_eq_one_of_mem hnd hq
  have h0 : Triple (RegBound okR okP) (op (.pset cnt 0)) (· = σ0)
      (MapInv okR okP σ0 cnt ps kout o f WB 0) 1 := by
    refine Triple.op fun σ hσ => ?_
    subst hσ
    have hw : WOK okR okP (.pset cnt 0) σ := by simpa [WOK] using hPc 0 (Nat.zero_le _)
    refine ⟨hσ0, hw, hσ0.op_eff hw, fun r _ => rfl, by simp, fun q hq => ?_, fun q _ hq => ?_,
      rfl⟩
    · have : q ≠ cnt := fun h => hcnt (h ▸ hq)
      simp [update_of_ne this]
    · simp [update_of_ne hq]
  have hloop : Triple (RegBound okR okP)
      (whilePgt hi cnt (seq (seqs [body, op (.store pout rv), stepAll ps]) (op (.pinc cnt))))
      (MapInv okR okP σ0 cnt ps kout o f WB 0) (MapInv okR okP σ0 cnt ps kout o f WB N)
      (N * ((cb + 64 * ps.length + 2) + 2) + 1) := by
    refine Triple.whilePgt N (cb + 64 * ps.length + 2) _ (fun z hz => ?_) (fun z hz x hx => ?_)
      (fun x hx => ?_)
    · refine Triple.ghost (R := fun σ1 σ => MapInv okR okP σ0 cnt ps kout o f WB (z + 1) σ)
        (fun σ1 hσ1 => ?_) (fun _ _ _ h => h)
      obtain ⟨hI, -⟩ := hσ1
      obtain ⟨hb, hreg, hc, hps, hother, hmem⟩ := hI
      have hstore : Triple (RegBound okR okP) (op (.store pout rv))
          (fun σ => RegBound okR okP σ ∧ Fr σ1 σ WB ∧ σ.regs rv = f z)
          (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ WB r → σ.regs r = σ0.regs r) ∧
            σ.ptrs = σ1.ptrs ∧ σ.mem = updMany σ0.mem kout o f (z + 1)) 1 := by
        refine Triple.op fun σ ⟨hb', hf', hv⟩ => ?_
        refine ⟨hb', trivial, hb'.op_eff trivial, fun r hr => ?_, by simp [hf'.1], ?_⟩
        · simp only [opEff_store]; rw [hf'.reg hr, hreg r hr]
        · simp only [opEff_store, hf'.1, hf'.2.1, hmem, hv, updMany]
          congr 1
          rw [hps pout hout, hpo, addr_add]
      have hstep : Triple (RegBound okR okP) (stepAll ps)
          (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ WB r → σ.regs r = σ0.regs r) ∧
            σ.ptrs = σ1.ptrs ∧ σ.mem = updMany σ0.mem kout o f (z + 1))
          (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ WB r → σ.regs r = σ0.regs r) ∧
            σ.ptrs = (fun q => σ1.ptrs q - 64 * (ps.count q : ℤ)) ∧
            σ.mem = updMany σ0.mem kout o f (z + 1)) (64 * ps.length) := by
        rw [← stepCode_length]
        refine Triple.ops fun σ ⟨hb', hreg', hp', hm'⟩ => ?_
        have hok : OpsOK okR okP (stepCode ps) σ := OpsOK_stepCode ps σ fun q hq j hj => by
          rw [hp', hps q hq]
          have := hPq q hq (64 * z + j) (by rw [hcount q hq] at hj; nlinarith)
          convert this using 1; push_cast; ring
        refine ⟨hb', hok, RegBound.run_ops _ hb' hok, ?_⟩
        rw [runOps_stepCode]
        exact ⟨hreg', by simp [hp'], hm'⟩
      have hinc : Triple (RegBound okR okP) (op (.pinc cnt))
          (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ WB r → σ.regs r = σ0.regs r) ∧
            σ.ptrs = (fun q => σ1.ptrs q - 64 * (ps.count q : ℤ)) ∧
            σ.mem = updMany σ0.mem kout o f (z + 1))
          (MapInv okR okP σ0 cnt ps kout o f WB (z + 1)) 1 := by
        refine Triple.op fun σ ⟨hb', hreg', hp', hm'⟩ => ?_
        have hc' : σ.ptrs cnt = z := by
          rw [hp']; simp [List.count_eq_zero_of_not_mem hcnt, hc]
        have hw : WOK okR okP (.pinc cnt) σ := by
          simp only [WOK, hc']; exact_mod_cast hPc (z + 1) (by omega)
        refine ⟨hb', hw, hb'.op_eff hw, hreg', ?_, fun q hq => ?_, fun q hq hq' => ?_, hm'⟩
        · simp [hc']
        · have : q ≠ cnt := fun h => hcnt (h ▸ hq)
          simp only [opEff_pinc, St.mk_ptrs, update_of_ne this, hp', hps q hq, hcount q hq]
          push_cast; ring
        · simp only [opEff_pinc, St.mk_ptrs, update_of_ne hq', hp',
            List.count_eq_zero_of_not_mem hq, hother q hq hq']
          simp
      have hb1 := hbody z hz σ1 ⟨hb, hreg, hc, hps, hother, hmem⟩
      have := ((hb1.seqs_cons (hstore.seqs_cons (hstep.seqs_cons (Triple.seqs_nil
        (fun σ h => h.1))))).seq hinc)
      exact this.conseq (fun _ h => h) (fun _ h => h) (by omega)
    · obtain ⟨-, -, hc, -, hother, -⟩ := hx
      rw [hother hi hhi (Ne.symm hch), hN, hc]
      push Not; exact_mod_cast hz
    · refine ⟨?_, hx.1⟩
      obtain ⟨-, -, hc, -, hother, -⟩ := hx
      rw [hother hi hhi (Ne.symm hch), hN, hc]
  exact (h0.seq hloop).conseq (fun _ h => h) (fun _ h => h) (by nlinarith)

/-- General `for z < N` loop: pointer `cnt` from 0 to `ptrs hi = N`; `body`; then advance all
pointers of `ps` by one element. -/
def forLoop (cnt hi : ℕ) (ps : List ℕ) (body : Stmt) : Stmt :=
  seq (op (.pset cnt 0)) (forUp cnt hi (seq body (stepAll ps)))

/-- Loop pointers before iteration `z`. -/
def PtrAt (cnt hi : ℕ) (ps : List ℕ) (base : ℕ → ℤ) (N z : ℕ) (x : St) : Prop :=
  x.ptrs cnt = z ∧ x.ptrs hi = N ∧ ∀ q ∈ ps, x.ptrs q = base q - 64 * (z : ℤ)

/-- An invariant insensitive to the loop pointers. -/
def PtrInsens (okR : ℝ → Prop) (okP : ℤ → Prop) (cnt : ℕ) (ps : List ℕ) (Inv : St → Prop) :
    Prop :=
  ∀ x y : St, RegBound okR okP y → x.regs = y.regs → x.mem = y.mem → (∀ q, q ∉ ps → q ≠ cnt → x.ptrs q = y.ptrs q) →
    Inv x → Inv y

theorem forLoop_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {cnt hi : ℕ} {ps : List ℕ}
    {body : Stmt} {N cb : ℕ} {base : ℕ → ℤ} (Inv : ℕ → St → Prop)
    (hnd : ps.Nodup) (hcnt : cnt ∉ ps) (hhi : hi ∉ ps) (hch : cnt ≠ hi)
    (hins : ∀ z, PtrInsens okR okP cnt ps (Inv z)) (hRB : ∀ z x, Inv z x → RegBound okR okP x)
    (hPc : ∀ j : ℕ, j ≤ N → okP j)
    (hPq : ∀ q ∈ ps, ∀ j : ℕ, j ≤ 64 * N → okP (base q - j))
    (hbody : ∀ z < N, Triple (RegBound okR okP) body
      (fun x => Inv z x ∧ PtrAt cnt hi ps base N z x)
      (fun x => Inv (z + 1) x ∧ PtrAt cnt hi ps base N z x) cb) :
    Triple (RegBound okR okP) (forLoop cnt hi ps body)
      (fun x => Inv 0 x ∧ x.ptrs hi = N ∧ ∀ q ∈ ps, x.ptrs q = base q)
      (fun x => Inv N x ∧ PtrAt cnt hi ps base N N x) (N * (cb + 64 * ps.length + 3) + 2) := by
  have hcount : ∀ q ∈ ps, ps.count q = 1 := fun q hq => List.count_eq_one_of_mem hnd hq
  have h0 : Triple (RegBound okR okP) (op (.pset cnt 0))
      (fun x => Inv 0 x ∧ x.ptrs hi = N ∧ ∀ q ∈ ps, x.ptrs q = base q)
      (fun x => Inv 0 x ∧ PtrAt cnt hi ps base N 0 x) 1 := by
    refine Triple.op fun σ ⟨hI, hh, hq⟩ => ?_
    have hw : WOK okR okP (.pset cnt 0) σ := by simpa [WOK] using hPc 0 (Nat.zero_le _)
    refine ⟨hRB 0 σ hI, hw, ?_, ?_⟩
    · exact hins 0 σ _ ((hRB 0 σ hI).op_eff hw) rfl rfl (fun q _ hq' => by simp [update_of_ne hq']) hI
    · refine ⟨by simp, by simp [update_of_ne (Ne.symm hch), hh], fun q hq' => ?_⟩
      have : q ≠ cnt := fun h => hcnt (h ▸ hq')
      simp [update_of_ne this, hq q hq']
  have hloop : Triple (RegBound okR okP)
      (whilePgt hi cnt (seq (seq body (stepAll ps)) (op (.pinc cnt))))
      (fun x => Inv 0 x ∧ PtrAt cnt hi ps base N 0 x)
      (fun x => Inv N x ∧ PtrAt cnt hi ps base N N x)
      (N * ((cb + 64 * ps.length + 1) + 2) + 1) := by
    refine Triple.whilePgt N (cb + 64 * ps.length + 1)
      (fun z x => Inv z x ∧ PtrAt cnt hi ps base N z x) (fun z hz => ?_) (fun z hz x hx => ?_)
      (fun x hx => ?_)
    · have hb := (hbody z hz).conseq (P' := fun x => (Inv z x ∧ PtrAt cnt hi ps base N z x) ∧
        ¬ x.ptrs hi ≤ x.ptrs cnt) (fun _ h => h.1) (fun _ h => h) le_rfl
      have hstep : Triple (RegBound okR okP) (stepAll ps)
          (fun x => Inv (z + 1) x ∧ PtrAt cnt hi ps base N z x)
          (fun x => Inv (z + 1) x ∧ x.ptrs cnt = z ∧ x.ptrs hi = N ∧
            ∀ q ∈ ps, x.ptrs q = base q - 64 * ((z + 1 : ℕ) : ℤ)) (64 * ps.length) := by
        rw [← stepCode_length]
        refine Triple.ops fun σ ⟨hI, hc, hh, hq⟩ => ?_
        have hok : OpsOK okR okP (stepCode ps) σ := OpsOK_stepCode ps σ fun q hq' j hj => by
          rw [hq q hq']
          have := hPq q hq' (64 * z + j) (by rw [hcount q hq'] at hj; nlinarith)
          convert this using 1; push_cast; ring
        refine ⟨hRB _ σ hI, hok, ?_⟩
        have hRB' := RegBound.run_ops _ (hRB _ σ hI) hok
        rw [runOps_stepCode] at hRB' ⊢
        refine ⟨hins _ σ _ hRB' rfl rfl (fun q hq' _ => by simp [List.count_eq_zero_of_not_mem hq'])
          hI, by simp [List.count_eq_zero_of_not_mem hcnt, hc],
          by simp [List.count_eq_zero_of_not_mem hhi, hh], fun q hq' => ?_⟩
        simp only [hq q hq', hcount q hq']; push_cast; ring
      have hinc : Triple (RegBound okR okP) (op (.pinc cnt))
          (fun x => Inv (z + 1) x ∧ x.ptrs cnt = z ∧ x.ptrs hi = N ∧
            ∀ q ∈ ps, x.ptrs q = base q - 64 * ((z + 1 : ℕ) : ℤ))
          (fun x => Inv (z + 1) x ∧ PtrAt cnt hi ps base N (z + 1) x) 1 := by
        refine Triple.op fun σ ⟨hI, hc, hh, hq⟩ => ?_
        have hw : WOK okR okP (.pinc cnt) σ := by
          simp only [WOK, hc]; exact_mod_cast hPc (z + 1) (by omega)
        refine ⟨hRB _ σ hI, hw, hins _ σ _ ((hRB _ σ hI).op_eff hw) rfl rfl (fun q _ hq' => by simp [update_of_ne hq'])
          hI, by simp [hc], by simp [update_of_ne (Ne.symm hch), hh], fun q hq' => ?_⟩
        have : q ≠ cnt := fun h => hcnt (h ▸ hq')
        simp [update_of_ne this, hq q hq']
      exact ((hb.seq hstep).seq hinc).conseq (fun _ h => h) (fun _ h => h) (by omega)
    · obtain ⟨-, hc, hh, -⟩ := hx
      rw [hh, hc]; push Not; exact_mod_cast hz
    · obtain ⟨hI, hc, hh, -⟩ := hx
      exact ⟨by rw [hh, hc], hRB N x hI⟩
  exact (h0.seq hloop).conseq (fun _ h => h) (fun _ h => h) (by nlinarith)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_rowfold =====
section

/-!
RAMOPT: row fold. For a row-major `n × n` array `M` and vectors `A`, `B`:
`O[oo + i] := Σ_{j<n} (M[i n + j] · A[oa + i]) · B[ob + j]` for all `i < n`.
Pointers: 200 = n, 212 = M walk, 213 = A walk, 214 = O walk, 215 = start of B, 216 = B walk,
counters 210, 211. Registers 230–234.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

def rowFoldProg : Stmt :=
  forLoop 210 200 [213, 214] (seqs [ops [.load 230 213, .const 231 0, .pcopy 216 215],
    forLoop 211 200 [212, 216] (ops [.load 233 212, .mul 232 233 230, .load 234 216,
      .mul 232 232 234, .add 231 231 232]),
    op (.store 214 231)])

/-- Registers written by `rowFoldProg`. -/
def RowFoldRegs (r : ℕ) : Prop := 230 ≤ r ∧ r ≤ 234
/-- Pointers written by `rowFoldProg`. -/
def RowFoldPtrs (q : ℕ) : Prop := q = 210 ∨ q = 211 ∨ q = 212 ∨ q = 213 ∨ q = 214 ∨ q = 216

/-- Partial row sums. -/
def rowPart (m : ℕ → ℕ → ℝ) (av bv : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ j' ∈ Finset.range j, (m i j' * av i) * bv j'

set_option maxHeartbeats 1000000 in
theorem rowFold_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aM aA aB aO oa ob oo n PB : ℕ}
    (hM : aM < 64) (hA : aA < 64) (hB : aB < 64) (hO : aO < 64)
    (hOM : aO ≠ aM) (hOA : aO ≠ aA) (hOB : aO ≠ aB) (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hp200 : σ0.ptrs 200 = n) (hp212 : σ0.ptrs 212 = addr aM 0)
    (hp213 : σ0.ptrs 213 = addr aA oa) (hp214 : σ0.ptrs 214 = addr aO oo)
    (hp215 : σ0.ptrs 215 = addr aB ob)
    (hPB : 64 * (n * n + oa + ob + oo + 2 * n) + 70 ≤ PB)
    (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hR : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr aM (i * n + j)) * σ0.mem (addr aA (oa + i))) ∧
      okR (σ0.mem (addr aM (i * n + j)) * σ0.mem (addr aA (oa + i)) * σ0.mem (addr aB (ob + j))) ∧
      okR (rowPart (fun i j => σ0.mem (addr aM (i * n + j))) (fun i => σ0.mem (addr aA (oa + i)))
        (fun j => σ0.mem (addr aB (ob + j))) i (j + 1)))
    (hR0 : okR 0) :
    Triple (RegBound okR okP) rowFoldProg (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ RowFoldRegs r → σ.regs r = σ0.regs r) ∧
        (∀ q, ¬ RowFoldPtrs q → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany σ0.mem aO oo (fun i => rowPart (fun i j => σ0.mem (addr aM (i * n + j)))
          (fun i => σ0.mem (addr aA (oa + i))) (fun j => σ0.mem (addr aB (ob + j))) i n) n)
      (n * (n * (5 + 64 * 2 + 3) + 2 + 4 + 64 * 2 + 3) + 2) := by
  set m : ℕ → ℕ → ℝ := fun i j => σ0.mem (addr aM (i * n + j))
  set av : ℕ → ℝ := fun i => σ0.mem (addr aA (oa + i))
  set bv : ℕ → ℝ := fun j => σ0.mem (addr aB (ob + j))
  set f : ℕ → ℝ := fun i => rowPart m av bv i n
  obtain ⟨L, hL⟩ : ∃ L, L = n * n + oa + ob + oo + n := ⟨_, rfl⟩
  have hPa : ∀ (k i : ℕ) (j : ℕ), k < 64 → i ≤ L → j ≤ 64 * n →
      okP (addr k i - j) := fun k i j hk hi hj => by
    have hPB' : 64 * (L + n) + 70 ≤ PB := by rw [hL]; omega
    apply hP <;> unfold addr <;> omega
  -- outer invariant
  let OInv : ℕ → St → Prop := fun i x => RegBound okR okP x ∧
    (∀ r, ¬ RowFoldRegs r → x.regs r = σ0.regs r) ∧
    (∀ q, ¬ RowFoldPtrs q → x.ptrs q = σ0.ptrs q) ∧ x.ptrs 212 = addr aM (i * n) ∧
    x.mem = updMany σ0.mem aO oo f i
  have hOins : ∀ i, PtrInsens okR okP 210 [213, 214] (OInv i) := by
    intro i x y hy hr hm hp ⟨_, h1, h2, h3, h4⟩
    refine ⟨hy, fun r hr' => hr ▸ h1 r hr', fun q hq => ?_, ?_, hm ▸ h4⟩
    · by_cases hq' : q = 210 ∨ q = 213 ∨ q = 214
      · exact absurd (by simp [RowFoldPtrs]; omega) hq
      · rw [← hp q (by simp; omega) (by omega)]; exact h2 q hq
    · rw [← hp 212 (by simp) (by omega)]; exact h3
  have hmemM : ∀ i, ∀ x : St, x.mem = updMany σ0.mem aO oo f i → ∀ k, x.mem (addr aM k) =
      σ0.mem (addr aM k) := fun i x h k => by rw [h, updMany_other_array hO hM hOM.symm]
  have hmemA : ∀ i, ∀ x : St, x.mem = updMany σ0.mem aO oo f i → ∀ k, x.mem (addr aA k) =
      σ0.mem (addr aA k) := fun i x h k => by rw [h, updMany_other_array hO hA hOA.symm]
  have hmemB : ∀ i, ∀ x : St, x.mem = updMany σ0.mem aO oo f i → ∀ k, x.mem (addr aB k) =
      σ0.mem (addr aB k) := fun i x h k => by rw [h, updMany_other_array hO hB hOB.symm]
  have hbaseO : ∀ q ∈ [213, 214], ∀ j : ℕ, j ≤ 64 * n →
      okP ((fun q => if q = 213 then addr aA oa else addr aO oo) q - j) := by
    intro q hq j hj
    simp at hq
    rcases hq with rfl | rfl
    · simpa using hPa aA oa j hA (by rw [hL]; omega) hj
    · simpa using hPa aO oo j hO (by rw [hL]; omega) hj
  refine (forLoop_spec (N := n) (cb := n * (5 + 64 * 2 + 3) + 2 + 4) (base := fun q => if q = 213 then addr aA oa else addr aO oo) OInv
    (by simp) (by simp) (by simp) (by omega) hOins (fun _ _ h => h.1)
    (fun j hj => hP j (by omega) (by omega)) hbaseO (fun i hi => ?_)).conseq ?_ ?_ (by simp)
  · -- outer body
    refine Triple.ghost (R := fun σ1 σ => OInv (i + 1) σ ∧ PtrAt 210 200 [213, 214]
        (fun q => if q = 213 then addr aA oa else addr aO oo) n i σ) (fun σ1 hσ1 => ?_)
      (fun _ _ _ h => h)
    obtain ⟨⟨hb, hreg, hptr, h212, hmem⟩, hc, hh, hqs⟩ := hσ1
    have h213 : σ1.ptrs 213 = addr aA (oa + i) := by
      rw [hqs 213 (by simp)]; simp [addr_add]
    have h214 : σ1.ptrs 214 = addr aO (oo + i) := by
      rw [hqs 214 (by simp)]; simp [addr_add]
    have h215 : σ1.ptrs 215 = addr aB ob := by
      rw [hptr 215 (by simp [RowFoldPtrs])]; exact hp215
    have hav : σ1.mem (σ1.ptrs 213) = av i := by rw [h213, hmemA i σ1 hmem]
    -- the three initial instructions
    set y0 : St := ⟨update (update σ1.regs 230 (av i)) 231 0, update σ1.ptrs 216 (addr aB ob),
      σ1.mem⟩ with hy0
    have t0 : Triple (RegBound okR okP)
        (ops [.load 230 213, .const 231 0, .pcopy 216 215]) (· = σ1) (· = y0) 3 := by
      have := Triple.ops (okR := okR) (okP := okP) (l := [.load 230 213, .const 231 0,
        .pcopy 216 215]) (P := (· = σ1)) (Q := (· = y0)) fun σ hσ => by
        subst hσ
        have hok : OpsOK okR okP [.load 230 213, .const 231 0, .pcopy 216 215] σ := by
          simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hR0
        refine ⟨hb, hok, ?_⟩
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hav, h215]
        exact hy0.symm
      exact this
    have hy0b : RegBound okR okP y0 := by
      have h1 : RegBound okR okP ⟨update σ1.regs 230 (av i), σ1.ptrs, σ1.mem⟩ := by
        rw [← hav]; exact hb.setReg (hb.2.1 _)
      have h2 := h1.setReg (d := 231) hR0
      have h3 := h2.setPtr (q := 216) (z := addr aB ob) (by rw [← h215]; exact hb.2.2 _)
      exact h3
    -- inner loop
    let IInv : ℕ → St → Prop := fun j x => RegBound okR okP x ∧
      (∀ r, r ≠ 231 → r ≠ 232 → r ≠ 233 → r ≠ 234 → x.regs r = y0.regs r) ∧
      x.regs 231 = rowPart m av bv i j ∧
      (∀ q, q ≠ 211 → q ≠ 212 → q ≠ 216 → x.ptrs q = y0.ptrs q) ∧ x.mem = y0.mem
    let ibase : ℕ → ℤ := fun q => if q = 212 then addr aM (i * n) else addr aB ob
    have hIins : ∀ j, PtrInsens okR okP 211 [212, 216] (IInv j) := by
      intro j x y hy hr hm hp ⟨_, h1, h2, h3, h4⟩
      refine ⟨hy, fun r a b c d => hr ▸ h1 r a b c d, hr ▸ h2, fun q a b c => ?_, hm ▸ h4⟩
      rw [← hp q (by simp; omega) a]; exact h3 q a b c
    have hbaseI : ∀ q ∈ [212, 216], ∀ j : ℕ, j ≤ 64 * n → okP (ibase q - j) := by
      intro q hq j hj
      simp at hq
      rcases hq with rfl | rfl
      · simpa [ibase] using hPa aM (i * n) j hM (by rw [hL]; nlinarith) hj
      · simpa [ibase] using hPa aB ob j hB (by rw [hL]; omega) hj
    have tin : Triple (RegBound okR okP) (forLoop 211 200 [212, 216] (ops [.load 233 212,
        .mul 232 233 230, .load 234 216, .mul 232 232 234, .add 231 231 232]))
        (fun x => IInv 0 x ∧ x.ptrs 200 = n ∧ ∀ q ∈ [212, 216], x.ptrs q = ibase q)
        (fun x => IInv n x ∧ PtrAt 211 200 [212, 216] ibase n n x) (n * (5 + 64 * 2 + 3) + 2) := by
      refine (forLoop_spec (cb := 5) IInv (by simp) (by simp) (by simp) (by omega) hIins
        (fun _ _ h => h.1) (fun j hj => hP j (by omega) (by omega)) hbaseI (fun j hj => ?_)).conseq
        (fun _ h => h) (fun _ h => h) (by simp)
      refine Triple.ops fun x ⟨⟨hb', hr', h231, hp', hm'⟩, hc', hh', hq'⟩ => ?_
      have h212' : x.ptrs 212 = addr aM (i * n + j) := by
        rw [hq' 212 (by simp)]; simp [ibase, addr_add]
      have h216' : x.ptrs 216 = addr aB (ob + j) := by
        rw [hq' 216 (by simp)]; simp [ibase, addr_add]
      have hmv : x.mem (x.ptrs 212) = m i j := by
        rw [h212', hm', hy0]; simp only [St.mk_mem]; rw [hmemM i σ1 hmem]
      have hbv : x.mem (x.ptrs 216) = bv j := by
        rw [h216', hm', hy0]; simp only [St.mk_mem]; rw [hmemB i σ1 hmem]
      have h230 : x.regs 230 = av i := by rw [hr' 230 (by omega) (by omega) (by omega) (by omega)]; simp [hy0]
      have hsum : rowPart m av bv i j + m i j * av i * bv j = rowPart m av bv i (j + 1) := by
        simp [rowPart, Finset.sum_range_succ]
      obtain ⟨hR1, hR2, hR3⟩ := hR i hi j hj
      have hok : OpsOK okR okP [.load 233 212, .mul 232 233 230, .load 234 216, .mul 232 232 234,
          .add 231 231 232] x := by
        simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hmv, hbv, h230, h231, hsum]
        exact ⟨hR1, hR2, hR3⟩
      refine ⟨hb', hok, ⟨RegBound.run_ops _ hb' hok, fun r a b c d => ?_, ?_, fun q a b c => ?_, ?_⟩,
        ?_, ?_, ?_⟩
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hr' r a b c d
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hmv, hbv, h230, h231, hsum]
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hp' q a b c
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hm'
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hc'
      · simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hh'
      · intro q hq; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact hq' q hq
    have tst : Triple (RegBound okR okP) (op (.store 214 231))
        (fun x => IInv n x ∧ PtrAt 211 200 [212, 216] ibase n n x)
        (fun σ => OInv (i + 1) σ ∧ PtrAt 210 200 [213, 214]
          (fun q => if q = 213 then addr aA oa else addr aO oo) n i σ) 1 := by
      refine Triple.op fun x ⟨⟨hb', hr', h231, hp', hm'⟩, hc', hh', hq'⟩ => ?_
      refine ⟨hb', trivial, ⟨hb'.op_eff trivial, fun r hr => ?_, fun q hq => ?_, ?_, ?_⟩, ?_, ?_,
        fun q hq => ?_⟩
      · simp only [opEff_store, St.mk_regs]
        simp only [RowFoldRegs, not_and, not_le] at hr
        rw [hr' r (by omega) (by omega) (by omega) (by omega)]
        simp only [hy0, St.mk_regs]
        rw [update_of_ne (by omega), update_of_ne (by omega)]
        exact hreg r (by simp only [RowFoldRegs]; omega)
      · simp only [opEff_store, St.mk_ptrs]
        simp only [RowFoldPtrs, not_or] at hq
        rw [hp' q hq.2.1 hq.2.2.1 hq.2.2.2.2.2]
        simp only [hy0, St.mk_ptrs]
        rw [update_of_ne hq.2.2.2.2.2]
        exact hptr q (by simp only [RowFoldPtrs]; omega)
      · simp only [opEff_store, St.mk_ptrs]
        rw [hq' 212 (by simp)]; simp [ibase, addr_add]; ring_nf
      · simp only [opEff_store, St.mk_mem, hm', hy0, hmem, updMany]
        rw [hp' 214 (by omega) (by omega) (by omega), hy0]
        simp only [St.mk_ptrs]
        rw [update_of_ne (by omega), h214, h231]
      · simp only [opEff_store, St.mk_ptrs]
        rw [hp' 210 (by omega) (by omega) (by omega)]; simp [hy0, hc]
      · simp only [opEff_store, St.mk_ptrs]; rw [hh']
      · simp only [opEff_store, St.mk_ptrs]
        rw [hp' q (by simp at hq; omega) (by simp at hq; omega) (by simp at hq; omega)]
        simp only [hy0, St.mk_ptrs]
        rw [update_of_ne (by simp at hq; omega)]
        exact hqs q hq
    have tin' := tin.conseq (P' := (· = y0)) (fun x hx => by
      subst hx
      refine ⟨⟨hy0b, fun r _ _ _ _ => rfl, by simp [hy0, rowPart], fun q _ _ _ => rfl, rfl⟩, ?_,
        fun q hq => ?_⟩
      · simp only [hy0, St.mk_ptrs]; rw [update_of_ne (by omega), hptr 200 (by simp [RowFoldPtrs]),
          hp200]
      · simp at hq
        rcases hq with rfl | rfl
        · simp [hy0, ibase]; rw [h212]
        · simp [hy0, ibase]) (fun _ h => h) le_rfl
    exact ((t0.seqs_cons (tin'.seqs_cons (tst.seqs_cons (Triple.seqs_nil fun x h =>
      h.1.1))))).conseq (fun _ h => h) (fun _ h => h)
      (show _ ≤ n * (5 + 64 * 2 + 3) + 2 + 4 by ring_nf; omega)
  · intro x hx
    subst hx
    refine ⟨⟨hσ0, fun _ _ => rfl, fun _ _ => rfl, by simp [hp212], rfl⟩, hp200, fun q hq => ?_⟩
    simp at hq
    rcases hq with rfl | rfl
    · simp [hp213]
    · simp [hp214]
  · rintro x ⟨⟨hb, hr, hp, -, hm⟩, -⟩
    exact ⟨hb, hr, hp, hm⟩

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_transpose =====
section

/-!
RAMOPT: pointer advance by `ptrs hi` elements, and transposition of an `n × n` row-major array:
`T[j n + i] := M[i n + j]`. Pointers: 200 = n, 217 = row start in M (walks `M[j]`),
218 = walk of `T`, 219 = strided walk of `M`; counters 210, 211, 212. Register 235.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

/-- Advance pointer `q` by `ptrs hi` elements (counter `cnt`). -/
def advanceProg (q cnt hi : ℕ) : Stmt := forLoop cnt hi [q] skip

theorem advance_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {q cnt hi : ℕ} {N : ℕ}
    (hqc : q ≠ cnt) (hqh : q ≠ hi) (hch : cnt ≠ hi) (σ1 : St) (hσ1 : RegBound okR okP σ1)
    (hN : σ1.ptrs hi = N) (hPc : ∀ j : ℕ, j ≤ N → okP j)
    (hPq : ∀ j : ℕ, j ≤ 64 * N → okP (σ1.ptrs q - j)) :
    Triple (RegBound okR okP) (advanceProg q cnt hi) (· = σ1)
      (fun x => RegBound okR okP x ∧ x.regs = σ1.regs ∧ x.mem = σ1.mem ∧
        x.ptrs q = σ1.ptrs q - 64 * (N : ℤ) ∧ x.ptrs cnt = N ∧
        ∀ q', q' ≠ q → q' ≠ cnt → x.ptrs q' = σ1.ptrs q') (N * (0 + 64 * 1 + 3) + 2) := by
  let Inv : ℕ → St → Prop := fun _ x => RegBound okR okP x ∧ x.regs = σ1.regs ∧
    x.mem = σ1.mem ∧ ∀ q', q' ≠ q → q' ≠ cnt → x.ptrs q' = σ1.ptrs q'
  have := forLoop_spec (cnt := cnt) (hi := hi) (ps := [q]) (body := skip) (N := N) (cb := 0)
    (base := fun _ => σ1.ptrs q) Inv (by simp) (by simp; omega) (by simp; omega) hch
    (fun z x y hy hr hm hp ⟨_, h1, h2, h3⟩ => ⟨hy, hr ▸ h1, hm ▸ h2, fun q' a b => by
      rw [← hp q' (by simp; exact a) b]; exact h3 q' a b⟩)
    (fun _ _ h => h.1) hPc (fun q' hq' j hj => by simp at hq'; subst hq'; exact hPq j hj)
    (fun z _ => (Triple.skip fun x h => h.1.1).conseq (fun _ h => h) (fun _ h => h) le_rfl)
  refine (this.conseq (fun x hx => ?_) (fun x hx => ?_) (by simp))
  · subst hx; exact ⟨⟨hσ1, rfl, rfl, fun _ _ _ => rfl⟩, hN, by simp⟩
  · obtain ⟨⟨hb, hr, hm, hp⟩, hc, hh, hq⟩ := hx
    exact ⟨hb, hr, hm, by simpa using hq q (by simp), hc, hp⟩

/-- Transposition program. -/
def transProg : Stmt :=
  forLoop 210 200 [217] (seqs [op (.pcopy 219 217),
    forLoop 211 200 [218] (seqs [ops [.load 235 219, .store 218 235], advanceProg 219 212 200])])

/-- Value of the transpose at linear index `t`. -/
def transVal (m : ℤ → ℝ) (aM n : ℕ) (t : ℕ) : ℝ := m (addr aM ((t % n) * n + t / n))

theorem transVal_eq (m : ℤ → ℝ) (aM n i j : ℕ) (hi : i < n) :
    transVal m aM n (j * n + i) = m (addr aM (i * n + j)) := by
  have hn : 0 < n := by omega
  unfold transVal
  congr 2
  rw [Nat.add_comm (j * n) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, zero_add]

def TransPtrs (q : ℕ) : Prop := q = 210 ∨ q = 211 ∨ q = 212 ∨ q = 217 ∨ q = 218 ∨ q = 219

theorem trans_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aM aT n PB : ℕ}
    (hM : aM < 64) (hT : aT < 64) (hTM : aT ≠ aM) (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hp200 : σ0.ptrs 200 = n) (hp217 : σ0.ptrs 217 = addr aM 0)
    (hp218 : σ0.ptrs 218 = addr aT 0)
    (hPB : 64 * (n * n + 2 * n) + 70 ≤ PB)
    (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z) :
    Triple (RegBound okR okP) transProg (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, r ≠ 235 → σ.regs r = σ0.regs r) ∧
        (∀ q, ¬ TransPtrs q → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany σ0.mem aT 0 (transVal σ0.mem aM n) (n * n))
      (n * (n * ((2 + (n * 67 + 2)) + 64 + 3) + 2 + 1 + 64 + 3) + 2) := by
  set g := transVal σ0.mem aM n
  obtain ⟨L, hL⟩ : ∃ L, L = n * n + n := ⟨_, rfl⟩
  have hPa : ∀ (k i : ℕ) (j : ℕ), k < 64 → i ≤ L → j ≤ 64 * n → okP (addr k i - j) :=
    fun k i j hk hi hj => by
      have hPB' : 64 * (L + n) + 70 ≤ PB := by rw [hL]; omega
      apply hP <;> unfold addr <;> omega
  have hPn : ∀ j : ℕ, j ≤ n → okP j := fun j hj => hP j (by omega) (by omega)
  have hmemM : ∀ (t : ℕ) (x : St), x.mem = updMany σ0.mem aT 0 g t → ∀ k,
      x.mem (addr aM k) = σ0.mem (addr aM k) := fun t x h k => by
    rw [h, updMany_other_array hT hM hTM.symm]
  let OInv : ℕ → St → Prop := fun j x => RegBound okR okP x ∧
    (∀ r, r ≠ 235 → x.regs r = σ0.regs r) ∧ (∀ q, ¬ TransPtrs q → x.ptrs q = σ0.ptrs q) ∧
    x.ptrs 218 = addr aT (j * n) ∧ x.mem = updMany σ0.mem aT 0 g (j * n)
  have hOins : ∀ j, PtrInsens okR okP 210 [217] (OInv j) := by
    intro j x y hy hr hm hp ⟨_, h1, h2, h3, h4⟩
    refine ⟨hy, fun r a => hr ▸ h1 r a, fun q hq => ?_, ?_, hm ▸ h4⟩
    · rw [← hp q (by simp; intro h; exact hq (by simp [TransPtrs, h]))
        (by intro h; exact hq (by simp [TransPtrs, h]))]; exact h2 q hq
    · rw [← hp 218 (by simp) (by omega)]; exact h3
  refine (forLoop_spec (N := n) (cb := n * ((2 + (n * 67 + 2)) + 64 + 3) + 2 + 1)
    (base := fun _ => addr aM 0) OInv (by simp) (by simp) (by simp) (by omega) hOins
    (fun _ _ h => h.1) hPn (fun q hq j hj => by
      simp at hq; subst hq; exact hPa aM 0 j hM (by omega) hj) (fun j hj => ?_)).conseq
    ?_ ?_ (by simp)
  · refine Triple.ghost (R := fun σ1 σ => OInv (j + 1) σ ∧ PtrAt 210 200 [217]
        (fun _ => addr aM 0) n j σ) (fun σ1 hσ1 => ?_) (fun _ _ _ h => h)
    obtain ⟨⟨hb, hreg, hptr, h218, hmem⟩, hc, hh, hqs⟩ := hσ1
    have h217 : σ1.ptrs 217 = addr aM j := by
      rw [hqs 217 (by simp)]; simpa using addr_add aM 0 j
    set y0 : St := ⟨σ1.regs, update σ1.ptrs 219 (addr aM j), σ1.mem⟩ with hy0
    have t0 : Triple (RegBound okR okP) (op (.pcopy 219 217)) (· = σ1) (· = y0) 1 := by
      refine Triple.op fun σ hσ => ?_
      subst hσ
      exact ⟨hb, trivial, by simp [hy0, h217]⟩
    have hy0b : RegBound okR okP y0 := hb.setPtr (by rw [← h217]; exact hb.2.2 _)
    let IInv : ℕ → St → Prop := fun i x => RegBound okR okP x ∧
      (∀ r, r ≠ 235 → x.regs r = σ0.regs r) ∧
      (∀ q, ¬ TransPtrs q → x.ptrs q = σ0.ptrs q) ∧ x.ptrs 217 = addr aM j ∧
      x.ptrs 219 = addr aM (i * n + j) ∧ x.mem = updMany σ0.mem aT 0 g (j * n + i) ∧
      x.ptrs 210 = j
    have hIins : ∀ i, PtrInsens okR okP 211 [218] (IInv i) := by
      intro i x y hy hr hm hp ⟨_, h1, h2, h3, h4, h5, h6⟩
      refine ⟨hy, fun r a => hr ▸ h1 r a, fun q hq => ?_, ?_, ?_, hm ▸ h5, ?_⟩
      · rw [← hp q (by simp; intro h; exact hq (by simp [TransPtrs, h]))
          (by intro h; exact hq (by simp [TransPtrs, h]))]; exact h2 q hq
      · rw [← hp 217 (by simp) (by omega)]; exact h3
      · rw [← hp 219 (by simp) (by omega)]; exact h4
      · rw [← hp 210 (by simp) (by omega)]; exact h6
    have tin : Triple (RegBound okR okP) (forLoop 211 200 [218] (seqs [ops [.load 235 219,
        .store 218 235], advanceProg 219 212 200]))
        (fun x => IInv 0 x ∧ x.ptrs 200 = n ∧ ∀ q ∈ [218], x.ptrs q = addr aT (j * n))
        (fun x => IInv n x ∧ PtrAt 211 200 [218] (fun _ => addr aT (j * n)) n n x)
        (n * ((2 + (n * 67 + 2)) + 64 + 3) + 2) := by
      refine (forLoop_spec (cb := 2 + (n * 67 + 2)) IInv (by simp) (by simp) (by simp) (by omega)
        hIins (fun _ _ h => h.1) hPn (fun q hq j' hj' => by
          simp at hq; subst hq; exact hPa aT (j * n) j' hT (by rw [hL]; nlinarith) hj')
        (fun i hi => ?_)).conseq (fun _ h => h) (fun _ h => h) (by simp)
      refine Triple.ghost (R := fun σ2 σ => IInv (i + 1) σ ∧ PtrAt 211 200 [218]
          (fun _ => addr aT (j * n)) n i σ) (fun σ2 hσ2 => ?_) (fun _ _ _ h => h)
      obtain ⟨⟨hb2, hreg2, hptr2, h217', h219, hmem2, h210⟩, hc2, hh2, hq2⟩ := hσ2
      have h218' : σ2.ptrs 218 = addr aT (j * n + i) := by
        rw [hq2 218 (by simp)]; simpa using addr_add aT (j * n) i
      have hval : σ2.mem (σ2.ptrs 219) = g (j * n + i) := by
        rw [h219, hmemM _ σ2 hmem2]; exact (transVal_eq σ0.mem aM n i j hi).symm
      set y1 : St := ⟨update σ2.regs 235 (g (j * n + i)), σ2.ptrs,
        update σ2.mem (addr aT (j * n + i)) (g (j * n + i))⟩ with hy1
      have t1 : Triple (RegBound okR okP) (ops [.load 235 219, .store 218 235])
          (· = σ2) (· = y1) 2 := by
        have := Triple.ops (okR := okR) (okP := okP) (l := [.load 235 219, .store 218 235])
          (P := (· = σ2)) (Q := (· = y1)) fun σ hσ => by
          subst hσ
          refine ⟨hb2, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], ?_⟩
          simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hval, h218']
          exact hy1.symm
        exact this
      have hy1b : RegBound okR okP y1 := by
        have hg : okR (g (j * n + i)) := by rw [← hval]; exact hb2.2.1 _
        exact (hb2.setReg (d := 235) hg).setMem hg
      have t2 := advance_spec (okR := okR) (okP := okP) (q := 219) (cnt := 212) (hi := 200) (N := n)
        (by omega) (by omega) (by omega) y1 hy1b (by simp [hy1]; rw [hptr2 200 (by simp [TransPtrs]),
          hp200]) hPn (fun j' hj' => by
          simp only [hy1, h219]; exact hPa aM (i * n + j) j' hM (by rw [hL]; nlinarith) hj')
      refine ((t1.seqs_cons (t2.seqs_cons (Triple.seqs_nil fun x h => h.1))).conseq (fun _ h => h)
        (fun x hx => ?_) (show _ ≤ 2 + (n * 67 + 2) by ring_nf; omega))
      · obtain ⟨hb3, hr3, hm3, hq3, hc3, ho3⟩ := hx
        refine ⟨⟨hb3, fun r hr => ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun q hq => ?_⟩
        · rw [hr3]; simp only [hy1]; rw [update_of_ne hr]; exact hreg2 r hr
        · rw [ho3 q (by intro h; exact hq (by simp [TransPtrs, h]))
            (by intro h; exact hq (by simp [TransPtrs, h]))]
          exact hptr2 q hq
        · rw [ho3 217 (by omega) (by omega)]; exact h217'
        · rw [hq3]; simp only [hy1, h219]; unfold addr; push_cast; ring
        · rw [hm3]; simp only [hy1, hmem2, ← h218']
          rw [show j * n + (i + 1) = (j * n + i) + 1 by ring]; simp only [updMany]
          rw [zero_add, h218']
        · rw [ho3 210 (by omega) (by omega)]; exact h210
        · rw [ho3 211 (by omega) (by omega)]; exact hc2
        · rw [ho3 200 (by omega) (by omega)]; exact hh2
        · simp at hq; subst hq; rw [ho3 218 (by omega) (by omega)]; simpa using hq2 218 (by simp)
    have tin' := tin.conseq (P' := (· = y0)) (fun x hx => by
      subst hx
      refine ⟨⟨hy0b, hreg, fun q hq => ?_, by simp [hy0, h217], by simp [hy0], by simpa using hmem,
        by simp [hy0, hc]⟩, ?_, fun q hq => ?_⟩
      · simp only [hy0]; rw [update_of_ne (by intro h; exact hq (by simp [TransPtrs, h]))]
        exact hptr q hq
      · simp only [hy0]; rw [update_of_ne (by omega), hptr 200 (by simp [TransPtrs]), hp200]
      · simp at hq; subst hq; simp only [hy0]; rw [update_of_ne (by omega), h218]) (fun _ h => h)
      le_rfl
    refine ((t0.seqs_cons (tin'.seqs_cons (Triple.seqs_nil fun x h => h.1.1))).conseq
      (fun _ h => h) (fun x hx => ?_) (show _ ≤ n * ((2 + (n * 67 + 2)) + 64 + 3) + 2 + 1 by omega))
    obtain ⟨⟨hb4, hr4, hp4, h217'', h219'', hm4, h210'⟩, hc4, hh4, hq4⟩ := hx
    refine ⟨⟨hb4, hr4, hp4, ?_, ?_⟩, h210', hh4, fun q hq => ?_⟩
    · rw [hq4 218 (by simp)]; simp only [addr_add]; congr 1; ring
    · rw [hm4]; congr 1; ring
    · simp at hq; subst hq; rw [h217'']; simpa using (addr_add aM 0 j).symm
  · intro x hx
    subst hx
    refine ⟨⟨hσ0, fun _ _ => rfl, fun _ _ => rfl, by simp [hp218], by simp [updMany]⟩, hp200,
      fun q hq => ?_⟩
    simp at hq; subst hq; exact hp217
  · rintro x ⟨⟨hb, hr, hp, -, hm⟩, -⟩
    exact ⟨hb, hr, hp, hm⟩

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_degree =====
section

/-!
RAMOPT: weighted degrees. With `C` row-major in array `aC`, its transpose in `aCT`, and
`x` in `aA`, `aB` (rows `0..n-1`, columns `n..2n-1`); degrees use `aA = aB = aX`), writes
`D[i] = Σ_j (C i j * x_i) * x_{n+j}` and `D[n+j] = Σ_i (CT j i * x_{n+j}) * x_i` into `aD`.
Pointer 200 = `n`; uses pointers 210–216 and registers 230–234.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

def degProg (aC aCT aA aB aD : ℕ) : Stmt :=
  seqs [ops [.pset 212 (addr aC 0), .pset 213 (addr aA 0), .pset 214 (addr aD 0),
      .pset 215 (addr aB 0)], advanceProg 215 210 200, rowFoldProg,
    ops [.pset 212 (addr aCT 0), .pset 213 (addr aA 0), .pset 214 (addr aD 0),
      .pset 215 (addr aB 0)], advanceProg 213 210 200, advanceProg 214 210 200, rowFoldProg]

def degCost (n : ℕ) : ℕ :=
  2 * (n * (n * (5 + 64 * 2 + 3) + 2 + 4 + 64 * 2 + 3) + 2) + 3 * (n * (0 + 64 * 1 + 3) + 2) + 8

theorem degProg_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {aC aCT aA aB aD n PB : ℕ}
    (hC : aC < 64) (hCT : aCT < 64) (hA : aA < 64) (hB : aB < 64) (hD : aD < 64)
    (hDC : aD ≠ aC) (hDCT : aD ≠ aCT) (hDA : aD ≠ aA) (hDB : aD ≠ aB) (σ0 : St) (hσ0 : RegBound okR okP σ0)
    (hp200 : σ0.ptrs 200 = n) (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB)
    (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hR1 : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr aC (i * n + j)) * σ0.mem (addr aA (0 + i))) ∧
      okR (σ0.mem (addr aC (i * n + j)) * σ0.mem (addr aA (0 + i)) * σ0.mem (addr aB (n + j))) ∧
      okR (rowPart (fun i j => σ0.mem (addr aC (i * n + j))) (fun i => σ0.mem (addr aA (0 + i)))
        (fun j => σ0.mem (addr aB (n + j))) i (j + 1)))
    (hR2 : ∀ i < n, ∀ j < n,
      okR (σ0.mem (addr aCT (i * n + j)) * σ0.mem (addr aA (n + i))) ∧
      okR (σ0.mem (addr aCT (i * n + j)) * σ0.mem (addr aA (n + i)) * σ0.mem (addr aB (0 + j))) ∧
      okR (rowPart (fun i j => σ0.mem (addr aCT (i * n + j))) (fun i => σ0.mem (addr aA (n + i)))
        (fun j => σ0.mem (addr aB (0 + j))) i (j + 1)))
    (hR0 : okR 0) :
    Triple (RegBound okR okP) (degProg aC aCT aA aB aD) (· = σ0)
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ RowFoldRegs r → σ.regs r = σ0.regs r) ∧
        (∀ q, ¬ (RowFoldPtrs q ∨ q = 215) → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany (updMany σ0.mem aD 0
          (fun i => rowPart (fun i j => σ0.mem (addr aC (i * n + j)))
            (fun i => σ0.mem (addr aA (0 + i))) (fun j => σ0.mem (addr aB (n + j))) i n) n) aD n
          (fun i => rowPart (fun i j => σ0.mem (addr aCT (i * n + j)))
            (fun i => σ0.mem (addr aA (n + i))) (fun j => σ0.mem (addr aB (0 + j))) i n) n)
      (degCost n) := by
  have hPa : ∀ k : ℕ, k < 64 → okP (addr k 0) := fun k hk => hP _ (by unfold addr; omega)
    (by unfold addr; omega)
  have hPn : ∀ j : ℕ, j ≤ n → okP j := fun j hj => hP j (by omega) (by omega)
  have hPw : ∀ k : ℕ, k < 64 → ∀ j : ℕ, j ≤ 64 * n → okP (addr k 0 - j) := fun k hk j hj =>
    hP _ (by unfold addr; omega) (by unfold addr; omega)
  set f1 := fun i => rowPart (fun i j => σ0.mem (addr aC (i * n + j)))
    (fun i => σ0.mem (addr aA (0 + i))) (fun j => σ0.mem (addr aB (n + j))) i n
  -- stage a: pointer setup
  set y1 : St := ⟨σ0.regs, update (update (update (update σ0.ptrs 212 (addr aC 0)) 213 (addr aA 0))
    214 (addr aD 0)) 215 (addr aB 0), σ0.mem⟩ with hy1
  have ta : Triple (RegBound okR okP) (ops [.pset 212 (addr aC 0), .pset 213 (addr aA 0),
      .pset 214 (addr aD 0), .pset 215 (addr aB 0)]) (· = σ0) (· = y1) 4 := by
    refine Triple.ops fun σ hσ => ?_
    rw [hσ]
    have hok : OpsOK okR okP [.pset 212 (addr aC 0), .pset 213 (addr aA 0),
      .pset 214 (addr aD 0), .pset 215 (addr aB 0)] σ0 := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact ⟨hPa _ hC, hPa _ hA, hPa _ hD, hPa _ hB⟩
    exact ⟨hσ0, hok, by simp [hy1, runOps]⟩
  have hy1b : RegBound okR okP y1 := by
    refine (((hσ0.setPtr (hPa _ hC)).setPtr (hPa _ hA)).setPtr (hPa _ hD)).setPtr (hPa _ hB)
  have tb := advance_spec (okR := okR) (okP := okP) (q := 215) (cnt := 210) (hi := 200) (N := n)
    (by omega) (by omega) (by omega) y1 hy1b (by simp [hy1, hp200]) hPn
    (fun j hj => by simp only [hy1, update_self]; exact hPw _ hB j hj)
  set m1 : ℤ → ℝ := updMany σ0.mem aD 0 f1 n with hm1
  have hm1o : ∀ k i, k < 64 → k ≠ aD → m1 (addr k i) = σ0.mem (addr k i) := fun k i hk hne =>
    updMany_other_array hD hk hne
  -- stage c: first row fold
  let Qc : St → Prop := fun σ => RegBound okR okP σ ∧ (∀ r, ¬ RowFoldRegs r → σ.regs r = σ0.regs r) ∧
    (∀ q, ¬ (RowFoldPtrs q ∨ q = 215) → σ.ptrs q = σ0.ptrs q) ∧ σ.mem = m1
  have tc : Triple (RegBound okR okP) rowFoldProg
      (fun x => RegBound okR okP x ∧ x.regs = y1.regs ∧ x.mem = y1.mem ∧
        x.ptrs 215 = y1.ptrs 215 - 64 * (n : ℤ) ∧ x.ptrs 210 = n ∧
        ∀ q', q' ≠ 215 → q' ≠ 210 → x.ptrs q' = y1.ptrs q') Qc
      (n * (n * (5 + 64 * 2 + 3) + 2 + 4 + 64 * 2 + 3) + 2) := by
    refine Triple.ghost (fun σ' ⟨hb, hr, hm, h215, _, hq⟩ => ?_) (fun σ' σ _ h => h)
    have hq' : ∀ q, q ≠ 215 → q ≠ 210 → σ'.ptrs q = y1.ptrs q := hq
    have hmem : σ'.mem = σ0.mem := hm
    refine (rowFold_spec (aM := aC) (aA := aA) (aB := aB) (aO := aD) (oa := 0) (ob := n) (oo := 0)
      (PB := PB) hC hA hB hD hDC hDA hDB σ' hb (by rw [hq' 200 (by omega) (by omega)]; exact hp200)
      (by rw [hq' 212 (by omega) (by omega)]; simp [hy1])
      (by rw [hq' 213 (by omega) (by omega)]; simp [hy1])
      (by rw [hq' 214 (by omega) (by omega)]; simp [hy1])
      (by rw [h215]; simp only [hy1, update_self]; simpa using addr_add aB 0 n)
      (by omega) hP (by rw [hmem]; exact hR1) hR0).conseq (fun _ h => h) (fun σ hσ => ?_) le_rfl
    obtain ⟨hb2, hr2, hp2, hm2⟩ := hσ
    refine ⟨hb2, fun r hr' => by rw [hr2 r hr', hr], fun q hq2 => ?_, by rw [hm2, hmem]⟩
    have h1 : ¬ RowFoldPtrs q := fun h => hq2 (Or.inl h)
    have h2 : q ≠ 215 := fun h => hq2 (Or.inr h)
    have h3 : q ≠ 210 := fun h => h1 (Or.inl h)
    have h4 : q ≠ 212 ∧ q ≠ 213 ∧ q ≠ 214 := by simp only [RowFoldPtrs] at h1; omega
    rw [hp2 q h1, hq' q h2 h3]; simp only [hy1]; simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]
  -- stage d: pointer setup for the column fold
  let Qd : ℤ → ℤ → St → Prop := fun a b σ => Qc σ ∧ σ.ptrs 212 = addr aCT 0 ∧
    σ.ptrs 213 = a ∧ σ.ptrs 214 = b ∧ σ.ptrs 215 = addr aB 0
  have td : Triple (RegBound okR okP) (ops [.pset 212 (addr aCT 0), .pset 213 (addr aA 0),
      .pset 214 (addr aD 0), .pset 215 (addr aB 0)]) Qc (Qd (addr aA 0) (addr aD 0)) 4 := by
    refine Triple.ops fun σ ⟨hb, hr, hp, hm⟩ => ?_
    have hok : OpsOK okR okP [.pset 212 (addr aCT 0), .pset 213 (addr aA 0),
      .pset 214 (addr aD 0), .pset 215 (addr aB 0)] σ := by
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]; exact ⟨hPa _ hCT, hPa _ hA, hPa _ hD, hPa _ hB⟩
    refine ⟨hb, hok, ⟨RegBound.run_ops _ hb hok, fun r hr' => by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hr r hr'], fun q hq => ?_,
      by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hm]⟩, by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self], by simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self]⟩
    have h4 : q ≠ 212 ∧ q ≠ 213 ∧ q ≠ 214 ∧ q ≠ 215 := by simp only [RowFoldPtrs] at hq; omega
    simp (disch := omega) only [Function.update_of_ne, Function.update_self, DetPermanentApprox.RAM.St.mk_regs, DetPermanentApprox.RAM.St.mk_ptrs, DetPermanentApprox.RAM.St.mk_mem, DetPermanentApprox.RAM.runOps_cons, DetPermanentApprox.RAM.runOps_nil, DetPermanentApprox.RAM.opEff_const, DetPermanentApprox.RAM.opEff_add, DetPermanentApprox.RAM.opEff_sub, DetPermanentApprox.RAM.opEff_mul, DetPermanentApprox.RAM.opEff_div, DetPermanentApprox.RAM.opEff_load, DetPermanentApprox.RAM.opEff_store, DetPermanentApprox.RAM.opEff_pset, DetPermanentApprox.RAM.opEff_pcopy, DetPermanentApprox.RAM.opEff_pinc, DetPermanentApprox.RAM.opEff_pdec, DetPermanentApprox.RAM.OpsOK_cons, DetPermanentApprox.RAM.OpsOK_nil, DetPermanentApprox.RAM.WOK, and_true, true_and, and_self, hp q hq]
  have tadv : ∀ (q : ℕ) (a b a' b' : ℤ), (q = 213 ∨ q = 214) →
      (∀ σ, Qd a b σ → σ.ptrs q - 64 * (n : ℤ) = (if q = 213 then a' else b')) →
      (∀ σ, Qd a b σ → ∀ j : ℕ, j ≤ 64 * n → okP (σ.ptrs q - j)) →
      (∀ σ, Qd a b σ → (if q = 213 then b else a) = (if q = 213 then σ.ptrs 214 else σ.ptrs 213)) →
      Triple (RegBound okR okP) (advanceProg q 210 200) (Qd a b)
        (Qd (if q = 213 then a' else a) (if q = 213 then b else b')) (n * (0 + 64 * 1 + 3) + 2) := by
    intro q a b a' b' hq hv hok hother
    refine Triple.ghost (fun σ' hQ => advance_spec (by omega) (by omega) (by omega) σ' hQ.1.1
      (by rw [hQ.1.2.2.1 200 (by simp [RowFoldPtrs])]; exact hp200) hPn (hok σ' hQ))
      (fun σ' σ hQ h => ?_)
    obtain ⟨⟨hb, hr, hp, hm⟩, h212, h213, h214, h215⟩ := hQ
    obtain ⟨hb', hr', hm', hq', _, ho'⟩ := h
    have hv' := hv σ' ⟨⟨hb, hr, hp, hm⟩, h212, h213, h214, h215⟩
    have ho2 := hother σ' ⟨⟨hb, hr, hp, hm⟩, h212, h213, h214, h215⟩
    refine ⟨⟨hb', fun r hr2 => by rw [hr', hr r hr2], fun q2 hq2 => ?_, by rw [hm', hm]⟩,
      by rw [ho' 212 (by omega) (by omega), h212], ?_, ?_, by rw [ho' 215 (by omega) (by omega), h215]⟩
    · have : q2 ≠ 210 ∧ q2 ≠ 213 ∧ q2 ≠ 214 := by simp only [RowFoldPtrs] at hq2; omega
      rw [ho' q2 (by omega) (by omega), hp q2 hq2]
    · rcases hq with rfl | rfl
      · simp only [if_true] at hv' ⊢; rw [hq', hv']
      · simp only [show (214 : ℕ) ≠ 213 by omega, if_false] at ho2 ⊢
        rw [ho' 213 (by omega) (by omega), h213]
    · rcases hq with rfl | rfl
      · simp only [if_true] at ho2 ⊢; rw [ho' 214 (by omega) (by omega), h214]
      · simp only [show (214 : ℕ) ≠ 213 by omega, if_false] at hv' ⊢; rw [hq', hv']
  have te := tadv 213 (addr aA 0) (addr aD 0) (addr aA n) 0 (Or.inl rfl)
    (fun σ h => by simp only [if_true]; rw [h.2.2.1]; simpa using addr_add aA 0 n)
    (fun σ h j hj => by rw [h.2.2.1]; exact hPw _ hA j hj) (fun σ h => by simp [h.2.2.2.1])
  simp only [if_true] at te
  have tf := tadv 214 (addr aA n) (addr aD 0) 0 (addr aD n) (Or.inr rfl)
    (fun σ h => by simp only [show (214 : ℕ) ≠ 213 by omega, if_false]; rw [h.2.2.2.1]
                   simpa using addr_add aD 0 n)
    (fun σ h j hj => by rw [h.2.2.2.1]; exact hPw _ hD j hj)
    (fun σ h => by simp [h.2.2.1])
  simp only [show (214 : ℕ) ≠ 213 by omega, if_false] at tf
  have tg : Triple (RegBound okR okP) rowFoldProg (Qd (addr aA n) (addr aD n))
      (fun σ => RegBound okR okP σ ∧ (∀ r, ¬ RowFoldRegs r → σ.regs r = σ0.regs r) ∧
        (∀ q, ¬ (RowFoldPtrs q ∨ q = 215) → σ.ptrs q = σ0.ptrs q) ∧
        σ.mem = updMany m1 aD n
          (fun i => rowPart (fun i j => σ0.mem (addr aCT (i * n + j)))
            (fun i => σ0.mem (addr aA (n + i))) (fun j => σ0.mem (addr aB (0 + j))) i n) n)
      (n * (n * (5 + 64 * 2 + 3) + 2 + 4 + 64 * 2 + 3) + 2) := by
    refine Triple.ghost (fun σ' hQ => ?_) (fun σ' σ _ h => h)
    obtain ⟨⟨hb, hr, hp, hm⟩, h212, h213, h214, h215⟩ := hQ
    have hmv : ∀ k i, k < 64 → k ≠ aD → σ'.mem (addr k i) = σ0.mem (addr k i) := fun k i hk hne => by
      rw [hm]; exact hm1o k i hk hne
    refine (rowFold_spec (aM := aCT) (aA := aA) (aB := aB) (aO := aD) (oa := n) (ob := 0) (oo := n)
      (PB := PB) hCT hA hB hD hDCT hDA hDB σ' hb
      (by rw [hp 200 (by simp [RowFoldPtrs])]; exact hp200) h212 h213 h214 (by simpa using h215)
      (by omega) hP ?_ hR0).conseq (fun _ h => h) (fun σ hσ => ?_) le_rfl
    · intro i hi j hj
      simp only [hmv _ _ hCT hDCT.symm, hmv _ _ hA hDA.symm, hmv _ _ hB hDB.symm]
      simpa using hR2 i hi j hj
    · obtain ⟨hb2, hr2, hp2, hm2⟩ := hσ
      refine ⟨hb2, fun r hr' => by rw [hr2 r hr', hr r hr'], fun q hq2 => ?_, ?_⟩
      · have h1 : ¬ RowFoldPtrs q := fun h => hq2 (Or.inl h)
        rw [hp2 q h1, hp q hq2]
      · rw [hm2, hm]
        simp only [hm1o _ _ hCT hDCT.symm, hm1o _ _ hA hDA.symm, hm1o _ _ hB hDB.symm, zero_add]
  exact (ta.seqs_cons (tb.seqs_cons (tc.seqs_cons (td.seqs_cons (te.seqs_cons (tf.seqs_cons
    (tg.seqs_cons (Triple.seqs_nil fun x h => h.1)))))))).conseq (fun _ h => h) (fun _ h => h)
    (by unfold degCost; omega)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMOPT_stage =====
section

/-!
RAMOPT: "stage" reasoning for straight-line-ish bodies that keep pointers and memory:
`Stg σ0 W L x` = `RegBound x`, `x` differs from `σ0` only in registers `W`, and the register
facts `L` hold. Also the select macro `selProg d r t src` (`if regs d ≤ 0 then skip else r := src`).
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

noncomputable section

def Stg (okR : ℝ → Prop) (okP : ℤ → Prop) (σ0 : St) (W : ℕ → Prop) (L : List (ℕ × ℝ))
    (x : St) : Prop :=
  RegBound okR okP x ∧ Fr σ0 x W ∧ Live x L

theorem stage_ops {okR : ℝ → Prop} {okP : ℤ → Prop} {σ0 : St} {W : ℕ → Prop}
    (l : List RAMInstr) (L L' : List (ℕ × ℝ))
    (hw : ∀ i ∈ l, ∃ d, RegWrite i = some d ∧ W d)
    (h : ∀ x, Stg okR okP σ0 W L x → OpsOK okR okP l x ∧ Live (runOps l x) L') :
    Triple (RegBound okR okP) (ops l) (Stg okR okP σ0 W L) (Stg okR okP σ0 W L') l.length := by
  refine Triple.ops fun x ⟨hb, hf, hl⟩ => ?_
  obtain ⟨hok, hl'⟩ := h x ⟨hb, hf, hl⟩
  exact ⟨hb, hok, RegBound.run_ops _ hb hok, Fr.run_ops l hw hf, hl'⟩

theorem stage_call {okR : ℝ → Prop} {okP : ℤ → Prop} {σ0 : St} {W : ℕ → Prop}
    (prog : Stmt) (L L' : List (ℕ × ℝ)) (W' : ℕ → Prop) (post : St → Prop) (c : ℕ)
    (hs : ∀ σ1, Stg okR okP σ0 W L σ1 → Triple (RegBound okR okP) prog (· = σ1)
        (fun σ => RegBound okR okP σ ∧ Fr σ1 σ W' ∧ post σ) c)
    (hW' : ∀ r, W' r → W r)
    (hL : ∀ σ1 σ, Live σ1 L → Fr σ1 σ W' → post σ → Live σ L') :
    Triple (RegBound okR okP) prog (Stg okR okP σ0 W L) (Stg okR okP σ0 W L') c :=
  Triple.call hs fun σ1 σ h1 hf hb hpost =>
    ⟨hb, h1.2.1.trans (hf.mono hW'), hL σ1 σ h1.2.2 hf hpost⟩

/-- `if regs d ≤ 0 then skip else regs r := regs src` (via `t := 0; r := t + src`). -/
def selProg (d r t src : ℕ) : Stmt := ifle d skip (ops [.const t 0, .add r t src])

theorem stage_sel {okR : ℝ → Prop} {okP : ℤ → Prop} {σ0 : St} {W : ℕ → Prop}
    (d r t src : ℕ) (L L' : List (ℕ × ℝ)) (hr : W r) (ht : W t)
    (hT : ∀ x, Stg okR okP σ0 W L x → x.regs d ≤ 0 → Live x L')
    (hF : ∀ x, Stg okR okP σ0 W L x → ¬ x.regs d ≤ 0 →
      OpsOK okR okP [.const t 0, .add r t src] x ∧ Live (runOps [.const t 0, .add r t src] x) L') :
    Triple (RegBound okR okP) (selProg d r t src) (Stg okR okP σ0 W L) (Stg okR okP σ0 W L') 4 := by
  refine Triple.ifle (c := 2) ?_ ?_
  · exact (Triple.skip fun x h => h.1.1).conseq (fun _ h => h)
      (fun x ⟨⟨hb, hf, hl⟩, hd⟩ => ⟨hb, hf, hT x ⟨hb, hf, hl⟩ hd⟩) (by omega)
  · refine Triple.ops fun x ⟨⟨hb, hf, hl⟩, hd⟩ => ?_
    obtain ⟨hok, hl'⟩ := hF x ⟨hb, hf, hl⟩ hd
    refine ⟨hb, hok, RegBound.run_ops _ hb hok, Fr.run_ops _ ?_ hf, hl'⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨t, rfl, ht⟩
    · exact ⟨r, rfl, hr⟩

/-- Entry into a stage chain from a ghost state. -/
theorem stg_init {okR : ℝ → Prop} {okP : ℤ → Prop} {σ0 : St} (W : ℕ → Prop)
    (L : List (ℕ × ℝ)) (hb : RegBound okR okP σ0) (hL : Live σ0 L) :
    Stg okR okP σ0 W L σ0 := ⟨hb, Fr.refl σ0 W, hL⟩

end

end DetPermanentApprox.RAM

end



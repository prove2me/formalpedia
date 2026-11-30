-- Prove2me | solution 1 for CoRSuccGap.term_to_circuit
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-27T15:48:29.69135+00:00
-- url     : https://prove2.me/submissions/5fc6e958-4aa3-45ab-95d9-0e65f03f6b18

import Mathlib
import Definitions.hex_28.hex_91.Def_CoRSuccGap_Circuit
import Definitions.hex_fd.hex_eb.Def_CoRSuccGap_Term

/-!
This file is assembled from the modules
  P2M.CoRSuccGap.GateVal
  P2M.CoRSuccGap.TermCircuit
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.CoRSuccGap.GateVal ====================

section

/-!
# Gate values of a relational circuit

The unfolding equation of `Circuit.gateVal` (which is defined by well-founded recursion on the
gate index), used by the inductions along the gates.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

/-- The value of a gate in terms of the values of the earlier gates. -/
theorem gateVal_eq {σ : Type*} (C : Circuit σ) {D : Type*} (M : σ → D → D → Prop) (i : ℕ)
    (hi : i < C.size) :
    C.gateVal M ⟨i, hi⟩ =
      (C.gate ⟨i, hi⟩).evalWith M (fun j => C.gateVal M ⟨j.val, lt_trans j.isLt hi⟩) := by
  rw [Circuit.gateVal]

/-- The value of a gate depends only on the values of its operands. -/
theorem evalWith_congr {σ : Type*} {ι : Type*} {D : Type*} (M : σ → D → D → Prop) (g : Gate σ ι)
    {val val' : ι → D → D → Prop} (h : ∀ x, val x = val' x) :
    g.evalWith M val = g.evalWith M val' := by
  have e : val = val' := funext h
  rw [e]

end CoRSuccGap.Dev

end

-- ==================== P2M.CoRSuccGap.TermCircuit ====================

section

/-!
# A term is a circuit without sharing

Uezato–Nakamura, arXiv:2609.26778, proof of Theorem 1.1, p. 22: "A term is a circuit without
sharing, so the same bound holds for its number of compositions."

The gates of a term are appended to a circuit one at a time (`snoc`), in post-order; the gates
that are already there keep their values.
-/

set_option autoImplicit false

namespace CoRSuccGap.Dev

variable {σ : Type*}

/-- Re-index the operands of a gate. -/
def gateMap {ι ι' : Type*} (f : ι → ι') : Gate σ ι → Gate σ ι'
  | .rel R => .rel R
  | .zero => .zero
  | .one => .one
  | .id => .id
  | .union a b => .union (f a) (f b)
  | .inter a b => .inter (f a) (f b)
  | .compl a => .compl (f a)
  | .conv a => .conv (f a)
  | .comp a b => .comp (f a) (f b)

theorem gateMap_evalWith {ι ι' : Type*} {D : Type*} (M : σ → D → D → Prop) (f : ι → ι')
    (val : ι' → D → D → Prop) (g : Gate σ ι) :
    (gateMap f g).evalWith M val = g.evalWith M (fun x => val (f x)) := by
  cases g <;> rfl

theorem gateMap_isComp {ι ι' : Type*} (f : ι → ι') (g : Gate σ ι) :
    (gateMap f g).isComp = g.isComp := by
  cases g <;> rfl

/-- Append one gate, which reads gates of `C` and becomes the output. -/
def snoc (C : Circuit σ) (g : Gate σ (Fin C.size)) : Circuit σ where
  size := C.size + 1
  gate := fun i =>
    if h : i.val < C.size then C.gate ⟨i.val, h⟩
    else gateMap (fun x : Fin C.size => (⟨x.val, by have := x.isLt; omega⟩ : Fin i.val)) g
  output := ⟨C.size, Nat.lt_succ_self _⟩

theorem snoc_gate_lt (C : Circuit σ) (g : Gate σ (Fin C.size)) (i : ℕ) (h : i < C.size) :
    (snoc C g).gate ⟨i, Nat.lt_succ_of_lt h⟩ = C.gate ⟨i, h⟩ :=
  dif_pos h

theorem snoc_gate_last (C : Circuit σ) (g : Gate σ (Fin C.size)) :
    (snoc C g).gate ⟨C.size, Nat.lt_succ_self _⟩ =
      gateMap (fun x : Fin C.size => (⟨x.val, x.isLt⟩ : Fin C.size)) g :=
  dif_neg (lt_irrefl _)

/-- The gates of `C` keep their values in `snoc C g`. -/
theorem snoc_gateVal_lt (C : Circuit σ) (g : Gate σ (Fin C.size)) {D : Type*}
    (M : σ → D → D → Prop) : ∀ (i : ℕ) (h : i < C.size),
      (snoc C g).gateVal M ⟨i, Nat.lt_succ_of_lt h⟩ = C.gateVal M ⟨i, h⟩ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h
    rw [gateVal_eq (snoc C g) M i (Nat.lt_succ_of_lt h), gateVal_eq C M i h, snoc_gate_lt C g i h]
    exact evalWith_congr M _ (fun j => ih j.val j.isLt (lt_trans j.isLt h))

/-- The output of `snoc C g` is the value of `g` on the gate values of `C`. -/
theorem snoc_eval (C : Circuit σ) (g : Gate σ (Fin C.size)) {D : Type*} (M : σ → D → D → Prop) :
    (snoc C g).eval M = g.evalWith M (fun x => C.gateVal M x) := by
  show (snoc C g).gateVal M ⟨C.size, Nat.lt_succ_self _⟩ = _
  rw [gateVal_eq (snoc C g) M C.size (Nat.lt_succ_self _), snoc_gate_last, gateMap_evalWith]
  exact evalWith_congr M g (fun x => snoc_gateVal_lt C g M x.val x.isLt)

theorem snoc_isComp_lt (C : Circuit σ) (g : Gate σ (Fin C.size)) (i : ℕ) (h : i < C.size) :
    ((snoc C g).gate ⟨i, Nat.lt_succ_of_lt h⟩).isComp = (C.gate ⟨i, h⟩).isComp :=
  congrArg Gate.isComp (snoc_gate_lt C g i h)

theorem snoc_isComp_last (C : Circuit σ) (g : Gate σ (Fin C.size)) :
    ((snoc C g).gate ⟨C.size, Nat.lt_succ_self _⟩).isComp = g.isComp := by
  rw [snoc_gate_last, gateMap_isComp]

/-- Appending a gate adds one composition gate exactly when the gate is a composition. -/
theorem snoc_numCompGates (C : Circuit σ) (g : Gate σ (Fin C.size)) :
    (snoc C g).numCompGates = C.numCompGates + (if g.isComp = true then 1 else 0) := by
  unfold Circuit.numCompGates
  rw [Finset.card_filter, Finset.card_filter]
  show (∑ i : Fin (C.size + 1), if ((snoc C g).gate i).isComp = true then 1 else 0) = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show ((snoc C g).gate (Fin.castSucc i)).isComp = (C.gate i).isComp from
      snoc_isComp_lt C g i.val i.isLt]
  · rw [show ((snoc C g).gate (Fin.last C.size)).isComp = g.isComp from snoc_isComp_last C g]

/-- Appending the gates of a term to a circuit `C`: the result extends `C`, its output computes
the term, and the number of composition gates grows by the number of compositions of the term. -/
theorem term_to_circuit_aux (T : Term σ) : ∀ C : Circuit σ, ∃ C' : Circuit σ,
    ∃ hle : C.size ≤ C'.size,
      (∀ (D : Type) (M : σ → D → D → Prop) (i : Fin C.size),
        C'.gateVal M ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = C.gateVal M i) ∧
      (∀ (D : Type) (M : σ → D → D → Prop), C'.eval M = T.eval M) ∧
      C'.numCompGates = C.numCompGates + T.numComp := by
  induction T with
  | rel R =>
    intro C
    refine ⟨snoc C (Gate.rel R), Nat.le_succ _, ?_, ?_, ?_⟩
    · intro D M i
      exact snoc_gateVal_lt C _ M i.val i.isLt
    · intro D M
      exact snoc_eval C (Gate.rel R) M
    · exact snoc_numCompGates C (Gate.rel R)
  | zero =>
    intro C
    refine ⟨snoc C Gate.zero, Nat.le_succ _, ?_, ?_, ?_⟩
    · intro D M i
      exact snoc_gateVal_lt C _ M i.val i.isLt
    · intro D M
      exact snoc_eval C Gate.zero M
    · exact snoc_numCompGates C Gate.zero
  | one =>
    intro C
    refine ⟨snoc C Gate.one, Nat.le_succ _, ?_, ?_, ?_⟩
    · intro D M i
      exact snoc_gateVal_lt C _ M i.val i.isLt
    · intro D M
      exact snoc_eval C Gate.one M
    · exact snoc_numCompGates C Gate.one
  | id =>
    intro C
    refine ⟨snoc C Gate.id, Nat.le_succ _, ?_, ?_, ?_⟩
    · intro D M i
      exact snoc_gateVal_lt C _ M i.val i.isLt
    · intro D M
      exact snoc_eval C Gate.id M
    · exact snoc_numCompGates C Gate.id
  | union T S ihT ihS =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ihT C
    obtain ⟨C₂, hle₂, hpre₂, hev₂, hnum₂⟩ := ihS C₁
    refine ⟨snoc C₂ (Gate.union ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ C₂.output),
      le_trans hle₁ (le_trans hle₂ (Nat.le_succ _)), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₂ _ M i.val (lt_of_lt_of_le i.isLt (le_trans hle₁ hle₂))).trans
        ((hpre₂ D M ⟨i.val, lt_of_lt_of_le i.isLt hle₁⟩).trans (hpre₁ D M i))
    · intro D M
      have eT : C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ = T.eval M :=
        (hpre₂ D M C₁.output).trans (hev₁ D M)
      have eS : C₂.gateVal M C₂.output = S.eval M := hev₂ D M
      refine (snoc_eval C₂ _ M).trans ?_
      show (fun a b => C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ a b ∨
        C₂.gateVal M C₂.output a b) = fun a b => T.eval M a b ∨ S.eval M a b
      rw [eT, eS]
    · rw [snoc_numCompGates, hnum₂, hnum₁]
      show C.numCompGates + T.numComp + S.numComp + 0 = C.numCompGates + (T.numComp + S.numComp)
      omega
  | inter T S ihT ihS =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ihT C
    obtain ⟨C₂, hle₂, hpre₂, hev₂, hnum₂⟩ := ihS C₁
    refine ⟨snoc C₂ (Gate.inter ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ C₂.output),
      le_trans hle₁ (le_trans hle₂ (Nat.le_succ _)), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₂ _ M i.val (lt_of_lt_of_le i.isLt (le_trans hle₁ hle₂))).trans
        ((hpre₂ D M ⟨i.val, lt_of_lt_of_le i.isLt hle₁⟩).trans (hpre₁ D M i))
    · intro D M
      have eT : C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ = T.eval M :=
        (hpre₂ D M C₁.output).trans (hev₁ D M)
      have eS : C₂.gateVal M C₂.output = S.eval M := hev₂ D M
      refine (snoc_eval C₂ _ M).trans ?_
      show (fun a b => C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ a b ∧
        C₂.gateVal M C₂.output a b) = fun a b => T.eval M a b ∧ S.eval M a b
      rw [eT, eS]
    · rw [snoc_numCompGates, hnum₂, hnum₁]
      show C.numCompGates + T.numComp + S.numComp + 0 = C.numCompGates + (T.numComp + S.numComp)
      omega
  | compl T ih =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ih C
    refine ⟨snoc C₁ (Gate.compl C₁.output), le_trans hle₁ (Nat.le_succ _), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₁ _ M i.val (lt_of_lt_of_le i.isLt hle₁)).trans (hpre₁ D M i)
    · intro D M
      have eT : C₁.gateVal M C₁.output = T.eval M := hev₁ D M
      refine (snoc_eval C₁ _ M).trans ?_
      show (fun a b => ¬ C₁.gateVal M C₁.output a b) = fun a b => ¬ T.eval M a b
      rw [eT]
    · rw [snoc_numCompGates, hnum₁]
      rfl
  | conv T ih =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ih C
    refine ⟨snoc C₁ (Gate.conv C₁.output), le_trans hle₁ (Nat.le_succ _), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₁ _ M i.val (lt_of_lt_of_le i.isLt hle₁)).trans (hpre₁ D M i)
    · intro D M
      have eT : C₁.gateVal M C₁.output = T.eval M := hev₁ D M
      refine (snoc_eval C₁ _ M).trans ?_
      show (fun a b => C₁.gateVal M C₁.output b a) = fun a b => T.eval M b a
      rw [eT]
    · rw [snoc_numCompGates, hnum₁]
      rfl
  | comp T S ihT ihS =>
    intro C
    obtain ⟨C₁, hle₁, hpre₁, hev₁, hnum₁⟩ := ihT C
    obtain ⟨C₂, hle₂, hpre₂, hev₂, hnum₂⟩ := ihS C₁
    refine ⟨snoc C₂ (Gate.comp ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ C₂.output),
      le_trans hle₁ (le_trans hle₂ (Nat.le_succ _)), ?_, ?_, ?_⟩
    · intro D M i
      exact (snoc_gateVal_lt C₂ _ M i.val (lt_of_lt_of_le i.isLt (le_trans hle₁ hle₂))).trans
        ((hpre₂ D M ⟨i.val, lt_of_lt_of_le i.isLt hle₁⟩).trans (hpre₁ D M i))
    · intro D M
      have eT : C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ = T.eval M :=
        (hpre₂ D M C₁.output).trans (hev₁ D M)
      have eS : C₂.gateVal M C₂.output = S.eval M := hev₂ D M
      refine (snoc_eval C₂ _ M).trans ?_
      show (fun a b => ∃ c, C₂.gateVal M ⟨C₁.output.val, lt_of_lt_of_le C₁.output.isLt hle₂⟩ a c ∧
        C₂.gateVal M C₂.output c b) = fun a b => ∃ c, T.eval M a c ∧ S.eval M c b
      rw [eT, eS]
    · rw [snoc_numCompGates, hnum₂, hnum₁]
      show C.numCompGates + T.numComp + S.numComp + 1 =
        C.numCompGates + (T.numComp + S.numComp + 1)
      omega

/-- **A term is a circuit without sharing**, in the form of the platform statement. -/
theorem term_to_circuit_main {σ : Type*} (T : Term σ) :
    ∃ C : Circuit σ, (∀ (D : Type) (M : σ → D → D → Prop), C.eval M = T.eval M) ∧
      C.numCompGates = T.numComp := by
  obtain ⟨C, -, -, hev, hnum⟩ :=
    term_to_circuit_aux T (⟨1, fun _ => Gate.zero, ⟨0, Nat.one_pos⟩⟩ : Circuit σ)
  refine ⟨C, hev, ?_⟩
  have h0 : (⟨1, fun _ => Gate.zero, ⟨0, Nat.one_pos⟩⟩ : Circuit σ).numCompGates = 0 := by
    unfold Circuit.numCompGates
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    exact Bool.false_ne_true
  rw [hnum, h0, zero_add]

end CoRSuccGap.Dev

end

-- ==================== the statement ====================

section

open CoRSuccGap

theorem solution {σ : Type*} (T : Term σ) :
    ∃ C : Circuit σ, (∀ (D : Type) (M : σ → D → D → Prop), C.eval M = T.eval M) ∧
      C.numCompGates = T.numComp :=
  CoRSuccGap.Dev.term_to_circuit_main T

end

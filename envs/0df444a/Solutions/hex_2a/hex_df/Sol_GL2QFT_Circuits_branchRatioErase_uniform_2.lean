-- Prove2me | solution 2 for GL2QFT.Circuits.branchRatioErase_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T15:21:32.864294+00:00
-- url     : https://prove2.me/submissions/9c4d3440-691a-4c36-b5f3-41e544a41df3

import Definitions.hex_1a.hex_62.Def_GL2QFT_Circuits_BranchRootRatio
import Definitions.hex_f3.hex_4d.Def_GL2QFT_Circuits_BranchOutputCircuit
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

/-! A direct proof of branch-ratio parameter erasure for the Quantum Fourier transform toolbox mission.
The reversible polynomial-basis arithmetic engine is adapted from Prove2Me contributor dmitry,
submission b21c5de7-7614-4c40-845e-0dfba8fad98f (Apache-2.0), and the previously accepted
branchOutputCircuit proofs. The added arithmetic program computes the constant coefficient of
(1+ρ)⁻¹-(1+ρ)⁻², with the exceptional branch ρ=1 mapped to zero. A Bennett network XORs it into
its parameter register and uncomputes its workspace. All circuit semantics, printing and size
bounds are proved here; no open theorem is imported.
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
noncomputable section
open Classical
section

-- Adapted from Prove2Me contributor dmitry, submission
-- b21c5de7-7614-4c40-845e-0dfba8fad98f, Apache-2.0.
-- This file verifies the reversible field-arithmetic stage separately.
set_option linter.unusedSimpArgs false


open Classical

namespace BaseFieldProgramCoreRL

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

/-! ### Section 1: Field, `dlogLab`, Bruhat map, and quantum framing helpers -/

lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  have hc := Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq)
  rw [ZMod.card, hdim] at hc
  exact hc

lemma card_Fq_units (D : FieldData) : Fintype.card D.Fqˣ = D.q - 1 := by
  rw [Fintype.card_units, card_Fq]

lemma fq_pow_q_sub_two_eq_inv (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    x ^ (D.q - 2) = x⁻¹ := by
  have hq : 2 ≤ D.q := D.one_lt_q
  let u : D.Fqˣ := Units.mk0 x hx
  have hu : u ^ (D.q - 1) = 1 := by
    rw [← card_Fq_units D]
    exact pow_card_eq_one
  have hxpow : x ^ (D.q - 1) = 1 := by
    have := congrArg Units.val hu
    simpa [u, Units.val_pow_eq_pow_val] using this
  have hmul : x ^ (D.q - 2) * x = 1 := by
    calc x ^ (D.q - 2) * x = x ^ (D.q - 2 + 1) := (pow_succ x (D.q - 2)).symm
      _ = x ^ (D.q - 1) := by congr 1; omega
      _ = 1 := hxpow
  exact (inv_eq_of_mul_eq_one_left hmul).symm

lemma circUnitary_nil (n : ℕ) : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary]

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ i : ι, act A (ket i) = act B (ket i)) : A = B := by
  ext j i
  have hj := congrFun (congrArg WithLp.ofLp (h i)) j
  simpa [act_ket] using hj

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (i : ι) :
    act (permMat f) (ket i) = ket (f i) := by
  apply WithLp.ofLp_injective; funext j; simp [act_ket, permMat, ket_apply, eq_comm]

lemma permMat_mul {ι : Type} [Fintype ι] [DecidableEq ι] (g f : ι → ι) :
    permMat g * permMat f = permMat (g ∘ f) := by
  apply matrix_eq_of_act_ket; intro i; rw [act_mul, act_permMat, act_permMat, act_permMat]; rfl

lemma embedOp_one {k n : ℕ} (e : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) e = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · rw [if_pos h1]
    by_cases hcomp : y ∘ e = z ∘ e
    · have hyz : y = z := by
        funext a
        by_cases ha : a ∈ Set.range e
        · rcases ha with ⟨i, rfl⟩; exact congrFun hcomp i
        · exact h1 a ha
      subst hyz; simp
    · have hyz : y ≠ z := fun h => hcomp (by subst h; rfl)
      simp [hcomp, hyz]
  · have hyz : y ≠ z := fun h => h1 fun a _ => by subst h; rfl
    rw [if_neg h1, if_neg hyz]

lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl

lemma wire2_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl

lemma wire2_1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire1 i) ↔ a ≠ i := by
    intro a
    constructor
    · intro h heq; apply h; exact ⟨0, by rw [wire1_apply, heq]⟩
    · intro h ⟨b, hb⟩; rw [wire1_apply] at hb; exact h hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire1_apply]
  change (if ∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a then M (y i) (z i) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (fun a ha => h1 a ((hrange a).mp ha)), if_pos h1]
  · rw [if_neg (fun h => h1 fun a ha => h a ((hrange a).mpr ha)), if_neg h1]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (i j : Fin n) (hij : i ≠ j) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
        (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) ↔ (a ≠ i ∧ a ≠ j) := by
    intro a
    constructor
    · intro h; exact ⟨fun heq => h ⟨0, by rw [wire2_0, heq]⟩, fun heq => h ⟨1, by rw [wire2_1, heq]⟩⟩
    · rintro ⟨hi, hj⟩ ⟨b, hb⟩
      fin_cases b
      · change wire2 i j hij 0 = a at hb; rw [wire2_0] at hb; exact hi hb.symm
      · change wire2 i j hij 1 = a at hb; rw [wire2_1] at hb; exact hj hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire2_0, wire2_1]
  change (if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a then
      M (y i, y j) (z i, z j) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (fun a ha => let h := (hrange a).mp ha; h1 a h.1 h.2), if_pos h1]
  · rw [if_neg (fun h => h1 fun a hi hj => h a ((hrange a).mpr ⟨hi, hj⟩)), if_neg h1]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (pauliX.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z = _
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z i (!z i)
    · subst hy; simp
    · rw [if_neg hy]
      have hne : y i = z i := by
        by_contra h; apply hy; funext a
        by_cases ha : a = i
        · subst ha; cases hyi : y a <;> cases hzi : z a <;> simp_all
        · simp [ha, hother a ha]
      simp [hne]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z i (!z i) := fun h => hother fun a ha => by simp [h, ha]
    rw [if_neg hy]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  change embedOp (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1)))
    (wire2 i j hij) y z = _
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos hother]
    by_cases hy : y = Function.update z j (xor (z j) (z i))
    · subst hy; rw [if_pos rfl, if_pos ⟨by simp [hij], by simp⟩]
    · rw [if_neg hy]
      have hnot : ¬ (y i = z i ∧ y j = xor (z j) (z i)) := by
        rintro ⟨hi, hj⟩; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simp [hj]
        · by_cases hai : a = i
          · subst hai; simp [hi, haj]
          · simp [haj, hother a hai haj]
      rw [if_neg hnot]
  · rw [if_neg hother]
    have hy : y ≠ Function.update z j (xor (z j) (z i)) := fun h => hother fun a _ haj => by simp [h, haj]
    rw [if_neg hy]

lemma act_cnot_ket {n : ℕ} (i j : Fin n) (hij : i ≠ j) (q : Qubits n) :
    act (circUnitary [.cnot i j hij]) (ket q) =
      ket (Function.update q j (xor (q j) (q i))) := by
  rw [instr_cnot_unitary, act_permMat]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (phaseS.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [phaseS]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [phaseS, Matrix.diagonal, hne]
    · rfl

lemma act_t_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.t i]) (ket q) =
      (if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [gateT]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [gateT, Matrix.diagonal, hne]
    · rfl

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_f : Function.update q i false = y ↔ y i = false := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    have hy_t : Function.update q i true = y ↔ y i = true := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    cases hyi : y i
    · have hf : Function.update q i false = y := hy_f.mpr hyi
      have ht : Function.update q i true ≠ y := fun h => by have := hy_t.mp h; simp_all
      rw [if_pos hf, if_neg ht]; cases hqi : q i <;> simp
    · have hf : Function.update q i false ≠ y := fun h => by have := hy_f.mp h; simp_all
      have ht : Function.update q i true = y := hy_t.mpr hyi
      rw [if_neg hf, if_pos ht]; cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hf : Function.update q i false ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    have ht : Function.update q i true ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    rw [if_neg hf, if_neg ht]; simp

lemma act_tdg_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary (tdg i)) (ket q) =
      (if q i then (-Complex.I) * Complex.exp (Complex.I * Real.pi / 4) else 1) • ket q := by
  have h : tdg i = ([.s i] ++ [.s i]) ++ ([.s i] ++ [.t i]) := rfl
  rw [h, circUnitary_append, circUnitary_append, circUnitary_append, act_mul, act_mul, act_mul]
  simp only [act_s_ket, act_t_ket, act_smul, smul_smul]
  cases q i
  · simp
  · simp only [↓reduceIte]
    congr 1
    rw [Complex.I_mul_I]
    ring

lemma omega_sq :
    Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4) = Complex.I := by
  rw [← Complex.exp_add]
  have harg : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

lemma sqrt2_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  have hr : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simpa using (congrArg (fun r : ℝ => (r : ℂ)) hr)

def q3 (a b c : Bool) : Qubits 3
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] lemma q3_0 (a b c : Bool) : q3 a b c 0 = a := rfl

@[simp] lemma q3_1 (a b c : Bool) : q3 a b c 1 = b := rfl

@[simp] lemma q3_2 (a b c : Bool) : q3 a b c 2 = c := rfl

lemma q3_eq_iff (q : Qubits 3) : q = q3 (q 0) (q 1) (q 2) := by
  ext i; fin_cases i <;> rfl

lemma update_q3_2 (a b c x : Bool) : Function.update (q3 a b c) 2 x = q3 a b x := by
  ext i; fin_cases i <;> rfl

lemma update_q3_1 (a b c x : Bool) : Function.update (q3 a b c) 1 x = q3 a x c := by
  ext i; fin_cases i <;> rfl

def ket3 (a b : Bool) (α β : ℂ) : EuclideanSpace ℂ (Qubits 3) :=
  α • ket (q3 a b false) + β • ket (q3 a b true)

lemma ket3_h2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.h 2]) (ket3 a b α β) =
      ket3 a b (((Real.sqrt 2)⁻¹ : ℂ) * (α + β)) (((Real.sqrt 2)⁻¹ : ℂ) * (α - β)) := by
  simp only [ket3, act_add, act_smul, act_h_ket, q3_2, update_q3_2]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, smul_add, smul_smul]
  rw [add_add_add_comm]; congr 1
  · rw [← add_smul]; congr 1; ring
  · rw [← add_smul]; congr 1; ring

lemma ket3_cnot12 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 1 2 (by decide)]) (ket3 a b α β) =
      if b then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_1, q3_2, update_q3_2]
  cases b <;> simp [add_comm]

lemma ket3_cnot02 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.cnot 0 2 (by decide)]) (ket3 a b α β) =
      if a then ket3 a b β α else ket3 a b α β := by
  simp only [ket3, act_add, act_smul, act_cnot_ket, q3_0, q3_2, update_q3_2]
  cases a <;> simp [add_comm]

lemma ket3_t2 (a b : Bool) (α β : ℂ) :
    act (circUnitary [.t 2]) (ket3 a b α β) =
      ket3 a b α (Complex.exp (Complex.I * Real.pi / 4) * β) := by
  simp only [ket3, act_add, act_smul, act_t_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ket3_tdg2 (a b : Bool) (α β : ℂ) :
    act (circUnitary (tdg 2)) (ket3 a b α β) =
      ket3 a b α ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * β) := by
  simp only [ket3, act_add, act_smul, act_tdg_ket, q3_2, Bool.false_eq_true, ↓reduceIte,
    one_smul, smul_smul]
  rw [mul_comm β _]

lemma ccx3_length_eq : ccx3.length = 24 := rfl

lemma act_ccx3Mid_ket (a b c : Bool) :
    act (circUnitary ccx3Mid) (ket (q3 a b c)) =
      (if a && b then -Complex.I else 1) • ket (q3 a b (xor c (a && b))) := by
  set s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  have hs2 : s * s = (2 : ℂ)⁻¹ := sqrt2_inv_sq
  have hω2 : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * (Complex.exp (Complex.I * Real.pi / 4) * z) = Complex.I * z := by
    intro z; rw [← mul_assoc, omega_sq]
  have hωω' : ∀ z : ℂ, Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = z := by
    intro z
    calc Complex.exp (Complex.I * Real.pi / 4) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'ω : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z) = z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * (Complex.exp (Complex.I * Real.pi / 4) * z)
        = (-Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = (-Complex.I * Complex.I) * z := by rw [omega_sq]
      _ = z := by simp [Complex.I_mul_I]
  have hω'2 : ∀ z : ℂ, (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z) = -Complex.I * z := by
    intro z
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * ((-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * z)
        = ((Complex.I * Complex.I) * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4))) * z := by ring
      _ = ((-1) * Complex.I) * z := by rw [Complex.I_mul_I, omega_sq]
      _ = -Complex.I * z := by ring
  have hsplit : ccx3Mid =
      [.h 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.cnot 1 2 (by decide)] ++ tdg 2 ++ [.cnot 0 2 (by decide)] ++
      [.t 2] ++ [.h 2] := by simp [ccx3Mid, List.append_assoc]
  set α₀ : ℂ := if c then 0 else 1
  set β₀ : ℂ := if c then 1 else 0
  have hket : ket (q3 a b c) = ket3 a b α₀ β₀ := by cases c <;> simp [ket3, α₀, β₀]
  rw [hsplit, hket]
  simp only [circUnitary_append, act_mul]
  change act (circUnitary [.h 2]) (act (circUnitary [.t 2]) (act (circUnitary [.cnot 0 2 (by decide)])
    (act (circUnitary (tdg 2)) (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.t 2])
      (act (circUnitary [.cnot 0 2 (by decide)]) (act (circUnitary (tdg 2))
        (act (circUnitary [.cnot 1 2 (by decide)]) (act (circUnitary [.h 2])
          (ket3 a b α₀ β₀)))))))))) = _
  rw [ket3_h2, ket3_cnot12]
  cases b
  · rw [if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_neg Bool.false_ne_true, ket3_tdg2, ket3_cnot02,
        if_neg Bool.false_ne_true, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_neg Bool.false_ne_true,
        ket3_tdg2, hω'ω, ket3_cnot02, if_pos rfl, ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 true false (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
  · rw [if_pos rfl, ket3_tdg2, ket3_cnot02]
    cases a
    · rw [if_neg Bool.false_ne_true, ket3_t2, hωω',
        ket3_cnot12, if_pos rfl, ket3_tdg2, ket3_cnot02, if_neg Bool.false_ne_true,
        ket3_t2, hωω', ket3_h2]
      have h1 : s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = α₀ := by
        calc s * (s * (α₀ + β₀) + s * (α₀ - β₀)) = (s * s) * (2 * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * α₀) := by rw [hs2]
          _ = α₀ := by ring
      have h2 : s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = β₀ := by
        calc s * (s * (α₀ + β₀) - s * (α₀ - β₀)) = (s * s) * (2 * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (2 * β₀) := by rw [hs2]
          _ = β₀ := by ring
      change ket3 false true (s * (s * (α₀ + β₀) + s * (α₀ - β₀))) (s * (s * (α₀ + β₀) - s * (α₀ - β₀))) = _
      rw [h1, h2, ← hket]; simp
    · rw [if_pos rfl, ket3_t2, ket3_cnot12, if_pos rfl,
        ket3_tdg2, hω'2, ket3_cnot02, if_pos rfl, ket3_t2, hω2, ket3_h2]
      have h1 : s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))) = -Complex.I * β₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * β₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * β₀) := by rw [hs2]
          _ = -Complex.I * β₀ := by ring
      have h2 : s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀))) = -Complex.I * α₀ := by
        calc s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))
            = (s * s) * (-2 * Complex.I * α₀) := by ring
          _ = (2 : ℂ)⁻¹ * (-2 * Complex.I * α₀) := by rw [hs2]
          _ = -Complex.I * α₀ := by ring
      change ket3 true true (s * (-Complex.I * (s * (α₀ + β₀)) + Complex.I * (s * (α₀ - β₀))))
        (s * (-Complex.I * (s * (α₀ + β₀)) - Complex.I * (s * (α₀ - β₀)))) = _
      rw [h1, h2]; cases c <;> simp [ket3, α₀, β₀]

lemma act_ccx3_ket (q : Qubits 3) :
    act (circUnitary ccx3) (ket q) =
      ket (Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  rw [q3_eq_iff q]
  change act (circUnitary ccx3) (ket (q3 (q 0) (q 1) (q 2))) =
      ket (Function.update (q3 (q 0) (q 1) (q 2)) 2 (xor (q 2) (q 0 && q 1)))
  rw [update_q3_2]
  have hsplit : ccx3 =
      ccx3Mid ++ [.t 1] ++ [.cnot 0 1 (by decide)] ++ [.t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)] := by
    simp [ccx3, List.append_assoc]
  rw [hsplit]
  simp only [circUnitary_append, act_mul, act_ccx3Mid_ket]
  change act (circUnitary [.cnot 0 1 (by decide)]) (act (circUnitary (tdg 1))
    (act (circUnitary [.t 0]) (act (circUnitary [.cnot 0 1 (by decide)])
      (act (circUnitary [.t 1]) ((if q 0 && q 1 then -Complex.I else 1) •
        ket (q3 (q 0) (q 1) (xor (q 2) (q 0 && q 1)))))))) = _
  have hω1 : Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) = 1 := by
    calc Complex.exp (Complex.I * Real.pi / 4) * (-Complex.I * Complex.exp (Complex.I * Real.pi / 4))
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  have hω2 : (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    calc (-Complex.I * Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4)
        = -Complex.I * (Complex.exp (Complex.I * Real.pi / 4) * Complex.exp (Complex.I * Real.pi / 4)) := by ring
      _ = -Complex.I * Complex.I := by rw [omega_sq]
      _ = 1 := by simp [Complex.I_mul_I]
  cases h0 : q 0 <;> cases h1 : q 1
  · simp only [act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, one_smul, smul_smul, hω1]
  · simp only [act_smul, act_t_ket, act_cnot_ket, act_tdg_ket, q3_0, q3_1,
      update_q3_1, Bool.true_and, ↓reduceIte, Bool.xor_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, smul_smul, hω2, one_smul]

lemma circUnitary_ccx3 :
    circUnitary ccx3 =
      permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))) := by
  apply matrix_eq_of_act_ket; intro q; rw [act_ccx3_ket, act_permMat]

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i; have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]; congr 1; exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha; have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu; funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    refine Finset.sum_nbij' mkU (fun (u : Qubits n) (i : Fin k) => u (w i)) ?_ ?_ ?_ ?_ ?_
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u _; exact Finset.mem_univ _
    · intro v _; funext i; exact hmkU_w v i
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _; have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]; symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff : ((∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin m, b ∉ Set.range w → y (e b) = z (e b))) ↔
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) := by
    constructor
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · rcases hae with ⟨b, rfl⟩; exact h2 b fun ⟨i, hi⟩ => ha ⟨i, by simp [hi]⟩
      · exact h1 a hae
    · intro h
      refine ⟨fun a ha => h a fun ⟨i, hi⟩ => ha ⟨w i, by simpa using hi⟩, ?_⟩
      intro b hb; apply h (e b); rintro ⟨i, hi⟩; exact hb ⟨i, e.injective hi⟩
  have hc1 : (y ∘ e) ∘ w = y ∘ ⇑(w.trans e) := rfl
  have hc2 : (z ∘ e) ∘ w = z ∘ ⇑(w.trans e) := rfl
  by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
  · by_cases h2 : ∀ b : Fin m, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b
    · have h3 : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3, hc1, hc2]
    · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3]
  · have h3 : ¬ (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3]

lemma instrApp_mapInstr {m n : ℕ} (e : Fin m ↪ Fin n) (ins : Instr m) :
    embedOp (instrApp (mapInstr e ins)).gate.mat (instrApp (mapInstr e ins)).wires =
      embedOp (instrApp ins).gate.mat ((instrApp ins).wires.trans e) := by
  cases ins with
  | h i | s i | t i | x i => simp only [mapInstr, instrApp]; congr 1
  | cnot i j hij => simp only [mapInstr, instrApp]; congr 1; ext a; fin_cases a <;> rfl

lemma circUnitary_mapCirc {m n : ℕ} (e : Fin m ↪ Fin n) (c : List (Instr m)) :
    circUnitary (mapCirc e c) = embedOp (circUnitary c) e := by
  induction c with
  | nil => simp [mapCirc, circUnitary_nil, embedOp_one]
  | cons g c ih =>
    have hc1 : mapCirc e (g :: c) = [mapInstr e g] ++ mapCirc e c := rfl
    have hc2 : g :: c = [g] ++ c := rfl
    rw [hc1, hc2, circUnitary_append, circUnitary_append, ih, embedOp_mul]
    congr 1
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    rw [instrApp_mapInstr, ← embedOp_trans]

@[simp] lemma wire3_0 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 0 = i := rfl

@[simp] lemma wire3_1 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 1 = j := rfl

@[simp] lemma wire3_2 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    wire3 i j k hij hik hjk 2 = k := rfl

lemma embedOp_wire3_ccx {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    embedOp (permMat (fun q : Qubits 3 => Function.update q 2 (xor (q 2) (q 0 && q 1))))
        (wire3 i j k hij hik hjk) =
      permMat (fun q : Qubits n => Function.update q k (xor (q k) (q i && q j))) := by
  let e := wire3 i j k hij hik hjk
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z k (xor (z k) (z i && z j))
  · subst hy; rw [if_pos rfl, if_pos]
    · rw [if_pos]; funext a
      match a with
      | ⟨0, _⟩ => change Function.update z k (xor (z k) (z i && z j)) i = z i; exact Function.update_of_ne hik _ _
      | ⟨1, _⟩ => change Function.update z k (xor (z k) (z i && z j)) j = z j; exact Function.update_of_ne hjk _ _
      | ⟨2, _⟩ => change Function.update z k (xor (z k) (z i && z j)) k = xor (z k) (z i && z j); exact Function.update_self _ _ _
    · intro a ha; have hak : a ≠ k := fun heq => ha ⟨2, by rw [wire3_2, heq]⟩; simp [hak]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ e = Function.update (z ∘ e) 2 (xor ((z ∘ e) 2) ((z ∘ e) 0 && (z ∘ e) 1))
      · exfalso; apply hy; funext a
        by_cases hak : a = k
        · rw [hak]; simpa [e] using congrFun h2 2
        · by_cases hai : a = i
          · rw [hai, Function.update_of_ne hik]; simpa [e] using congrFun h2 0
          · by_cases haj : a = j
            · rw [haj, Function.update_of_ne hjk]; simpa [e] using congrFun h2 1
            · have ha_range : a ∉ Set.range e := by
                rintro ⟨⟨b, hb_lt⟩, hb⟩
                rcases b with _ | _ | _ | _
                · change wire3 i j k hij hik hjk 0 = a at hb; rw [wire3_0] at hb; exact hai hb.symm
                · change wire3 i j k hij hik hjk 1 = a at hb; rw [wire3_1] at hb; exact haj hb.symm
                · change wire3 i j k hij hik hjk 2 = a at hb; rw [wire3_2] at hb; exact hak hb.symm
                · omega
              simpa [hak] using h1 a ha_range
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

/-! ### Reversible `Op` engine on `ℕ → Bool` -/

@[simp] lemma evalOps_nil (s : ℕ → Bool) : evalOps [] s = s := rfl

@[simp] lemma evalOps_cons (op : Op) (ops : List Op) (s : ℕ → Bool) :
    evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl

@[simp] lemma evalOps_append (l₁ l₂ : List Op) (s : ℕ → Bool) :
    evalOps (l₁ ++ l₂) s = evalOps l₂ (evalOps l₁ s) := List.foldl_append

lemma evalOp_involutive {W : ℕ} {op : Op} (hv : ValidOp W op) (s : ℕ → Bool) :
    evalOp op (evalOp op s) = s := by
  funext k
  rcases hv with ⟨h0, _⟩ | ⟨h1, _, _, hne⟩ | ⟨h2, _, _, _, _, h13, h23⟩
  · simp only [evalOp, h0, ↓reduceIte]; by_cases hk : k = op.2.1 <;> simp [hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases hk : k = op.2.2.1
    · subst hk; simp only [Function.update_self, Function.update_of_ne hne]
      cases s op.2.1 <;> cases s op.2.2.1 <;> rfl
    · simp [hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases hk : k = op.2.2.2
    · subst hk; simp only [Function.update_self, Function.update_of_ne h13, Function.update_of_ne h23]
      cases s op.2.1 <;> cases s op.2.2.1 <;> cases s op.2.2.2 <;> rfl
    · simp [hk]

lemma evalOps_reverse {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) (s : ℕ → Bool) :
    evalOps ops.reverse (evalOps ops s) = s := by
  induction ops generalizing s with
  | nil => simp
  | cons op ops ih =>
    rw [List.reverse_cons, evalOps_append]
    have hs1 : evalOps (op :: ops) s = evalOps ops (evalOp op s) := rfl
    rw [hs1, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)) (evalOp op s), evalOps_cons, evalOps_nil]
    exact evalOp_involutive (hv op List.mem_cons_self) s

lemma evalOp_outside (op : Op) (s : ℕ → Bool) {k : ℕ} (hk : opTarget op ≠ k) :
    evalOp op s k = s k := by
  unfold evalOp
  split_ifs with h0 h1 h2
  · have hne : k ≠ op.2.1 := fun h => hk (by simp [opTarget, h0, h]); simp [hne]
  · have hne : k ≠ op.2.2.1 := fun h => hk (by simp [opTarget, h1, h]); simp [hne]
  · have hne : k ≠ op.2.2.2 := fun h => hk (by simp [opTarget, h2, h]); simp [hne]
  · rfl

lemma evalOps_unchanged (ops : List Op) (s : ℕ → Bool) {k : ℕ} (hk : ∀ op ∈ ops, opTarget op ≠ k) :
    evalOps ops s k = s k := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [evalOps_cons, ih (evalOp op s) (fun g hg => hk g (List.mem_cons_of_mem op hg))]
    exact evalOp_outside op s (hk op List.mem_cons_self)

lemma opAllWires_target {P : ℕ → Prop} {op : Op} (h : opAllWires P op) : P (opTarget op) := by
  rcases h with ⟨h0, h1⟩ | ⟨h1, _, h2⟩ | ⟨h2, _, _, h3⟩
  · simpa [opTarget, h0] using h1
  · simpa [opTarget, h1] using h2
  · simpa [opTarget, h2] using h3

lemma evalOp_congr_on (P : ℕ → Prop) {op : Op} (hp : opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOp op s₁ k = evalOp op s₂ k := by
  intro k hk
  rcases hp with ⟨h0, h1⟩ | ⟨h1, ha, hb⟩ | ⟨h2, ha, hb, hc⟩
  · simp only [evalOp, h0, ↓reduceIte]
    by_cases heq : k = op.2.1
    · subst heq; simp [hs _ hk]
    · simp [heq, hs k hk]
  · simp only [evalOp, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases heq : k = op.2.2.1
    · subst heq; simp [hs _ ha, hs _ hb]
    · simp [heq, hs k hk]
  · simp only [evalOp, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    by_cases heq : k = op.2.2.2
    · subst heq; simp [hs _ ha, hs _ hb, hs _ hc]
    · simp [heq, hs k hk]

lemma evalOps_congr_on (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k, P k → s₁ k = s₂ k) :
    ∀ k, P k → evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk; rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hp g (List.mem_cons_of_mem op hg))
      (evalOp_congr_on P (hp op List.mem_cons_self) hs) k hk

lemma evalOps_preserves_not (P : ℕ → Prop) (ops : List Op) (hp : ∀ op ∈ ops, opAllWires P op)
    (s : ℕ → Bool) : ∀ k, ¬ P k → evalOps ops s k = s k := by
  intro k hnk
  exact evalOps_unchanged ops s fun op hop heq => hnk (heq ▸ opAllWires_target (hp op hop))

lemma evalOps_bennett_at {W : ℕ} (outP : ℕ → Prop) (compOps copyOps : List Op) (s : ℕ → Bool)
    (hcompV : ∀ op ∈ compOps, ValidOp W op)
    (hcompW : ∀ op ∈ compOps, opAllWires (fun k => ¬ outP k) op)
    (hcopy_out : ∀ k, ¬ outP k → evalOps copyOps (evalOps compOps s) k = evalOps compOps s k) :
    (∀ k, ¬ outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k = s k) ∧
    (∀ k, outP k → evalOps (compOps ++ copyOps ++ compOps.reverse) s k =
      evalOps copyOps (evalOps compOps s) k) := by
  have hrevW : ∀ op ∈ compOps.reverse, opAllWires (fun k => ¬ outP k) op := fun op hop =>
    hcompW op (List.mem_reverse.mp hop)
  rw [evalOps_append, evalOps_append]
  constructor
  · intro k hk
    have hcongr := evalOps_congr_on (fun j => ¬ outP j) compOps.reverse hrevW hcopy_out k hk
    rw [hcongr, evalOps_reverse compOps hcompV s]
  · intro k hk
    exact evalOps_preserves_not (fun j => ¬ outP j) compOps.reverse hrevW _ k (not_not.mpr hk)

lemma expandOp_length_le (W : ℕ) (op : Op) : (expandOp W op).length ≤ 24 := by
  unfold expandOp; split_ifs; all_goals simp [mapCirc, ccx3_length_eq]

lemma compileOps_length_le (W : ℕ) (ops : List Op) :
    (compileOps W ops).length ≤ 24 * ops.length := by
  induction ops with
  | nil => simp [compileOps]
  | cons op ops ih =>
    simp only [compileOps, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := expandOp_length_le W op
    have h2 : (ops.flatMap (expandOp W)).length ≤ 24 * ops.length := ih
    omega

@[simp] lemma ofInf_toInf {W : ℕ} (q : Qubits W) : ofInf (toInf q) = q := by
  funext i; simp [ofInf, toInf, i.isLt]

lemma toInf_ofInf_agree {W : ℕ} (s : ℕ → Bool) : ∀ k < W, toInf (ofInf s : Qubits W) k = s k := by
  intro k hk; simp [toInf, ofInf, hk]

lemma evalOp_agree {W : ℕ} {op : Op} (hv : ValidOp W op) {s₁ s₂ : ℕ → Bool}
    (hs : ∀ k < W, s₁ k = s₂ k) : ∀ k < W, evalOp op s₁ k = evalOp op s₂ k := by
  have hop : opAllWires (fun k => k < W) op := by
    rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, _⟩ | ⟨h2, ha, hb, hc, _, _, _⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h1, ha, hb⟩)
    · exact Or.inr (Or.inr ⟨h2, ha, hb, hc⟩)
  exact evalOp_congr_on (fun k => k < W) hop hs

lemma evalOps_agree {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op)
    {s₁ s₂ : ℕ → Bool} (hs : ∀ k < W, s₁ k = s₂ k) :
    ∀ k < W, evalOps ops s₁ k = evalOps ops s₂ k := by
  induction ops generalizing s₁ s₂ with
  | nil => exact hs
  | cons op ops ih =>
    intro k hk; rw [evalOps_cons, evalOps_cons]
    exact ih (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (evalOp_agree (hv op List.mem_cons_self) hs) k hk

lemma circUnitary_expandOp {W : ℕ} {op : Op} (hv : ValidOp W op) :
    circUnitary (expandOp W op) = permMat (fun q : Qubits W => ofInf (evalOp op (toInf q))) := by
  rcases hv with ⟨h0, h1⟩ | ⟨h1, ha, hb, hne⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
  · simp only [expandOp, h0, ↓reduceIte, ↓reduceDIte, h1, instr_x_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h0, ↓reduceIte, Function.update_apply]
    by_cases ha' : a.val = op.2.1
    · have : a = ⟨op.2.1, h1⟩ := Fin.ext ha'; subst this; simp [h1]
    · have : a ≠ ⟨op.2.1, h1⟩ := fun h => ha' (congrArg Fin.val h); simp [ha', this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_pos h1, dif_pos ⟨ha, hb, hne⟩, instr_cnot_unitary]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.1
    · have : a = ⟨op.2.2.1, hb⟩ := Fin.ext h; subst this; simp [ha, hb]
    · have : a ≠ ⟨op.2.2.1, hb⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this, a.isLt]
  · rw [expandOp, if_neg (by omega), if_neg (by omega), if_pos h2,
      dif_pos ⟨ha, hb, hc, h12, h13, h23⟩, circUnitary_mapCirc, circUnitary_ccx3, embedOp_wire3_ccx]
    refine congrArg (permMat : (Qubits W → Qubits W) → Matrix (Qubits W) (Qubits W) ℂ) ?_
    funext q a; simp only [ofInf, toInf, evalOp, h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, Function.update_apply]
    by_cases h : a.val = op.2.2.2
    · have : a = ⟨op.2.2.2, hc⟩ := Fin.ext h; subst this; simp [ha, hb, hc]
    · have : a ≠ ⟨op.2.2.2, hc⟩ := fun h' => h (congrArg Fin.val h'); simp [h, this, a.isLt]

lemma circUnitary_compileOps {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    circUnitary (compileOps W ops) = permMat (fun q : Qubits W => ofInf (evalOps ops (toInf q))) := by
  induction ops with
  | nil =>
    simp only [compileOps, List.flatMap_nil, circUnitary_nil, evalOps_nil, ofInf_toInf]
    ext y z; simp [permMat, Matrix.one_apply]
  | cons op ops ih =>
    have hc : compileOps W (op :: ops) = expandOp W op ++ compileOps W ops := rfl
    rw [hc, circUnitary_append, ih (fun g hg => hv g (List.mem_cons_of_mem op hg)),
      circUnitary_expandOp (hv op List.mem_cons_self), permMat_mul]
    congr 1; funext q i; simp only [Function.comp_apply, ofInf]
    exact evalOps_agree ops (fun g hg => hv g (List.mem_cons_of_mem op hg))
      (toInf_ofInf_agree (evalOp op (toInf q))) i.val i.isLt

lemma natBits_getElem?_getD (n i : ℕ) : n.bits[i]?.getD false = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    cases i with
    | zero =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp
    | succ i =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp [ih i, Nat.testBit_bit_succ]

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]

lemma rangeFuel_eq_range {N n : ℕ} (hn : n ≤ N) :
    rangeFuel (List.range N) n = List.range n := filter_range_lt_eq hn

lemma cnotCopyOps_valid {W N src dst len : ℕ} (hN : len ≤ N) (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ cnotCopyOps (List.range N) src dst len, ValidOp W op := by
  intro op hop
  simp only [cnotCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opCnot]
  exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma ctrlCopyOps_valid {W N ctrl src dst len : ℕ} (hN : len ≤ N) (hc : ctrl < W)
    (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ ctrlCopyOps (List.range N) ctrl src dst len, ValidOp W op := by
  intro op hop
  simp only [ctrlCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opCcx]
  exact Or.inr (Or.inr ⟨rfl, hc, by omega, by omega, by omega, by omega, by omega⟩)

lemma ctrlCopyInvOps_valid {W N ctrl src dst len : ℕ} (hN : len ≤ N) (hc : ctrl < W)
    (hs : src + len ≤ W) (hd : dst + len ≤ W)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) :
    ∀ op ∈ ctrlCopyInvOps (List.range N) ctrl src dst len, ValidOp W op := by
  intro op hop
  simp only [ctrlCopyInvOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h1) | rfl
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_valid hN hc hs hd hc1 hc2 hdisj op h1
  · exact Or.inl ⟨rfl, hc⟩

lemma swapRangeOps_valid {W N a b len : ℕ} (hN : len ≤ N) (ha : a + len ≤ W) (hb : b + len ≤ W)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) :
    ∀ op ∈ swapRangeOps (List.range N) a b len, ValidOp W op := by
  intro op hop
  simp only [swapRangeOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl⟩ <;> dsimp only [ValidOp, opCnot]
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma initConstOps_valid {W N dst val len : ℕ} (hN : len ≤ N) (h : dst + len ≤ W) :
    ∀ op ∈ initConstOps (List.range N) dst val len, ValidOp W op := by
  intro op hop
  simp only [initConstOps, rangeFuel_eq_range hN, List.mem_map, List.mem_filter, List.mem_range] at hop
  rcases hop with ⟨i, ⟨hi, _⟩, rfl⟩
  dsimp only [ValidOp, opX]
  exact Or.inl ⟨rfl, by omega⟩

lemma flipRangeOps_valid {W N dst len : ℕ} (hN : len ≤ N) (h : dst + len ≤ W) :
    ∀ op ∈ flipRangeOps (List.range N) dst len, ValidOp W op := by
  intro op hop
  simp only [flipRangeOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩
  dsimp only [ValidOp, opX]
  exact Or.inl ⟨rfl, by omega⟩

lemma rippleAddOps_valid {W N a b d c len : ℕ} (hN : len ≤ N)
    (ha : a + len ≤ W) (hb : b + len ≤ W) (hd : d + len ≤ W) (hc : c + len + 1 ≤ W)
    (hab : a + len ≤ b ∨ b + len ≤ a) (had : a + len ≤ d ∨ d + len ≤ a)
    (hac : a + len ≤ c ∨ c + len + 1 ≤ a) (hbd : b + len ≤ d ∨ d + len ≤ b)
    (hbc : b + len ≤ c ∨ c + len + 1 ≤ b) (hdc : d + len ≤ c ∨ c + len + 1 ≤ d) :
    ∀ op ∈ rippleAddOps (List.range N) a b d c len, ValidOp W op := by
  intro op hop
  simp only [rippleAddOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩ <;> dsimp only [ValidOp, opCnot, opCcx]
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega⟩)

lemma cnotCopyOps_eval {N src dst len : ℕ} (hN : len ≤ N)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (cnotCopyOps (List.range N) src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (s (src + (k - dst))) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opCnot (src + i) (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (s (src + (k - dst))) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have hsrc : ¬ (dst ≤ src + m ∧ src + m < dst + m) := by omega
        have hin : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_pos hin, if_neg hsrc, if_neg (fun h => hlt h.2), show dst + m - dst = m by omega]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [cnotCopyOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma ctrlCopyOps_eval {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (_hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (ctrlCopyOps (List.range N) ctrl src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (s ctrl && s (src + (k - dst))) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opCcx ctrl (src + i) (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (s ctrl && s (src + (k - dst))) else s k := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst, hst, hst]
        have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have hctrl : ¬ (dst ≤ ctrl ∧ ctrl < dst + m) := by omega
        have hsrc : ¬ (dst ≤ src + m ∧ src + m < dst + m) := by omega
        have hin : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_pos hin, if_neg hctrl, if_neg hsrc, if_neg (fun h => hlt h.2), show dst + m - dst = m by omega]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [ctrlCopyOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma ctrlCopyInvOps_eval {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc1 : ctrl < src ∨ src + len ≤ ctrl) (hc2 : ctrl < dst ∨ dst + len ≤ ctrl)
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (s : ℕ → Bool) :
    ∀ k, evalOps (ctrlCopyInvOps (List.range N) ctrl src dst len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (!(s ctrl) && s (src + (k - dst))) else s k := by
  intro k
  simp only [ctrlCopyInvOps, evalOps_append, evalOps_cons, evalOps_nil]
  have hmid := ctrlCopyOps_eval hN hc1 hc2 hdisj (evalOp (opX ctrl) s)
  simp only [evalOp, opX, ↓reduceIte, Function.update_apply] at hmid ⊢
  by_cases hk : k = ctrl
  · rw [hk, if_pos rfl, hmid]
    have hnc : ¬ (dst ≤ ctrl ∧ ctrl < dst + len) := by omega
    rw [if_neg hnc, if_neg hnc, if_pos rfl]; cases s ctrl <;> rfl
  · rw [if_neg hk, hmid]
    have hcc : ∀ i, i < len → src + i ≠ ctrl := by intro i hi; omega
    by_cases hrange : dst ≤ k ∧ k < dst + len
    · have hcneq : src + (k - dst) ≠ ctrl := hcc (k - dst) (by omega)
      rw [if_pos hrange, if_pos hrange, if_neg hk, if_neg hcneq]
    · rw [if_neg hrange, if_neg hrange, if_neg hk]

lemma swapRangeOps_eval {N a b len : ℕ} (hN : len ≤ N)
    (hdisj : a + len ≤ b ∨ b + len ≤ a) (s : ℕ → Bool) :
    ∀ k, evalOps (swapRangeOps (List.range N) a b len) s k =
      if a ≤ k ∧ k < a + len then s (b + (k - a))
      else if b ≤ k ∧ k < b + len then s (a + (k - b))
      else s k := by
  have hstep : ∀ (i : ℕ) (_hi : i < len) (st : ℕ → Bool) k,
      evalOps [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)] st k =
        if k = a + i then st (b + i) else if k = b + i then st (a + i) else st k := by
    intro i hi st k
    have hne : a + i ≠ b + i := by omega
    simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      Function.update_apply]
    by_cases ha : k = a + i
    · rw [ha]; simp only [↓reduceIte, hne]; cases st (b + i) <;> cases st (a + i) <;> rfl
    · by_cases hb : k = b + i
      · rw [hb]; have hba : b + i ≠ a + i := hne.symm
        simp only [↓reduceIte, hba, hne]; cases st (b + i) <;> cases st (a + i) <;> rfl
      · simp only [if_neg ha, if_neg hb]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])) s k =
        if a ≤ k ∧ k < a + m then s (b + (k - a))
        else if b ≤ k ∧ k < b + m then s (a + (k - b))
        else s k := by
    intro m hm; induction m with
    | zero => intro k; simp; split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      rw [hstep m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)]
      have hst := ih (Nat.le_of_lt hm); rw [hst, hst, hst]
      by_cases hka : k = a + m
      · rw [hka]
        have h1 : a ≤ a + m ∧ a + m < a + (m + 1) := by omega
        have h2 : ¬ (a ≤ b + m ∧ b + m < a + m) := by omega
        have h3 : ¬ (b ≤ b + m ∧ b + m < b + m) := by omega
        rw [if_pos rfl, if_pos h1, if_neg h2, if_neg h3]; congr 1; omega
      · by_cases hkb : k = b + m
        · rw [hkb]; have hna0 : b + m ≠ a + m := by omega
          have h1 : ¬ (a ≤ b + m ∧ b + m < a + (m + 1)) := by omega
          have h2 : b ≤ b + m ∧ b + m < b + (m + 1) := by omega
          have h3 : ¬ (a ≤ a + m ∧ a + m < a + m) := by omega
          have h4 : ¬ (b ≤ a + m ∧ a + m < b + m) := by omega
          rw [if_neg hna0, if_pos rfl, if_neg h1, if_pos h2, if_neg h3, if_neg h4]; congr 1; omega
        · rw [if_neg hka, if_neg hkb]; split_ifs <;> first | (congr 1; omega) | rfl
  intro k; simpa [swapRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma initConstOps_eval {N dst val len : ℕ} (hN : len ≤ N) (s : ℕ → Bool) :
    ∀ k, evalOps (initConstOps (List.range N) dst val len) s k =
      if dst ≤ k ∧ k < dst + len then xor (s k) (val.testBit (k - dst)) else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps (((List.range m).filter (fun i => val.bits[i]?.getD false)).map (fun i => opX (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then xor (s k) (val.testBit (k - dst)) else s k := by
    intro m hm; induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      have hst := ih (Nat.le_of_lt hm)
      cases hbit : val.bits[m]?.getD false
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; rw [hst]
        by_cases hkm : k = dst + m
        · rw [hkm]; have htb : val.testBit m = false := by rw [← natBits_getElem?_getD, hbit]
          have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
          have h2 : ¬ (dst ≤ dst + m ∧ dst + m < dst + m) := by omega
          rw [if_neg h2, if_pos h1, show dst + m - dst = m by omega, htb, Bool.xor_false]
        · split_ifs <;> first | rfl | omega
      · simp only [↓reduceIte, List.map_append, List.map_singleton, evalOps_append, evalOps_cons,
          evalOps_nil, evalOp, opX, Function.update_apply]
        by_cases hkm : k = dst + m
        · rw [hkm, if_pos rfl, hst]; have htb : val.testBit m = true := by rw [← natBits_getElem?_getD, hbit]
          have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
          have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
          rw [if_neg (fun h => hlt h.2), if_pos h1, show dst + m - dst = m by omega, htb, Bool.xor_true]
        · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [initConstOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma flipRangeOps_eval {N dst len : ℕ} (hN : len ≤ N) (s : ℕ → Bool) :
    ∀ k, evalOps (flipRangeOps (List.range N) dst len) s k =
      if dst ≤ k ∧ k < dst + len then !s k else s k := by
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).map (fun i => opX (dst + i))) s k =
        if dst ≤ k ∧ k < dst + m then !s k else s k := by
    intro m hm; induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k; rw [List.range_succ, List.map_append, List.map_singleton, evalOps_append, evalOps_cons, evalOps_nil]
      have hst := ih (Nat.le_of_lt hm)
      simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
      by_cases hkm : k = dst + m
      · rw [hkm, if_pos rfl, hst]; have hlt : ¬ (dst + m < dst + m) := Nat.lt_irrefl _
        have h1 : dst ≤ dst + m ∧ dst + m < dst + (m + 1) := by omega
        rw [if_neg (fun h => hlt h.2), if_pos h1]
      · rw [if_neg hkm, hst]; split_ifs <;> first | rfl | omega
  intro k; simpa [flipRangeOps, rangeFuel_eq_range hN] using haux len le_rfl k

lemma rippleAdd_bit_carry (x y : ℕ) (cin : Bool) (i : ℕ) :
    let tot := x + y + cin.toNat
    let c := fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)
    tot.testBit i = xor (xor (x.testBit i) (y.testBit i)) (c i) ∧
    c (i + 1) = xor (x.testBit i && y.testBit i) (xor (x.testBit i) (y.testBit i) && c i) := by
  intro tot c
  set r := x % 2 ^ i + y % 2 ^ i + cin.toNat
  have hx : x % 2 ^ (i + 1) = x % 2 ^ i + (x.testBit i).toNat * 2 ^ i := by
    rw [Nat.mod_pow_succ]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  have hy : y % 2 ^ (i + 1) = y % 2 ^ i + (y.testBit i).toNat * 2 ^ i := by
    rw [Nat.mod_pow_succ]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with h | h <;> simp [h]
  have hdiv : tot / 2 ^ i = x / 2 ^ i + y / 2 ^ i + (r / 2 ^ i) := by
    have hxt := Nat.div_add_mod x (2 ^ i)
    have hyt := Nat.div_add_mod y (2 ^ i)
    have hsum : tot = r + (x / 2 ^ i + y / 2 ^ i) * 2 ^ i := by dsimp [tot, r]; linarith
    rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
  have htb : ∀ n : ℕ, n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
    intro n; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]
  have hrbnd : r < 2 * 2 ^ i := by
    have h1 := Nat.mod_lt x (Nat.two_pow_pos i)
    have h2 := Nat.mod_lt y (Nat.two_pow_pos i)
    dsimp [r]; cases cin <;> simp <;> omega
  have hci : c i = decide (r / 2 ^ i = 1) := by
    dsimp [c]; change decide (2 ^ i ≤ r) = decide (r / 2 ^ i = 1)
    by_cases hle : 2 ^ i ≤ r
    · have hdiv1 : r / 2 ^ i = 1 := Nat.div_eq_of_lt_le (by omega) (by simpa [two_mul] using hrbnd)
      rw [decide_eq_true hle, decide_eq_true hdiv1]
    · have hdiv0 : r / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [decide_eq_false hle, decide_eq_false (by omega)]
  have htot_bit : tot.testBit i = xor (xor (x.testBit i) (y.testBit i)) (c i) := by
    rw [htb tot, htb x, htb y, hci, hdiv]
    have hrl : r / 2 ^ i < 2 := Nat.div_lt_of_lt_mul (mul_comm 2 (2 ^ i) ▸ hrbnd)
    have hrl01 : r / 2 ^ i = 0 ∨ r / 2 ^ i = 1 := by
      rcases h : r / 2 ^ i with _ | _ | n <;> simp_all
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with hx0 | hx0 <;>
      rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with hy0 | hy0 <;>
      rcases hrl01 with hrl_eq | hrl_eq <;>
      (rw [Nat.add_mod, Nat.add_mod (x / 2 ^ i), hx0, hy0, hrl_eq]; simp)
  refine ⟨htot_bit, ?_⟩
  dsimp [c]
  have hr2 : x % 2 ^ (i + 1) + y % 2 ^ (i + 1) + cin.toNat =
      r + ((x.testBit i).toNat + (y.testBit i).toNat) * 2 ^ i := by rw [hx, hy]; dsimp [r]; ring
  rw [hr2, Nat.pow_succ']; have hr_def : x % 2 ^ i + y % 2 ^ i + cin.toNat = r := rfl; rw [hr_def]
  by_cases hci_b : 2 ^ i ≤ r <;> cases hbx : x.testBit i <;> cases hby : y.testBit i
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul]; rw [decide_eq_false (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.one_mul]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.one_mul]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_true]; rw [decide_eq_true (by omega), decide_eq_true hci_b]; rfl
  · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.one_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.one_mul]; rw [decide_eq_false (by omega), decide_eq_false hci_b]; rfl
  · simp only [Bool.toNat_true]; rw [decide_eq_true (by omega), decide_eq_false hci_b]; rfl

lemma rippleAddOps_eval {N a b d c len : ℕ} (hN : len ≤ N)
    (_hab : a + len ≤ b ∨ b + len ≤ a) (had : a + len ≤ d ∨ d + len ≤ a)
    (hac : a + len ≤ c ∨ c + len + 1 ≤ a) (hbd : b + len ≤ d ∨ d + len ≤ b)
    (hbc : b + len ≤ c ∨ c + len + 1 ≤ b) (hdc : d + len ≤ c ∨ c + len + 1 ≤ d)
    (x y : ℕ) (cin : Bool) (s : ℕ → Bool)
    (ha_val : ∀ i < len, s (a + i) = x.testBit i)
    (hb_val : ∀ i < len, s (b + i) = y.testBit i)
    (hd_zero : ∀ i < len, s (d + i) = false)
    (hc_zero : s c = cin ∧ ∀ i < len, s (c + i + 1) = false) :
    ∀ k, evalOps (rippleAddOps (List.range N) a b d c len) s k =
      if d ≤ k ∧ k < d + len then (x + y + cin.toNat).testBit (k - d)
      else if c + 1 ≤ k ∧ k < c + len + 1 then
        decide (2 ^ (k - c) ≤ x % 2 ^ (k - c) + y % 2 ^ (k - c) + cin.toNat)
      else s k := by
  let carry := fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)
  have hcarry0 : carry 0 = cin := by cases cin <;> simp [carry, Nat.mod_one]
  have haux : ∀ m ≤ len, ∀ k,
      evalOps ((List.range m).flatMap (fun i =>
        [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
         opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
         opCnot (c + i) (d + i)])) s k =
        if d ≤ k ∧ k < d + m then (x + y + cin.toNat).testBit (k - d)
        else if c + 1 ≤ k ∧ k < c + m + 1 then carry (k - c)
        else s k := by
    intro m hm; induction m with
    | zero => intro k; simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; split_ifs <;> first | rfl | omega
    | succ m ih =>
      intro k; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      obtain ⟨st, hst_def⟩ : ∃ st', evalOps ((List.range m).flatMap (fun i =>
        [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
         opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
         opCnot (c + i) (d + i)])) s = st' := ⟨_, rfl⟩
      rw [hst_def]
      have hst : ∀ j, st j =
          if d ≤ j ∧ j < d + m then (x + y + cin.toNat).testBit (j - d)
          else if c + 1 ≤ j ∧ j < c + m + 1 then carry (j - c)
          else s j := by rw [← hst_def]; exact ih (Nat.le_of_lt hm)
      have hm_lt : m < len := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have h_am : st (a + m) = x.testBit m := by rw [hst]; split_ifs <;> first | omega | exact ha_val m hm_lt
      have h_bm : st (b + m) = y.testBit m := by rw [hst]; split_ifs <;> first | omega | exact hb_val m hm_lt
      have h_dm : st (d + m) = false := by rw [hst]; split_ifs <;> first | omega | exact hd_zero m hm_lt
      have h_cm : st (c + m) = carry m := by
        rw [hst]; cases m with
        | zero => rw [if_neg (by omega), if_neg (by omega), Nat.add_zero, hc_zero.1, hcarry0]
        | succ m' => rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
      have h_cm1 : st (c + m + 1) = false := by rw [hst]; split_ifs <;> first | omega | exact hc_zero.2 m hm_lt
      have hbc_step := rippleAdd_bit_carry x y cin m
      have hne_ad : a + m ≠ d + m := by omega
      have hne_bd : b + m ≠ d + m := by omega
      have hne_cd : c + m ≠ d + m := by omega
      have hne_ac : a + m ≠ c + m + 1 := by omega
      have hne_bc : b + m ≠ c + m + 1 := by omega
      have hne_dc : d + m ≠ c + m + 1 := by omega
      have hne_cc : c + m ≠ c + m + 1 := by omega
      simp only [evalOps_cons, evalOps_nil, evalOp, opCnot, opCcx, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        Function.update_apply]
      by_cases hkd : k = d + m
      · rw [hkd]; simp only [↓reduceIte, hne_bd, hne_cd, hne_dc, hne_cc, h_dm, h_am, h_bm, h_cm]
        have h1 : d ≤ d + m ∧ d + m < d + (m + 1) := by omega
        rw [if_pos h1, show d + m - d = m by omega, hbc_step.1]
        change (false ^^ x.testBit m ^^ y.testBit m ^^ carry m) = (x.testBit m ^^ y.testBit m ^^ carry m)
        cases x.testBit m <;> cases y.testBit m <;> cases carry m <;> rfl
      · by_cases hkc1 : k = c + m + 1
        · rw [hkc1]; simp only [↓reduceIte, hne_ad, hne_bd, hne_cd, hne_dc, hne_dc.symm, hne_cc,
            h_dm, h_am, h_bm, h_cm, h_cm1]
          have h1 : ¬ (d ≤ c + m + 1 ∧ c + m + 1 < d + (m + 1)) := by omega
          have h2 : c + 1 ≤ c + m + 1 ∧ c + m + 1 < c + (m + 1) + 1 := by omega
          rw [if_neg h1, if_pos h2, show c + m + 1 - c = m + 1 by omega]
          change _ = (fun j => decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j + cin.toNat)) (m + 1)
          rw [hbc_step.2]
          change (false ^^ x.testBit m && y.testBit m ^^ (false ^^ x.testBit m ^^ y.testBit m) && carry m) =
            (x.testBit m && y.testBit m ^^ (x.testBit m ^^ y.testBit m) && carry m)
          cases x.testBit m <;> cases y.testBit m <;> cases carry m <;> rfl
        · simp only [hkd, hkc1, ↓reduceIte]; rw [hst]; split_ifs <;> first | (congr 1; omega) | rfl
  intro k; simpa [rippleAddOps, rangeFuel_eq_range hN, carry] using haux len le_rfl k

lemma cnotCopyOps_wires {P : ℕ → Prop} {N src dst len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ cnotCopyOps (List.range N) src dst len, opAllWires P op := by
  intro op hop; simp only [cnotCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2⟩)

lemma ctrlCopyOps_wires {P : ℕ → Prop} {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ ctrlCopyOps (List.range N) ctrl src dst len, opAllWires P op := by
  intro op hop; simp only [ctrlCopyOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inr (Or.inr ⟨rfl, hc, (h i hi).1, (h i hi).2⟩)

lemma ctrlCopyInvOps_wires {P : ℕ → Prop} {N ctrl src dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (h : ∀ i < len, P (src + i) ∧ P (dst + i)) :
    ∀ op ∈ ctrlCopyInvOps (List.range N) ctrl src dst len, opAllWires P op := by
  intro op hop; simp only [ctrlCopyInvOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with (rfl | h1) | rfl
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_wires hN hc h op h1
  · exact Or.inl ⟨rfl, hc⟩

lemma initConstOps_wires {P : ℕ → Prop} {N dst val len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (dst + i)) :
    ∀ op ∈ initConstOps (List.range N) dst val len, opAllWires P op := by
  intro op hop; simp only [initConstOps, rangeFuel_eq_range hN, List.mem_map, List.mem_filter, List.mem_range] at hop
  rcases hop with ⟨i, ⟨hi, _⟩, rfl⟩; exact Or.inl ⟨rfl, h i hi⟩

lemma flipRangeOps_wires {P : ℕ → Prop} {N dst len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (dst + i)) :
    ∀ op ∈ flipRangeOps (List.range N) dst len, opAllWires P op := by
  intro op hop; simp only [flipRangeOps, rangeFuel_eq_range hN, List.mem_map, List.mem_range] at hop
  rcases hop with ⟨i, hi, rfl⟩; exact Or.inl ⟨rfl, h i hi⟩

lemma rippleAddOps_wires {P : ℕ → Prop} {N a b d c len : ℕ} (hN : len ≤ N)
    (h : ∀ i < len, P (a + i) ∧ P (b + i) ∧ P (d + i) ∧ P (c + i) ∧ P (c + i + 1)) :
    ∀ op ∈ rippleAddOps (List.range N) a b d c len, opAllWires P op := by
  intro op hop
  simp only [rippleAddOps, rangeFuel_eq_range hN, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).1, (h i hi).2.2.1⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2.1, (h i hi).2.2.1⟩)
  · exact Or.inr (Or.inr ⟨rfl, (h i hi).1, (h i hi).2.1, (h i hi).2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨rfl, (h i hi).2.2.1, (h i hi).2.2.2.1, (h i hi).2.2.2.2⟩)
  · exact Or.inr (Or.inl ⟨rfl, (h i hi).2.2.2.1, (h i hi).2.2.1⟩)

lemma testBit_two_pow_add (u L i : ℕ) (hi : i < L) :
    (2 ^ L + u).testBit i = u.testBit i := by
  have h1 : ((2 ^ L + u) % 2 ^ L).testBit i = (decide (i < L) && (2 ^ L + u).testBit i) :=
    Nat.testBit_mod_two_pow (2 ^ L + u) L i
  have h2 : (u % 2 ^ L).testBit i = (decide (i < L) && u.testBit i) :=
    Nat.testBit_mod_two_pow u L i
  rw [Nat.add_mod_left] at h1
  rw [h1, decide_eq_true hi, Bool.true_and] at h2
  exact h2

lemma testBit_two_pow_sub_one_sub (L y i : ℕ) (hy : y < 2 ^ L) (hi : i < L) :
    (2 ^ L - 1 - y).testBit i = !y.testBit i := by
  induction L generalizing y i with
  | zero => omega
  | succ L ih =>
    have hy_div : y / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hy; omega)
    have hsub_eq : 2 ^ (L + 1) - 1 - y = 2 * (2 ^ L - 1 - y / 2) + (1 - y % 2) := by
      have hpow1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow; rw [Nat.pow_succ']; omega
    rw [hsub_eq]; cases i with
    | zero => rw [Nat.testBit_zero, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1 <;> simp_all
    | succ i =>
      have hi' : i < L := Nat.lt_of_succ_lt_succ hi
      have hdiv_sub : (2 * (2 ^ L - 1 - y / 2) + (1 - y % 2)) / 2 = 2 ^ L - 1 - y / 2 := by
        rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
        · simp [hy0]; omega
        · simp [hy1]
      rw [Nat.testBit_succ, hdiv_sub, Nat.testBit_succ]; exact ih (y / 2) i hy_div hi'

lemma modReduceComp_valid {W N sOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W) (hdisj : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff) :
    ∀ op ∈ modReduceComp (List.range N) sOff scr K L, ValidOp W op := by
  intro op hop; rw [modReduceComp, List.mem_append] at hop
  rcases hop with h1 | h2
  · exact initConstOps_valid hN (by omega) op h1
  · exact rippleAddOps_valid hN hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2

lemma modReduceOps_valid {W N xDst sOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (hx : xDst + L ≤ W) (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W)
    (hxs : xDst + L ≤ sOff ∨ sOff + L ≤ xDst) (hxscr : xDst + L ≤ scr ∨ scr + 3 * L + 1 ≤ xDst)
    (hsscr : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff) :
    ∀ op ∈ modReduceOps (List.range N) xDst sOff scr K L, ValidOp W op := by
  intro op hop; simp only [modReduceOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modReduceComp_valid hN hL hs hscr hsscr op h1
  · rw [modReduceCopy, List.mem_append] at h2; rcases h2 with h2a | h2b
    · exact ctrlCopyOps_valid hN (by omega) (by omega) hx (by omega) (by omega) (by omega) op h2a
    · exact ctrlCopyInvOps_valid hN (by omega) hs hx (by omega) (by omega) hxs.symm op h2b
  · exact modReduceComp_valid hN hL hs hscr hsscr op h3

lemma modReduceOps_eval {W N xDst sOff scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (_hx : xDst + L ≤ W) (hs : sOff + L ≤ W) (hscr : scr + 3 * L + 1 ≤ W)
    (hxs : xDst + L ≤ sOff ∨ sOff + L ≤ xDst) (hxscr : xDst + L ≤ scr ∨ scr + 3 * L + 1 ≤ xDst)
    (hsscr : sOff + L ≤ scr ∨ scr + 3 * L + 1 ≤ sOff)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (v : ℕ) (hv : v < 2 * M)
    (s : ℕ → Bool) (hs_val : ∀ i < L, s (sOff + i) = v.testBit i) (hscr_zero : ∀ j < 3 * L + 1, s (scr + j) = false) :
    (∀ k, ¬ (xDst ≤ k ∧ k < xDst + L) → evalOps (modReduceOps (List.range N) xDst sOff scr K L) s k = s k) ∧
    (∀ k, xDst ≤ k ∧ k < xDst + L → evalOps (modReduceOps (List.range N) xDst sOff scr K L) s k = xor (s k) ((v % M).testBit (k - xDst))) := by
  let outP := fun k => xDst ≤ k ∧ k < xDst + L
  have hcompV : ∀ op ∈ modReduceComp (List.range N) sOff scr K L, ValidOp W op := modReduceComp_valid hN hL hs hscr hsscr
  have hcompW : ∀ op ∈ modReduceComp (List.range N) sOff scr K L, opAllWires (fun k => ¬ outP k) op := by
    intro op hop; rw [modReduceComp, List.mem_append] at hop; rcases hop with h1 | h2
    · exact initConstOps_wires hN (fun i hi => by dsimp [outP]; omega) op h1
    · exact rippleAddOps_wires hN (fun i hi => by dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) op h2
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (initConstOps (List.range N) scr K L) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + L then xor (s k) (K.testBit (k - scr)) else s k := by
    rw [← hs1_def]; exact initConstOps_eval hN s
  have hs1_sOff : ∀ i < L, s1 (sOff + i) = v.testBit i := fun i hi => by rw [hs1, if_neg (by omega)]; exact hs_val i hi
  have hs1_K : ∀ i < L, s1 (scr + i) = K.testBit i := fun i hi => by
    rw [hs1, if_pos (by omega), hscr_zero i (by omega), show scr + i - scr = i by omega, Bool.false_xor]
  have hs1_diff : ∀ i < L, s1 (scr + L + i) = false := fun i hi => by
    rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (L + i) (by omega)
  have hs1_c : s1 (scr + 2 * L) = false ∧ ∀ i < L, s1 (scr + 2 * L + i + 1) = false :=
    ⟨by rw [hs1, if_neg (by omega)]; exact hscr_zero (2 * L) (by omega),
     fun i hi => by rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + i + 1) (by omega)⟩
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (modReduceComp (List.range N) sOff scr K L) s = s2 := ⟨_, rfl⟩
  have hs2_eval : ∀ k, s2 k =
      if scr + L ≤ k ∧ k < scr + L + L then (v + K + (false : Bool).toNat).testBit (k - (scr + L))
      else if scr + 2 * L + 1 ≤ k ∧ k < scr + 2 * L + L + 1 then
        decide (2 ^ (k - (scr + 2 * L)) ≤ v % 2 ^ (k - (scr + 2 * L)) + K % 2 ^ (k - (scr + 2 * L)) + (false : Bool).toNat)
      else s1 k := by
    rw [← hs2_def, modReduceComp, evalOps_append, hs1_def]
    exact rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v K false s1 hs1_sOff hs1_K hs1_diff hs1_c
  have hcopy_eval : ∀ k, evalOps (modReduceCopy (List.range N) xDst sOff scr L) s2 k =
      if xDst ≤ k ∧ k < xDst + L then xor (s k) ((v % M).testBit (k - xDst)) else s2 k := by
    intro k; rw [modReduceCopy, evalOps_append]
    obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (ctrlCopyOps (List.range N) (scr + 3 * L) (scr + L) xDst L) s2 = s3 := ⟨_, rfl⟩
    rw [hs3_def]
    have hs3 : ∀ j, s3 j = if xDst ≤ j ∧ j < xDst + L then xor (s2 j) (s2 (scr + 3 * L) && s2 (scr + L + (j - xDst))) else s2 j := by
      rw [← hs3_def]; exact ctrlCopyOps_eval hN (by omega) (by omega) (by omega) s2
    rw [ctrlCopyInvOps_eval hN (by omega) (by omega) hxs.symm s3 k]
    by_cases hk : xDst ≤ k ∧ k < xDst + L
    · simp only [hk]
      have hs2_k : s2 k = s k := by rw [hs2_eval, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      have hs3_k : s3 k = xor (s k) (s2 (scr + 3 * L) && s2 (scr + L + (k - xDst))) := by rw [hs3, if_pos hk, hs2_k]
      have hs3_ctrl : s3 (scr + 3 * L) = s2 (scr + 3 * L) := by rw [hs3, if_neg (by omega)]
      have hs3_sOff : s3 (sOff + (k - xDst)) = v.testBit (k - xDst) := by
        rw [hs3, if_neg (by omega), hs2_eval, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
        exact hs_val (k - xDst) (by omega)
      have hv_bnd : v < 2 ^ L := by omega
      have hK_bnd : K < 2 ^ L := by rw [hK]; omega
      have hctrl_val : s2 (scr + 3 * L) = decide (M ≤ v) := by
        rw [hs2_eval, if_neg (by omega), if_pos (by omega), show scr + 3 * L - (scr + 2 * L) = L by omega,
          Nat.mod_eq_of_lt hv_bnd, Nat.mod_eq_of_lt hK_bnd, Bool.toNat_false, Nat.add_zero]
        by_cases hmv : M ≤ v
        · rw [decide_eq_true (by omega), decide_eq_true hmv]
        · rw [decide_eq_false (by omega), decide_eq_false hmv]
      rw [hs3_k, hs3_ctrl, hs3_sOff, hctrl_val]
      by_cases hmv : M ≤ v
      · have hmod : v % M = v - M := Nat.mod_eq_sub_mod hmv |>.trans (Nat.mod_eq_of_lt (by omega))
        have hdiff_val : s2 (scr + L + (k - xDst)) = (v - M).testBit (k - xDst) := by
          rw [hs2_eval, if_pos (by omega), show scr + L + (k - xDst) - (scr + L) = k - xDst by omega,
            Bool.toNat_false, Nat.add_zero, hK, show v + (2 ^ L - M) = 2 ^ L + (v - M) by omega]
          exact testBit_two_pow_add (v - M) L (k - xDst) (by omega)
        simp [hmv, hmod, hdiff_val]
      · have hmod : v % M = v := Nat.mod_eq_of_lt (by omega); simp [hmv, hmod]
    · simp only [hk, ↓reduceIte, hs3]
  have hcopy_out : ∀ k, ¬ outP k → evalOps (modReduceCopy (List.range N) xDst sOff scr L) s2 k = s2 k := fun k hk => by
    rw [hcopy_eval k, if_neg hk]
  have hb := evalOps_bennett_at outP (modReduceComp (List.range N) sOff scr K L)
    (modReduceCopy (List.range N) xDst sOff scr L) s hcompV hcompW (fun k hk => by rw [hs2_def]; exact hcopy_out k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modReduceOps]; exact hb.1 k hk
  · dsimp only [modReduceOps]; rw [hb.2 k hk, hs2_def, hcopy_eval k, if_pos hk]

lemma modReduceOps_wires {P : ℕ → Prop} {N xDst sOff scr K L : ℕ} (hN : L ≤ N)
    (hx : ∀ i < L, P (xDst + i)) (hs : ∀ i < L, P (sOff + i)) (hscr : ∀ j < 3 * L + 1, P (scr + j)) :
    ∀ op ∈ modReduceOps (List.range N) xDst sOff scr K L, opAllWires P op := by
  intro op hop; simp only [modReduceOps, modReduceCopy, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | (h2a | h2b)) | h3
  · simp only [modReduceComp, List.mem_append] at h1; rcases h1 with h1a | h1b
    · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h1a
    · exact rippleAddOps_wires hN (fun i hi => ⟨hs i hi, hscr i (by omega),
        by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
        by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
        by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h1b
  · exact ctrlCopyOps_wires hN (hscr (3 * L) (by omega)) (fun i hi => ⟨by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega), hx i hi⟩) op h2a
  · exact ctrlCopyInvOps_wires hN (hscr (3 * L) (by omega)) (fun i hi => ⟨hs i hi, hx i hi⟩) op h2b
  · simp only [modReduceComp, List.mem_append] at h3; rcases h3 with h3a | h3b
    · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h3a
    · exact rippleAddOps_wires hN (fun i hi => ⟨hs i hi, hscr i (by omega),
        by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
        by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
        by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h3b

lemma modAddOps_valid {W N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + L ≤ bOff ∨ bOff + L ≤ aOff) (_had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff) (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff) (hds : dst + L ≤ scr ∨ scr + 5 * L + 2 ≤ dst) :
    ∀ op ∈ modAddOps (List.range N) aOff bOff dst scr K L, ValidOp W op := by
  intro op hop; simp only [modAddOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega) op h1
  · exact modReduceOps_valid hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega) op h3

lemma modAddOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + L ≤ bOff ∨ bOff + L ≤ aOff) (had : aOff + L ≤ dst ∨ dst + L ≤ aOff)
    (has : aOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff) (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff)
    (hbs : bOff + L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff) (hds : dst + L ≤ scr ∨ scr + 5 * L + 2 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool) (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i) (hscr_zero : ∀ j < 5 * L + 2, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modAddOps (List.range N) aOff bOff dst scr K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modAddOps (List.range N) aOff bOff dst scr K L) s k = xor (s k) (((x + y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  let comp := rippleAddOps (List.range N) aOff bOff scr (scr + L) L
  let copy := modReduceOps (List.range N) dst scr (scr + 2 * L + 1) K L
  have hcompV : ∀ op ∈ comp, ValidOp W op := rippleAddOps_valid hN ha hb (by omega) (by omega) hab (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ comp, opAllWires (fun k => ¬ outP k) op := rippleAddOps_wires hN fun i hi => by
    dsimp [outP]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps comp s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k =
      if scr ≤ k ∧ k < scr + L then (x + y + (false : Bool).toNat).testBit (k - scr)
      else if scr + L + 1 ≤ k ∧ k < scr + L + L + 1 then
        decide (2 ^ (k - (scr + L)) ≤ x % 2 ^ (k - (scr + L)) + y % 2 ^ (k - (scr + L)) + (false : Bool).toNat)
      else s k := by
    rw [← hs1_def]; exact rippleAddOps_eval hN hab (by omega) (by omega) (by omega) (by omega) (by omega)
      x y false s ha_val hb_val (fun i hi => hscr_zero i (by omega))
      ⟨hscr_zero L (by omega), fun i hi => by simpa [Nat.add_assoc] using hscr_zero (L + i + 1) (by omega)⟩
  have hs1_sum : ∀ i < L, s1 (scr + i) = (x + y).testBit i := fun i hi => by
    rw [hs1, if_pos (by omega), show scr + i - scr = i by omega, Bool.toNat_false, Nat.add_zero]
  have hs1_scr2 : ∀ j < 3 * L + 1, s1 (scr + 2 * L + 1 + j) = false := fun j hj => by
    rw [hs1, if_neg (by omega), if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + 1 + j) (by omega)
  have hred := modReduceOps_eval hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK (x + y) (by omega) s1 hs1_sum hs1_scr2
  have hb := evalOps_bennett_at outP comp copy s hcompV hcompW (fun k hk => by rw [hs1_def]; exact hred.1 k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modAddOps]; exact hb.1 k hk
  · dsimp only [modAddOps]; rw [hb.2 k hk, hs1_def, hred.2 k hk]
    have hs1_k : s1 k = s k := by rw [hs1, if_neg (by omega), if_neg (by omega)]
    rw [hs1_k]

lemma modAddOps_wires {P : ℕ → Prop} {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hd : ∀ i < L, P (dst + i)) (hscr : ∀ j < 5 * L + 2, P (scr + j)) :
    ∀ op ∈ modAddOps (List.range N) aOff bOff dst scr K L, opAllWires P op := by
  intro op hop; simp only [modAddOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact rippleAddOps_wires hN (fun i hi => ⟨ha i hi, hb i hi, hscr i (by omega),
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + L + i + 1 = scr + (L + i + 1) by omega]; exact hscr (L + i + 1) (by omega)⟩) op h1
  · exact modReduceOps_wires hN hd (fun i hi => hscr i (by omega)) (fun j hj => by
      rw [show scr + 2 * L + 1 + j = scr + (2 * L + 1 + j) by omega]; exact hscr (2 * L + 1 + j) (by omega)) op h2
  · exact rippleAddOps_wires hN (fun i hi => ⟨ha i hi, hb i hi, hscr i (by omega),
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + L + i + 1 = scr + (L + i + 1) by omega]; exact hscr (L + i + 1) (by omega)⟩) op h3

lemma modSubComp_valid {W N aOff bOff scr M L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hscr : scr + 6 * L + 2 ≤ W)
    (has : aOff + L ≤ scr ∨ scr + 6 * L + 2 ≤ aOff) (hbs : bOff + L ≤ scr ∨ scr + 6 * L + 2 ≤ bOff) :
    ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, ValidOp W op := by
  intro op hop; simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
  · exact initConstOps_valid hN (by omega) op h1
  · exact rippleAddOps_valid hN (by omega) ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact cnotCopyOps_valid hN hb (by omega) (by omega) op h3
  · exact flipRangeOps_valid hN (by omega) op h4
  · dsimp only [ValidOp, opX]; exact Or.inl ⟨rfl, by omega⟩
  · exact rippleAddOps_valid hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) op h6

lemma modSubOps_valid {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (has : aOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff) (hbs : bOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 9 * L + 3 ≤ dst) :
    ∀ op ∈ modSubOps (List.range N) aOff bOff dst scr M K L, ValidOp W op := by
  intro op hop; simp only [modSubOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega) op h1
  · exact modReduceOps_valid hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega) op h2
  · exact modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega) op h3

lemma modSubComp_wires {P : ℕ → Prop} {N aOff bOff scr M L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i)) (hscr : ∀ j < 6 * L + 2, P (scr + j)) :
    ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, opAllWires P op := by
  intro op hop; simp only [modSubComp, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((((h1 | h2) | h3) | h4) | rfl) | h6
  · exact initConstOps_wires hN (fun i hi => hscr i (by omega)) op h1
  · exact rippleAddOps_wires hN (fun i hi => ⟨hscr i (by omega), ha i hi,
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + 2 * L + i = scr + (2 * L + i) by omega]; exact hscr (2 * L + i) (by omega),
      by rw [show scr + 2 * L + i + 1 = scr + (2 * L + i + 1) by omega]; exact hscr (2 * L + i + 1) (by omega)⟩) op h2
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hb i hi, by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)⟩) op h3
  · exact flipRangeOps_wires hN (fun i hi => by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega)) op h4
  · exact Or.inl ⟨rfl, hscr (5 * L + 1) (by omega)⟩
  · exact rippleAddOps_wires hN (fun i hi => ⟨
      by rw [show scr + L + i = scr + (L + i) by omega]; exact hscr (L + i) (by omega),
      by rw [show scr + 3 * L + 1 + i = scr + (3 * L + 1 + i) by omega]; exact hscr (3 * L + 1 + i) (by omega),
      by rw [show scr + 4 * L + 1 + i = scr + (4 * L + 1 + i) by omega]; exact hscr (4 * L + 1 + i) (by omega),
      by rw [show scr + 5 * L + 1 + i = scr + (5 * L + 1 + i) by omega]; exact hscr (5 * L + 1 + i) (by omega),
      by rw [show scr + 5 * L + 1 + i + 1 = scr + (5 * L + 1 + i + 1) by omega]; exact hscr (5 * L + 1 + i + 1) (by omega)⟩) op h6

lemma modSubOps_wires {P : ℕ → Prop} {N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hd : ∀ i < L, P (dst + i)) (hscr : ∀ j < 9 * L + 3, P (scr + j)) :
    ∀ op ∈ modSubOps (List.range N) aOff bOff dst scr M K L, opAllWires P op := by
  intro op hop; simp only [modSubOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modSubComp_wires hN ha hb (fun j hj => hscr j (by omega)) op h1
  · exact modReduceOps_wires hN hd (fun i hi => by rw [show scr + 4 * L + 1 + i = scr + (4 * L + 1 + i) by omega]; exact hscr (4 * L + 1 + i) (by omega))
      (fun j hj => by rw [show scr + 6 * L + 2 + j = scr + (6 * L + 2 + j) by omega]; exact hscr (6 * L + 2 + j) (by omega)) op h2
  · exact modSubComp_wires hN ha hb (fun j hj => hscr j (by omega)) op h3

lemma modSubOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (had : aOff + L ≤ dst ∨ dst + L ≤ aOff) (has : aOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff) (hbs : bOff + L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + 9 * L + 3 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool) (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i) (hscr_zero : ∀ j < 9 * L + 3, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modSubOps (List.range N) aOff bOff dst scr M K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modSubOps (List.range N) aOff bOff dst scr M K L) s k = xor (s k) (((M + x - y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  have hcompV : ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, ValidOp W op :=
    modSubComp_valid hN hL ha hb (by omega) (by omega) (by omega)
  have hcompW : ∀ op ∈ modSubComp (List.range N) aOff bOff scr M L, opAllWires (fun k => ¬ outP k) op :=
    modSubComp_wires hN (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega) (fun j hj => by dsimp [outP]; omega)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (initConstOps (List.range N) scr M L) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + L then xor (s k) (M.testBit (k - scr)) else s k := by
    rw [← hs1_def]; exact initConstOps_eval hN s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (rippleAddOps (List.range N) scr aOff (scr + L) (scr + 2 * L) L) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k =
      if scr + L ≤ k ∧ k < scr + L + L then (M + x + (false : Bool).toNat).testBit (k - (scr + L))
      else if scr + 2 * L + 1 ≤ k ∧ k < scr + 2 * L + L + 1 then
        decide (2 ^ (k - (scr + 2 * L)) ≤ M % 2 ^ (k - (scr + 2 * L)) + x % 2 ^ (k - (scr + 2 * L)) + (false : Bool).toNat)
      else s1 k := by
    rw [← hs2_def]; apply rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) M x false s1
    · intro i hi; rw [hs1, if_pos (by omega), hscr_zero i (by omega), show scr + i - scr = i by omega, Bool.false_xor]
    · intro i hi; rw [hs1, if_neg (by omega)]; exact ha_val i hi
    · intro i hi; rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (L + i) (by omega)
    · refine ⟨by rw [hs1, if_neg (by omega)]; exact hscr_zero (2 * L) (by omega),
        fun i hi => by rw [hs1, if_neg (by omega)]; simpa [Nat.add_assoc] using hscr_zero (2 * L + i + 1) (by omega)⟩
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) bOff (scr + 3 * L + 1) L) s2 = s3 := ⟨_, rfl⟩
  have hs3 : ∀ k, s3 k = if scr + 3 * L + 1 ≤ k ∧ k < scr + 3 * L + 1 + L then xor (s2 k) (s2 (bOff + (k - (scr + 3 * L + 1)))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hN (by omega) s2
  obtain ⟨s4, hs4_def⟩ : ∃ s4, evalOps (flipRangeOps (List.range N) (scr + 3 * L + 1) L) s3 = s4 := ⟨_, rfl⟩
  have hs4 : ∀ k, s4 k = if scr + 3 * L + 1 ≤ k ∧ k < scr + 3 * L + 1 + L then !s3 k else s3 k := by
    rw [← hs4_def]; exact flipRangeOps_eval hN s3
  obtain ⟨s5, hs5_def⟩ : ∃ s5, evalOp (opX (scr + 5 * L + 1)) s4 = s5 := ⟨_, rfl⟩
  have hs5 : ∀ k, s5 k = if k = scr + 5 * L + 1 then !s4 (scr + 5 * L + 1) else s4 k := by
    intro k; simp [← hs5_def, evalOp, Function.update_apply]
  obtain ⟨s6, hs6_def⟩ : ∃ s6, evalOps (modSubComp (List.range N) aOff bOff scr M L) s = s6 := ⟨_, rfl⟩
  have hs_comp_eq : s6 = evalOps (rippleAddOps (List.range N) (scr + L) (scr + 3 * L + 1) (scr + 4 * L + 1) (scr + 5 * L + 1) L) s5 := by
    rw [← hs6_def, modSubComp]; simp only [evalOps_append, evalOps_cons, evalOps_nil, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def]
  have hs5_unchanged : ∀ k, ¬ (scr ≤ k ∧ k < scr + 6 * L + 2) → s5 k = s k := fun k hk => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
  have hs5_Mx : ∀ i < L, s5 (scr + L + i) = (M + x).testBit i := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_pos (by omega),
      show scr + L + i - (scr + L) = i by omega, Bool.toNat_false, Nat.add_zero]
  have hs5_notY : ∀ i < L, s5 (scr + 3 * L + 1 + i) = (2 ^ L - 1 - y).testBit i := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_pos (by omega), hs3, if_pos (by omega)]
    have hs2_zero : s2 (scr + 3 * L + 1 + i) = false := by
      rw [hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      simpa [Nat.add_assoc] using hscr_zero (3 * L + 1 + i) (by omega)
    have hs2_b : s2 (bOff + (scr + 3 * L + 1 + i - (scr + 3 * L + 1))) = y.testBit i := by
      rw [show scr + 3 * L + 1 + i - (scr + 3 * L + 1) = i by omega, hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      exact hb_val i hi
    rw [hs2_zero, hs2_b, Bool.false_xor]; exact (testBit_two_pow_sub_one_sub L y i (by omega) hi).symm
  have hs5_diff0 : ∀ i < L, s5 (scr + 4 * L + 1 + i) = false := fun i hi => by
    rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
    simpa [Nat.add_assoc] using hscr_zero (4 * L + 1 + i) (by omega)
  have hs5_c0 : s5 (scr + 5 * L + 1) = true ∧ ∀ i < L, s5 (scr + 5 * L + 1 + i + 1) = false := by
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hs5, if_pos rfl, hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      rw [show scr + 5 * L + 1 = scr + (5 * L + 1) by omega, hscr_zero (5 * L + 1) (by omega)]; rfl
    · rw [hs5, if_neg (by omega), hs4, if_neg (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), if_neg (by omega), hs1, if_neg (by omega)]
      simpa [Nat.add_assoc] using hscr_zero (5 * L + 1 + i + 1) (by omega)
  clear hs1_def hs2_def hs3_def hs4_def hs5_def
  have hs6_eval : ∀ k, s6 k =
      if scr + 4 * L + 1 ≤ k ∧ k < scr + 4 * L + 1 + L then
        (M + x + (2 ^ L - 1 - y) + (true : Bool).toNat).testBit (k - (scr + 4 * L + 1))
      else if scr + 5 * L + 2 ≤ k ∧ k < scr + 5 * L + 2 + L then
        decide (2 ^ (k - (scr + 5 * L + 1)) ≤ (M + x) % 2 ^ (k - (scr + 5 * L + 1)) +
          (2 ^ L - 1 - y) % 2 ^ (k - (scr + 5 * L + 1)) + (true : Bool).toNat)
      else s5 k := by
    rw [hs_comp_eq]
    have hrip := rippleAddOps_eval hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (M + x) (2 ^ L - 1 - y) true s5 hs5_Mx hs5_notY hs5_diff0 hs5_c0
    intro k
    have hk := hrip k
    rw [show scr + 5 * L + 1 + 1 = scr + 5 * L + 2 by omega,
      show scr + 5 * L + 1 + L + 1 = scr + 5 * L + 2 + L by omega] at hk
    by_cases ha : scr + 4 * L + 1 ≤ k ∧ k < scr + 4 * L + 1 + L
    · rw [if_pos ha] at hk ⊢; exact hk
    · rw [if_neg ha] at hk ⊢
      by_cases hb : scr + 5 * L + 2 ≤ k ∧ k < scr + 5 * L + 2 + L
      · rw [if_pos hb] at hk ⊢; exact hk
      · rw [if_neg hb] at hk ⊢; exact hk
  have hs6_sum : ∀ i < L, s6 (scr + 4 * L + 1 + i) = (M + x - y).testBit i := fun i hi => by
    rw [hs6_eval, if_pos (by omega), show scr + 4 * L + 1 + i - (scr + 4 * L + 1) = i by omega,
      Bool.toNat_true, show M + x + (2 ^ L - 1 - y) + 1 = 2 ^ L + (M + x - y) by omega]
    exact testBit_two_pow_add (M + x - y) L i hi
  have hs6_scr2 : ∀ j < 3 * L + 1, s6 (scr + 6 * L + 2 + j) = false := fun j hj => by
    rw [hs6_eval, if_neg (by omega), if_neg (by omega), hs5_unchanged _ (by omega)]
    simpa [Nat.add_assoc] using hscr_zero (6 * L + 2 + j) (by omega)
  have hred := modReduceOps_eval hN hL hd (by omega) (by omega) (by omega) (by omega) (by omega)
    hM1 hML hK (M + x - y) (by omega) s6 hs6_sum hs6_scr2
  have hb := evalOps_bennett_at outP (modSubComp (List.range N) aOff bOff scr M L)
    (modReduceOps (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L) s hcompV hcompW
    (fun k hk => by rw [hs6_def]; exact hred.1 k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modSubOps]; exact hb.1 k hk
  · dsimp only [modSubOps]; rw [hb.2 k hk, hs6_def, hred.2 k hk]
    have hs6_k : s6 k = s k := by rw [hs6_eval, if_neg (by omega), if_neg (by omega)]; exact hs5_unchanged k (by omega)
    rw [hs6_k]

/-! ### `allZeroFlagOps`, `muxCopyOps`, `polyEvalFq`, and polynomial-basis arithmetic -/

lemma map_opX_valid {W : ℕ} (ws : List ℕ) (hw : ∀ w ∈ ws, w < W) :
    ∀ op ∈ ws.map opX, ValidOp W op := by
  intro op hop; rcases List.mem_map.mp hop with ⟨w, hw_mem, rfl⟩
  exact Or.inl ⟨rfl, hw w hw_mem⟩

lemma map_opX_wires {P : ℕ → Prop} (ws : List ℕ) (hw : ∀ w ∈ ws, P w) :
    ∀ op ∈ ws.map opX, opAllWires P op := by
  intro op hop; rcases List.mem_map.mp hop with ⟨w, hw_mem, rfl⟩
  exact Or.inl ⟨rfl, hw w hw_mem⟩

lemma map_opX_eval (ws : List ℕ) (hnodup : ws.Nodup) (s : ℕ → Bool) :
    ∀ k, evalOps (ws.map opX) s k = if k ∈ ws then !(s k) else s k := by
  induction ws generalizing s with
  | nil => intro k; simp
  | cons w ws ih =>
    intro k
    have hnd := List.nodup_cons.mp hnodup
    rw [List.map_cons, evalOps_cons, ih hnd.2]
    simp only [evalOp, opX, ↓reduceIte, Function.update_apply, List.mem_cons]
    by_cases hkw : k = w
    · subst hkw; simp [hnd.1]
    · simp [hkw]

lemma allZeroLoop_valid {W accStart : ℕ} :
    ∀ (ws : List ℕ) (idx : ℕ), (∀ w ∈ ws, w < W) → accStart + idx + ws.length < W →
      (∀ w ∈ ws, w < accStart + idx ∨ accStart + idx + ws.length + 1 ≤ w) →
      ∀ op ∈ allZeroLoop accStart idx ws, ValidOp W op
  | [], _, _, _, _, _, hop => by cases hop
  | w :: ws, idx, hw, hacc, hdisj, op, hop => by
    simp only [allZeroLoop, List.mem_cons] at hop
    simp only [List.length_cons] at hacc hdisj
    have hw_lt : w < W := hw w List.mem_cons_self
    have hwd : w < accStart + idx ∨ accStart + idx + (ws.length + 1) + 1 ≤ w := hdisj w List.mem_cons_self
    rcases hop with rfl | hop'
    · dsimp only [ValidOp, opCcx]; exact Or.inr (Or.inr ⟨rfl, by omega, hw_lt, by omega, by omega, by omega, by omega⟩)
    · refine allZeroLoop_valid ws (idx + 1) (fun u hu => hw u (List.mem_cons_of_mem w hu)) (by omega) ?_ op hop'
      intro u hu
      have hud := hdisj u (List.mem_cons_of_mem w hu)
      omega

lemma allZeroLoop_wires {P : ℕ → Prop} (accStart : ℕ) :
    ∀ (ws : List ℕ) (idx : ℕ), (∀ w ∈ ws, P w) → (∀ j ≤ ws.length, P (accStart + idx + j)) →
      ∀ op ∈ allZeroLoop accStart idx ws, opAllWires P op
  | [], _, _, _, _, hop => by cases hop
  | w :: ws, idx, hw, hacc, op, hop => by
    simp only [allZeroLoop, List.mem_cons] at hop
    rcases hop with rfl | hop'
    · exact Or.inr (Or.inr ⟨rfl, hacc 0 (Nat.zero_le _), hw w List.mem_cons_self,
        by rw [Nat.add_assoc]; exact hacc 1 (by simp)⟩)
    · refine allZeroLoop_wires accStart ws (idx + 1) (fun u hu => hw u (List.mem_cons_of_mem w hu)) ?_ op hop'
      intro j hj
      have := hacc (j + 1) (by simp at hj ⊢; omega)
      rwa [show accStart + idx + (j + 1) = accStart + (idx + 1) + j by omega] at this

lemma allZeroLoop_eval (accStart : ℕ) :
    ∀ (ws : List ℕ) (idx : ℕ) (s : ℕ → Bool),
      (∀ w ∈ ws, w < accStart + idx + 1 ∨ accStart + idx + ws.length + 1 ≤ w) →
      (∀ j < ws.length, s (accStart + idx + j + 1) = false) →
      (∀ k, ¬ (accStart + idx + 1 ≤ k ∧ k < accStart + idx + ws.length + 1) →
        evalOps (allZeroLoop accStart idx ws) s k = s k) ∧
      evalOps (allZeroLoop accStart idx ws) s (accStart + idx + ws.length) =
        (s (accStart + idx) && ws.all s)
  | [], idx, s, _, _ => ⟨fun k _ => rfl, by simp [allZeroLoop]⟩
  | w :: ws, idx, s, hdisj, hzero => by
    have hst1 : evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s (accStart + idx + 1) =
        (s (accStart + idx) && s w) := by
      have hne1 : accStart + idx + 1 ≠ accStart + idx := by omega
      have hwd := hdisj w List.mem_cons_self
      have hne2 : accStart + idx + 1 ≠ w := by simp at hwd; omega
      simp [evalOp, Function.update_apply, hzero 0 (by simp)]
    have ih := allZeroLoop_eval accStart ws (idx + 1) (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s)
      (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega)
      (fun j hj => by
        have hne : accStart + (idx + 1) + j + 1 ≠ accStart + idx + 1 := by omega
        simp only [evalOp, opCcx, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          Function.update_of_ne hne]
        have hz := hzero (j + 1) (by simp at hj ⊢; omega)
        rwa [show accStart + idx + (j + 1) + 1 = accStart + (idx + 1) + j + 1 by omega] at hz)
    constructor
    · intro k hk
      rw [allZeroLoop, evalOps_cons, ih.1 k (by simp at hk ⊢; omega)]
      have hne : k ≠ accStart + idx + 1 := by simp at hk; omega
      simp [evalOp, opCcx, Function.update_of_ne hne]
    · have heq : accStart + idx + (w :: ws).length = accStart + (idx + 1) + ws.length := by simp; omega
      rw [allZeroLoop, evalOps_cons, heq, ih.2]
      rw [show accStart + (idx + 1) = accStart + idx + 1 by omega, hst1]
      have hnw : ∀ u ∈ w :: ws, u ≠ accStart + idx + 1 := fun u hu => by
        have := hdisj u hu; simp at this; omega
      have hws : ws.all (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s) = ws.all s := by
        have hind : ∀ l : List ℕ, (∀ u ∈ l, u ≠ accStart + idx + 1) →
            l.all (evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s) = l.all s := fun l hl => by
          induction l with
          | nil => rfl
          | cons u us ihu =>
            simp only [List.all_cons]
            have hueq : evalOp (opCcx (accStart + idx) w (accStart + idx + 1)) s u = s u := by
              simp [evalOp, opCcx, Function.update_of_ne (hl u List.mem_cons_self)]
            rw [hueq, ihu (fun v hv => hl v (List.mem_cons_of_mem u hv))]
        exact hind ws (fun u hu => hnw u (List.mem_cons_of_mem w hu))
      rw [List.all_cons, hws, Bool.and_assoc]

lemma allZeroFlagOps_valid {W : ℕ} (ws : List ℕ) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, w < W) (hacc : accStart + ws.length ≤ W) (hflag : flag < W)
    (hdisj : ∀ w ∈ ws, w < accStart ∨ accStart + ws.length ≤ w)
    (hfw : flag ∉ ws) (hfa : flag < accStart ∨ accStart + ws.length ≤ flag) :
    ∀ op ∈ allZeroFlagOps ws accStart flag, ValidOp W op := by
  cases ws with
  | nil => intro op hop; simp only [allZeroFlagOps, List.mem_singleton] at hop; subst hop; exact Or.inl ⟨rfl, hflag⟩
  | cons w rest =>
    intro op hop
    simp only [allZeroFlagOps, allZeroInner, List.mem_append, List.mem_reverse, List.mem_singleton] at hop
    have hacc_lt : accStart + rest.length < W := by simp at hacc; omega
    rcases hop with (((h1 | rfl) | h3) | rfl) | ((h4 | rfl) | h6)
    · exact map_opX_valid (w :: rest) hw op h1
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, by simp at hacc; omega,
        by have := hdisj w List.mem_cons_self; simp at this; omega⟩)
    · exact allZeroLoop_valid rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (by simp at hacc ⊢; omega) (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega) op h3
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hacc_lt, hflag, by simp at hfa; omega⟩)
    · exact map_opX_valid (w :: rest) hw op h4
    · dsimp only [ValidOp, opCnot]
      exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, by simp at hacc; omega,
        by have := hdisj w List.mem_cons_self; simp at this; omega⟩)
    · exact allZeroLoop_valid rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (by simp at hacc ⊢; omega) (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega) op h6

lemma allZeroFlagOps_wires {P : ℕ → Prop} (ws : List ℕ) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, P w) (hacc : ∀ j < ws.length, P (accStart + j)) (hflag : P flag) :
    ∀ op ∈ allZeroFlagOps ws accStart flag, opAllWires P op := by
  cases ws with
  | nil => intro op hop; simp only [allZeroFlagOps, List.mem_singleton] at hop; subst hop; exact Or.inl ⟨rfl, hflag⟩
  | cons w rest =>
    intro op hop
    simp only [allZeroFlagOps, List.mem_append, List.mem_reverse, List.mem_singleton] at hop
    have hcomp : ∀ o ∈ allZeroInner (w :: rest) accStart, opAllWires P o := by
      intro o ho; simp only [allZeroInner, List.mem_append, List.mem_singleton] at ho
      rcases ho with (ho1 | rfl) | ho3
      · exact map_opX_wires (w :: rest) hw o ho1
      · exact Or.inr (Or.inl ⟨rfl, hw w List.mem_cons_self, hacc 0 (by simp)⟩)
      · exact allZeroLoop_wires accStart rest 0 (fun u hu => hw u (List.mem_cons_of_mem w hu))
          (fun j hj => by simpa using hacc j (by simp at hj ⊢; omega)) o ho3
    rcases hop with (h1 | rfl) | h2
    · exact hcomp op h1
    · exact Or.inr (Or.inl ⟨rfl, hacc rest.length (by simp), hflag⟩)
    · exact hcomp op h2

lemma allZeroFlagOps_eval {W : ℕ} (ws : List ℕ) (hnodup : ws.Nodup) (accStart flag : ℕ)
    (hw : ∀ w ∈ ws, w < W) (hacc : accStart + ws.length ≤ W) (hflag : flag < W)
    (hdisj : ∀ w ∈ ws, w < accStart ∨ accStart + ws.length ≤ w)
    (hfw : flag ∉ ws) (hfa : flag < accStart ∨ accStart + ws.length ≤ flag)
    (s : ℕ → Bool) (hzero : ∀ j < ws.length, s (accStart + j) = false) :
    (∀ k, k ≠ flag → evalOps (allZeroFlagOps ws accStart flag) s k = s k) ∧
    evalOps (allZeroFlagOps ws accStart flag) s flag = xor (s flag) (ws.all fun w => !(s w)) := by
  cases ws with
  | nil =>
    refine ⟨fun k hk => ?_, ?_⟩
    · simp [allZeroFlagOps, evalOp, hk]
    · simp [allZeroFlagOps, evalOp]
  | cons w rest =>
    let comp := allZeroInner (w :: rest) accStart
    have hcompV : ∀ op ∈ comp, ValidOp W op := by
      intro op hop
      have := allZeroFlagOps_valid (w :: rest) accStart flag hw hacc hflag hdisj hfw hfa op
      exact this (by simp [allZeroFlagOps, comp, hop])
    have hcompW : ∀ op ∈ comp, opAllWires (fun k => k ≠ flag) op := by
      intro op hop
      simp only [comp, allZeroInner, List.mem_append, List.mem_singleton] at hop
      rcases hop with (h1 | rfl) | h3
      · exact map_opX_wires (w :: rest) (fun u hu => by intro heq; rw [heq] at hu; exact hfw hu) op h1
      · refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
        · dsimp only [opCnot]; intro heq; rw [heq] at hfw; exact hfw List.mem_cons_self
        · dsimp only [opCnot]; intro heq; rw [← heq] at hfa; simp at hfa
      · exact allZeroLoop_wires accStart rest 0 (fun u hu => by intro heq; rw [heq] at hu; exact hfw (List.mem_cons_of_mem w hu))
          (fun j hj => by intro heq; rw [← heq] at hfa; simp at hfa; omega) op h3
    obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps ((w :: rest).map opX) s = s1 := ⟨_, rfl⟩
    have hs1 : ∀ k, s1 k = if k ∈ w :: rest then !(s k) else s k := fun k => by
      rw [← hs1_def]; exact map_opX_eval (w :: rest) hnodup s k
    obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opCnot w accStart) s1 = s2 := ⟨_, rfl⟩
    have hwa : w ≠ accStart := by have := hdisj w List.mem_cons_self; simp at this; omega
    have hs2 : ∀ k, s2 k = if k = accStart then !(s w) else s1 k := fun k => by
      rw [← hs2_def]
      simp only [evalOp, opCnot, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Function.update_apply]
      by_cases hk : k = accStart
      · rw [if_pos hk, if_pos hk]
        have hw0 : s1 accStart = false := by
          rw [hs1, if_neg (fun hm => by have := hdisj accStart hm; simp at this)]
          exact hzero 0 (by simp)
        have hsw : s1 w = !(s w) := by rw [hs1, if_pos List.mem_cons_self]
        rw [hw0, hsw, Bool.false_xor]
      · rw [if_neg hk, if_neg hk]
    have hloop := allZeroLoop_eval accStart rest 0 s2
      (fun u hu => by have := hdisj u (List.mem_cons_of_mem w hu); simp at this ⊢; omega)
      (fun j hj => by
        have hne : accStart + 0 + j + 1 ≠ accStart := by omega
        rw [hs2, if_neg hne, hs1, if_neg (fun hm => by have := hdisj _ hm; simp at this; omega)]
        exact hzero (j + 1) (by simp at hj ⊢; omega))
    have hcomp_eval : evalOps comp s (accStart + rest.length) = (w :: rest).all (fun u => !(s u)) := by
      dsimp only [comp, allZeroInner]
      rw [evalOps_append, evalOps_append, hs1_def, evalOps_cons, evalOps_nil, hs2_def,
        show accStart + rest.length = accStart + 0 + rest.length by omega, hloop.2,
        show accStart + 0 = accStart by omega, hs2, if_pos rfl]
      have hrest_eq : rest.all s2 = rest.all (fun u => !(s u)) := by
        have hpt : ∀ u ∈ rest, s2 u = !(s u) := fun u hu => by
          have hu_a : u ≠ accStart := by have := hdisj u (List.mem_cons_of_mem w hu); simp at this; omega
          rw [hs2, if_neg hu_a, hs1, if_pos (List.mem_cons_of_mem w hu)]
        cases h1 : rest.all s2 <;> cases h2 : rest.all (fun u => !(s u))
        · rfl
        · rw [List.all_eq_true] at h2
          have : rest.all s2 = true := List.all_eq_true.mpr fun u hu => (hpt u hu).trans (h2 u hu)
          rw [this] at h1; cases h1
        · rw [List.all_eq_true] at h1
          have : rest.all (fun u => !(s u)) = true := List.all_eq_true.mpr fun u hu => (hpt u hu).symm.trans (h1 u hu)
          rw [this] at h2; cases h2
        · rfl
      rw [hrest_eq]; simp
    have hcomp_flag : evalOps comp s flag = s flag := evalOps_preserves_not (fun k => k ≠ flag) comp hcompW s flag (by simp)
    have hne_fl : accStart + rest.length ≠ flag := by simp at hfa; omega
    have hcopy_out : ∀ k, k ≠ flag → evalOps [opCnot (accStart + rest.length) flag] (evalOps comp s) k = evalOps comp s k := fun k hk => by
      simp [evalOp, Function.update_of_ne hk]
    have hb := evalOps_bennett_at (fun k => k = flag) comp [opCnot (accStart + rest.length) flag] s hcompV
      (fun op hop => by simpa using hcompW op hop) hcopy_out
    refine ⟨fun k hk => hb.1 k hk, ?_⟩
    rw [allZeroFlagOps, hb.2 flag rfl, evalOps_cons, evalOps_nil]
    simp [evalOp, Function.update_apply, hcomp_flag, hcomp_eval]

lemma allZeroFlagOps_length (ws : List ℕ) (accStart flag : ℕ) :
    (allZeroFlagOps ws accStart flag).length ≤ 4 * ws.length + 1 := by
  cases ws with
  | nil => simp [allZeroFlagOps]
  | cons w rest =>
    have hloop : ∀ idx (l : List ℕ), (allZeroLoop accStart idx l).length = l.length := fun idx l => by
      induction l generalizing idx with
      | nil => rfl
      | cons _ _ ih => simp [allZeroLoop, ih]
    simp [allZeroFlagOps, allZeroInner, hloop]
    omega

lemma muxCopyOps_valid {W N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hc : ctrl < W) (ha : aOff + len ≤ W) (hb : bOff + len ≤ W) (hd : dst + len ≤ W)
    (hca : ctrl < aOff ∨ aOff + len ≤ ctrl) (hcb : ctrl < bOff ∨ bOff + len ≤ ctrl)
    (hcd : ctrl < dst ∨ dst + len ≤ ctrl) (had : aOff + len ≤ dst ∨ dst + len ≤ aOff)
    (hbd : bOff + len ≤ dst ∨ dst + len ≤ bOff) :
    ∀ op ∈ muxCopyOps (List.range N) ctrl aOff bOff dst len, ValidOp W op := by
  intro op hop; simp only [muxCopyOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((h1 | rfl) | h3) | rfl
  · exact ctrlCopyOps_valid hN hc ha hd hca hcd had op h1
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_valid hN hc hb hd hcb hcd hbd op h3
  · exact Or.inl ⟨rfl, hc⟩

lemma muxCopyOps_wires {P : ℕ → Prop} {N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hc : P ctrl) (ha : ∀ i < len, P (aOff + i)) (hb : ∀ i < len, P (bOff + i))
    (hd : ∀ i < len, P (dst + i)) :
    ∀ op ∈ muxCopyOps (List.range N) ctrl aOff bOff dst len, opAllWires P op := by
  intro op hop; simp only [muxCopyOps, List.mem_append, List.mem_singleton] at hop
  rcases hop with ((h1 | rfl) | h3) | rfl
  · exact ctrlCopyOps_wires hN hc (fun i hi => ⟨ha i hi, hd i hi⟩) op h1
  · exact Or.inl ⟨rfl, hc⟩
  · exact ctrlCopyOps_wires hN hc (fun i hi => ⟨hb i hi, hd i hi⟩) op h3
  · exact Or.inl ⟨rfl, hc⟩

lemma muxCopyOps_eval {N ctrl aOff bOff dst len : ℕ} (hN : len ≤ N)
    (hca : ctrl < aOff ∨ aOff + len ≤ ctrl) (hcb : ctrl < bOff ∨ bOff + len ≤ ctrl)
    (hcd : ctrl < dst ∨ dst + len ≤ ctrl) (had : aOff + len ≤ dst ∨ dst + len ≤ aOff)
    (hbd : bOff + len ≤ dst ∨ dst + len ≤ bOff) (s : ℕ → Bool) :
    ∀ k, evalOps (muxCopyOps (List.range N) ctrl aOff bOff dst len) s k =
      if dst ≤ k ∧ k < dst + len then
        xor (s k) (if s ctrl then s (aOff + (k - dst)) else s (bOff + (k - dst)))
      else s k := by
  intro k
  simp only [muxCopyOps, evalOps_append, evalOps_cons, evalOps_nil]
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (ctrlCopyOps (List.range N) ctrl aOff dst len) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ j, s1 j = if dst ≤ j ∧ j < dst + len then xor (s j) (s ctrl && s (aOff + (j - dst))) else s j := by
    rw [← hs1_def]; exact ctrlCopyOps_eval hN hca hcd had s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opX ctrl) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ j, s2 j = if j = ctrl then !(s ctrl) else s1 j := fun j => by
    rw [← hs2_def]; simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
    by_cases hj : j = ctrl
    · rw [hj, if_pos rfl, hs1, if_neg (by omega), if_pos rfl]
    · rw [if_neg hj, if_neg hj]
  rw [hs1_def, hs2_def]
  simp only [evalOp, opX, ↓reduceIte, Function.update_apply]
  simp_rw [ctrlCopyOps_eval hN hcb hcd hbd s2]
  by_cases hkc : k = ctrl
  · have hnotd : ¬ (dst ≤ ctrl ∧ ctrl < dst + len) := by omega
    simp only [hkc, hnotd, ↓reduceIte, hs2]
    cases s ctrl <;> rfl
  · by_cases hkd : dst ≤ k ∧ k < dst + len
    · have ha_ne : aOff + (k - dst) ≠ ctrl := by omega
      have hb_ne : bOff + (k - dst) ≠ ctrl := by omega
      have hb_not_dst : ¬ (dst ≤ bOff + (k - dst) ∧ bOff + (k - dst) < dst + len) := by omega
      simp only [hkc, hkd, ↓reduceIte, hs2, hs1, hb_ne, hb_not_dst]
      cases s ctrl <;> simp
    · simp only [hkc, hkd, ↓reduceIte, hs2, hs1]

lemma muxCopyOps_length (N ctrl aOff bOff dst len : ℕ) :
    (muxCopyOps (List.range N) ctrl aOff bOff dst len).length ≤ 2 * len + 2 := by
  simp [muxCopyOps, ctrlCopyOps, rangeFuel, List.length_map]
  have : ((List.range N).filter fun i => decide (i < len)).length ≤ len := by
    by_cases h : len ≤ N
    · rw [filter_range_lt_eq h, List.length_range]
    · have : (List.range N).filter (fun i => decide (i < len)) = List.range N :=
        List.filter_eq_self.mpr fun i hi => by rw [List.mem_range] at hi; exact decide_eq_true (by omega)
      rw [this, List.length_range]; omega
  omega

lemma polyEvalFq_congr (D : FieldData) {u v : ℕ → ℕ} (h : ∀ j < D.r, u j = v j) :
    polyEvalFq D u = polyEvalFq D v := by
  unfold polyEvalFq
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

lemma natCast_mod_p_eq (D : FieldData) (n : ℕ) :
    ((n % D.p : ℕ) : D.Fq) = ((n : ℕ) : D.Fq) := by
  have h0 : ((D.p : ℕ) : D.Fq) = 0 := by
    have : ((D.p : ℕ) : ZMod D.p) = 0 := ZMod.natCast_self D.p
    calc ((D.p : ℕ) : D.Fq) = AdjoinRoot.of D.f ((D.p : ℕ) : ZMod D.p) := (map_natCast (AdjoinRoot.of D.f) D.p).symm
      _ = AdjoinRoot.of D.f 0 := by rw [this]
      _ = 0 := map_zero _
  conv_rhs => rw [← Nat.div_add_mod n D.p]
  simp [Nat.cast_add, Nat.cast_mul, h0]

lemma polyEvalFq_digits (D : FieldData) (x : D.Fq) :
    polyEvalFq D (fun j => D.digit x j) = x := by
  let P := AdjoinRoot.modByMonicHom D.f_monic x
  have hmk : AdjoinRoot.mk D.f P = x := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      have hdiv := congrArg (AdjoinRoot.mk D.f) (Polynomial.modByMonic_add_div q D.f)
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hdiv
      simpa [P, AdjoinRoot.modByMonicHom_mk D.f_monic q] using hdiv
  have hP_deg : P = ∑ j ∈ Finset.range D.r, Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    by_cases h0 : P = 0
    · simp [h0]
    · have hdeg_lt : P.degree < D.f.degree := by
        induction x using AdjoinRoot.induction_on with
        | ih q =>
          dsimp only [P]
          rw [AdjoinRoot.modByMonicHom_mk D.f_monic q]
          exact Polynomial.degree_modByMonic_lt q D.f_monic
      have hlt : P.natDegree < D.r := by
        rw [← D.f_deg]
        exact Polynomial.natDegree_lt_natDegree h0 hdeg_lt
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P D.r hlt
  have hev := congrArg (AdjoinRoot.mk D.f) hP_deg
  rw [hmk, map_sum] at hev
  have hdigit : ∀ j, ((D.digit x j : ℕ) : D.Fq) = AdjoinRoot.of D.f (P.coeff j) := fun j => by
    dsimp only [FieldData.digit, P]
    rw [← map_natCast (AdjoinRoot.of D.f), ZMod.natCast_zmod_val]
  unfold polyEvalFq
  conv_rhs => rw [hev]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, hdigit]

lemma digit_polyEvalFq (D : FieldData) (u : ℕ → ℕ) (hu : ∀ j < D.r, u j < D.p)
    (j : ℕ) (hj : j < D.r) :
    D.digit (polyEvalFq D u) j = u j := by
  let P : Polynomial (ZMod D.p) := ∑ i ∈ Finset.range D.r, Polynomial.C (u i : ZMod D.p) * Polynomial.X ^ i
  have hmk : AdjoinRoot.mk D.f P = polyEvalFq D u := by
    simp only [P, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, polyEvalFq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_natCast]
  have hdeg : P.degree < D.f.degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero D.f_monic), D.f_deg,
      Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
  have hmod : AdjoinRoot.modByMonicHom D.f_monic (AdjoinRoot.mk D.f P) = P := by
    change (P %ₘ D.f) = P
    exact Polynomial.modByMonic_eq_self_iff D.f_monic |>.mpr hdeg
  unfold FieldData.digit
  rw [← hmk, hmod]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hu j hj)]
  · intro i _ hne; simp [hne.symm]
  · intro hm; exact absurd (Finset.mem_range.mpr hj) hm

lemma polyEvalFq_add (D : FieldData) (u v : ℕ → ℕ) :
    polyEvalFq D u + polyEvalFq D v = polyEvalFq D (fun j => (u j + v j) % D.p) := by
  unfold polyEvalFq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_mod_p_eq, Nat.cast_add, add_mul]

lemma polyEvalFq_sub (D : FieldData) (u v : ℕ → ℕ) (hu : ∀ j < D.r, u j < D.p) (hv : ∀ j < D.r, v j < D.p) :
    polyEvalFq D u - polyEvalFq D v = polyEvalFq D (fun j => (D.p + u j - v j) % D.p) := by
  unfold polyEvalFq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr := Finset.mem_range.mp hj
  rw [natCast_mod_p_eq, ← sub_mul]
  congr 1
  have hle : v j ≤ D.p + u j := by have := hv j hjr; omega
  have h0 : ((D.p : ℕ) : D.Fq) = 0 := by
    have := natCast_mod_p_eq D D.p; rw [Nat.mod_self, Nat.cast_zero] at this; exact this.symm
  zify [hle]
  rw [h0]; ring

lemma polyEvalFq_smul (D : FieldData) (c : ℕ) (u : ℕ → ℕ) :
    ((c : ℕ) : D.Fq) * polyEvalFq D u = polyEvalFq D (fun j => (c * u j) % D.p) := by
  unfold polyEvalFq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_mod_p_eq, Nat.cast_mul, mul_assoc]

lemma polyEvalFq_one (D : FieldData) :
    polyEvalFq D (fun j => if j = 0 then 1 else 0) = 1 := by
  unfold polyEvalFq
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_range.mpr D.hr) hm

lemma polyEvalFq_zero (D : FieldData) : polyEvalFq D (fun _ => 0) = 0 := by
  simp [polyEvalFq]

lemma polyEvalFq_mulX (D : FieldData) (u : ℕ → ℕ) :
    polyEvalFq D u * AdjoinRoot.root D.f =
      polyEvalFq D (fun j => ((if j = 0 then 0 else u (j - 1)) +
        u (D.r - 1) * ((D.p - (D.f.coeff j).val) % D.p)) % D.p) := by
  let X : D.Fq := AdjoinRoot.root D.f
  have hroot : Polynomial.aeval X D.f = 0 := by
    rw [AdjoinRoot.aeval_eq D.f, AdjoinRoot.mk_self]
  have hf_sum : D.f = Polynomial.X ^ D.r + ∑ j ∈ Finset.range D.r, Polynomial.C (D.f.coeff j) * Polynomial.X ^ j := by
    have hsplit := Polynomial.as_sum_range' D.f (D.r + 1) (by rw [D.f_deg]; omega)
    rw [Finset.sum_range_succ] at hsplit
    simp only [← Polynomial.C_mul_X_pow_eq_monomial] at hsplit
    have hlead : Polynomial.C (D.f.coeff D.r) * Polynomial.X ^ D.r = Polynomial.X ^ D.r := by
      have hm : D.f.leadingCoeff = 1 := D.f_monic
      rw [Polynomial.leadingCoeff, D.f_deg] at hm
      simp [hm]
    rw [hlead, add_comm] at hsplit
    exact hsplit
  have hXr : X ^ D.r = ∑ j ∈ Finset.range D.r, (((D.p - (D.f.coeff j).val) % D.p : ℕ) : D.Fq) * X ^ j := by
    have h0 : Polynomial.aeval X (Polynomial.X ^ D.r + ∑ j ∈ Finset.range D.r, Polynomial.C (D.f.coeff j) * Polynomial.X ^ j) = 0 := by
      rw [← hf_sum]; exact hroot
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hneg : X ^ D.r = - ∑ j ∈ Finset.range D.r, algebraMap (ZMod D.p) D.Fq (D.f.coeff j) * X ^ j :=
      eq_neg_of_add_eq_zero_left h0
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_mul]; congr 1
    rw [natCast_mod_p_eq]
    have hval := ZMod.natCast_zmod_val (D.f.coeff j)
    have hle : (D.f.coeff j).val ≤ D.p := (ZMod.val_lt _).le
    have hp0 : ((D.p : ℕ) : D.Fq) = 0 := by
      have := natCast_mod_p_eq D D.p; rw [Nat.mod_self, Nat.cast_zero] at this; exact this.symm
    have hcast : ((D.p - (D.f.coeff j).val : ℕ) : D.Fq) = -(((D.f.coeff j).val : ℕ) : D.Fq) := by
      zify [hle]; rw [hp0]; ring
    rw [hcast, ← map_natCast (AdjoinRoot.of D.f), hval]
    rfl
  unfold polyEvalFq
  rw [Finset.sum_mul]
  have hr_pos : 0 < D.r := D.hr
  have hsplit_lhs : (∑ j ∈ Finset.range D.r, ((u j : ℕ) : D.Fq) * X ^ j * X) =
      (∑ j ∈ Finset.range (D.r - 1), ((u j : ℕ) : D.Fq) * X ^ (j + 1)) +
        ((u (D.r - 1) : ℕ) : D.Fq) * X ^ D.r := by
    conv_lhs => rw [show D.r = (D.r - 1) + 1 by omega, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc, ← pow_succ]
    · rw [mul_assoc, ← pow_succ, show D.r - 1 + 1 = D.r by omega]
  have hshift : (∑ j ∈ Finset.range (D.r - 1), ((u j : ℕ) : D.Fq) * X ^ (j + 1)) =
      ∑ j ∈ Finset.range D.r, (if j = 0 then (0 : D.Fq) else ((u (j - 1) : ℕ) : D.Fq)) * X ^ j := by
    have : D.r - 1 + 1 = D.r := by omega
    rw [show Finset.range D.r = Finset.range (D.r - 1 + 1) by rw [this], Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [hsplit_lhs, hshift, hXr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [X]
  simp only [natCast_mod_p_eq, Nat.cast_add, Nat.cast_mul, mul_assoc, add_mul]
  cases j with
  | zero => simp
  | succ k => simp

/-! ### Section 3: `modMulP`, polynomial-basis `Fq` ops, and Bruhat encoder/decoder -/

lemma modMulStepOps_valid {W N aOff scr K L j : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (hj : j < L)
    (ha : aOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff) :
    ∀ op ∈ modMulStepOps (List.range N) aOff scr K L j, ValidOp W op := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  rw [hscrW] at hscr has
  intro op hop
  simp only [modMulStepOps, List.mem_append] at hop
  rcases hop with (((h1 | h2) | h3) | h4) | h5
  · exact modAddOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h1
  · exact muxCopyOps_valid hN (by omega) (by omega) (by omega) (by omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (Or.inr (by omega)) (Or.inl (by omega)) op h2
  · exact cnotCopyOps_valid hN (by omega) (by omega) (Or.inl (by omega)) op h3
  · exact modAddOps_valid hN hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4
  · exact cnotCopyOps_valid hN (by omega) (by omega) (Or.inl (by omega)) op h5

lemma modMulStepOps_wires {P : ℕ → Prop} {N aOff scr K L j : ℕ} (hN : L ≤ N) (hj : j < L)
    (ha : ∀ i < L, P (aOff + i)) (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulStepOps (List.range N) aOff scr K L j, opAllWires P op := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hmem : ∀ off len, off + len ≤ modMulScrW L → ∀ i < len, P (scr + off + i) := by
    intro off len hle i hi
    rw [show scr + off + i = scr + (off + i) by omega]
    exact hscr (off + i) (by omega)
  have hmem2 : ∀ a b len, a + b + len ≤ modMulScrW L → ∀ i < len, P (scr + a + b + i) := by
    intro a b len hle i hi
    rw [show scr + a + b + i = scr + (a + b + i) by omega]
    exact hscr (a + b + i) (by omega)
  have hscr_exp : (3 * L + 3) * L + (5 * L + 2) ≤ modMulScrW L := by omega
  intro op hop
  simp only [modMulStepOps, List.mem_append] at hop
  rcases hop with (((h1 | h2) | h3) | h4) | h5
  · exact modAddOps_wires hN (hmem (j * L) L (by omega))
      (hmem2 ((L + 1) * L) (j * L) L (by omega))
      (hmem2 (2 * (L + 1) * L) (j * L) L (by omega))
      (hmem ((3 * L + 3) * L) (5 * L + 2) hscr_exp) op h1
  · exact muxCopyOps_wires hN (ha j hj)
      (hmem2 (2 * (L + 1) * L) (j * L) L (by omega))
      (hmem (j * L) L (by omega))
      (hmem ((j + 1) * L) L (by omega)) op h2
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hmem2 ((L + 1) * L) (j * L) L (by omega) i hi,
      hmem ((3 * L + 2) * L) L (by omega) i hi⟩) op h3
  · exact modAddOps_wires hN (hmem2 ((L + 1) * L) (j * L) L (by omega))
      (hmem ((3 * L + 2) * L) L (by omega))
      (hmem2 ((L + 1) * L) ((j + 1) * L) L (by omega))
      (hmem ((3 * L + 3) * L) (5 * L + 2) hscr_exp) op h4
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hmem2 ((L + 1) * L) (j * L) L (by omega) i hi,
      hmem ((3 * L + 2) * L) L (by omega) i hi⟩) op h5

lemma modMulPComp_valid {W N aOff bOff scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff) :
    ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, ValidOp W op := by
  have hscr_dbl : scr + (L + 1) * L + L ≤ scr + modMulScrW L := by
    have h1 : (L + 1) * L = L * L + L := by ring
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop
  simp only [modMulPComp, rangeFuel_eq_range hN, List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with h1 | ⟨j, hj, h2⟩
  · exact cnotCopyOps_valid hN hb (by omega) (by rcases hbs with h | h <;> [left; right] <;> omega) op h1
  · exact modMulStepOps_valid hN hL hj ha hscr has op h2

lemma modMulPComp_wires {P : ℕ → Prop} {N aOff bOff scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i))
    (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, opAllWires P op := by
  have hscr_dbl : (L + 1) * L + L ≤ modMulScrW L := by
    have h1 : (L + 1) * L = L * L + L := by ring
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop
  simp only [modMulPComp, rangeFuel_eq_range hN, List.mem_append, List.mem_flatMap, List.mem_range] at hop
  rcases hop with h1 | ⟨j, hj, h2⟩
  · exact cnotCopyOps_wires hN (fun i hi => ⟨hb i hi, by
      rw [show scr + (L + 1) * L + i = scr + ((L + 1) * L + i) by omega]
      exact hscr _ (by omega)⟩) op h1
  · exact modMulStepOps_wires hN hj ha hscr op h2

lemma modMulPOps_valid {W N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + modMulScrW L ≤ dst) :
    ∀ op ∈ modMulPOps (List.range N) aOff bOff dst scr K L, ValidOp W op := by
  have hscr_acc : scr + L * L + L ≤ scr + modMulScrW L := by
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop; simp only [modMulPOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modMulPComp_valid hN hL ha hb hscr has hbs op h1
  · exact cnotCopyOps_valid hN (by omega) hd (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact modMulPComp_valid hN hL ha hb hscr has hbs op h3

lemma modMulPOps_wires {P : ℕ → Prop} {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N)
    (ha : ∀ i < L, P (aOff + i)) (hb : ∀ i < L, P (bOff + i)) (hd : ∀ i < L, P (dst + i))
    (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ modMulPOps (List.range N) aOff bOff dst scr K L, opAllWires P op := by
  have hscr_acc : L * L + L ≤ modMulScrW L := by
    have h2 : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
    omega
  intro op hop; simp only [modMulPOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact modMulPComp_wires hN ha hb hscr op h1
  · exact cnotCopyOps_wires hN (fun i hi => ⟨by
      rw [show scr + L * L + i = scr + (L * L + i) by omega]; exact hscr _ (by omega), hd i hi⟩) op h2
  · exact modMulPComp_wires hN ha hb hscr op h3

lemma sum_testBit_mul (a b L : ℕ) (ha : a < 2 ^ L) :
    (∑ i ∈ Finset.range L, if a.testBit i then 2 ^ i * b else 0) = a * b := by
  induction L generalizing a with
  | zero => simp at ha; subst ha; simp
  | succ L ih =>
    have ha2 : a / 2 < 2 ^ L := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ'] at ha; omega)
    rw [Finset.sum_range_succ']
    have ih' := ih (a / 2) ha2
    have hshift : (∑ x ∈ Finset.range L, if a.testBit (x + 1) then 2 ^ (x + 1) * b else 0) =
        2 * (∑ x ∈ Finset.range L, if (a / 2).testBit x then 2 ^ x * b else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.testBit_succ, Nat.pow_succ']
      split_ifs <;> ring
    rw [hshift, ih', Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · rw [h0]; simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      conv_rhs => rw [show a = 2 * (a / 2) by omega]
      ring
    · rw [h1]; simp only [decide_true, ↓reduceIte, pow_zero, one_mul]
      conv_rhs => rw [show a = 2 * (a / 2) + 1 by omega]
      ring

lemma modMulStepOps_eval {W N aOff scr M K L j : ℕ} (hN : L ≤ N) (hL : 1 ≤ L) (hj : j < L)
    (ha : aOff + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (x y acc dbl : ℕ) (hacc : acc < M) (hdbl : dbl < M)
    (s : ℕ → Bool)
    (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hacc_val : ∀ i < L, s (scr + j * L + i) = acc.testBit i)
    (hdbl_val : ∀ i < L, s (scr + (L + 1) * L + j * L + i) = dbl.testBit i)
    (hacc1_zero : ∀ i < L, s (scr + (j + 1) * L + i) = false)
    (hdbl1_zero : ∀ i < L, s (scr + (L + 1) * L + (j + 1) * L + i) = false)
    (hsum_zero : ∀ i < L, s (scr + 2 * (L + 1) * L + j * L + i) = false)
    (htmp_zero : ∀ i < L, s (scr + (3 * L + 2) * L + i) = false)
    (hmScr_zero : ∀ t < 5 * L + 2, s (scr + (3 * L + 3) * L + t) = false) :
    let st := evalOps (modMulStepOps (List.range N) aOff scr K L j) s
    (∀ k, k < scr ∨ scr + modMulScrW L ≤ k → st k = s k) ∧
    (∀ i < L, st (scr + (j + 1) * L + i) = ((acc + (if x.testBit j then dbl else 0)) % M).testBit i) ∧
    (∀ i < L, st (scr + (L + 1) * L + (j + 1) * L + i) = ((2 * dbl) % M).testBit i) ∧
    (∀ i < L, st (scr + (3 * L + 2) * L + i) = false) ∧
    (∀ t < 5 * L + 2, st (scr + (3 * L + 3) * L + t) = false) ∧
    (∀ m ≤ j, ∀ i < L, st (scr + m * L + i) = s (scr + m * L + i)) ∧
    (∀ m ≤ j, ∀ i < L, st (scr + (L + 1) * L + m * L + i) = s (scr + (L + 1) * L + m * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + (L + 1) * L + (m + 1) * L + i) = s (scr + (L + 1) * L + (m + 1) * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + (m + 1) * L + i) = s (scr + (m + 1) * L + i)) ∧
    (∀ m, j < m → m < L → ∀ i < L, st (scr + 2 * (L + 1) * L + m * L + i) = s (scr + 2 * (L + 1) * L + m * L + i)) := by
  have hj1 : j * L + L ≤ L * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ L * L := Nat.mul_le_mul_right L hj
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hjL_eq : (j + 1) * L = j * L + L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hscr_exp : scr + (3 * L + 3) * L + (5 * L + 2) ≤ scr + modMulScrW L := by omega
  let accBase := scr
  let dblBase := scr + (L + 1) * L
  let sumBase := scr + 2 * (L + 1) * L
  let tmp := scr + (3 * L + 2) * L
  let mScr := scr + (3 * L + 3) * L
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (modAddOps (List.range N) (accBase + j * L) (dblBase + j * L) (sumBase + j * L) mScr K L) s = s1 := ⟨_, rfl⟩
  have hm1 := modAddOps_eval (W := W) (aOff := accBase + j * L) (bOff := dblBase + j * L) (dst := sumBase + j * L) (scr := mScr)
    hN hL (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK acc dbl hacc hdbl s hacc_val hdbl_val hmScr_zero
  have hs1_out : ∀ k, ¬ (sumBase + j * L ≤ k ∧ k < sumBase + j * L + L) → s1 k = s k := fun k hk => by
    rw [← hs1_def]; exact hm1.1 k hk
  have hs1_in : ∀ i < L, s1 (sumBase + j * L + i) = ((acc + dbl) % M).testBit i := fun i hi => by
    rw [← hs1_def, hm1.2 _ (by omega), show sumBase + j * L + i - (sumBase + j * L) = i by omega, hsum_zero i hi, Bool.false_xor]
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (muxCopyOps (List.range N) (aOff + j) (sumBase + j * L) (accBase + j * L) (accBase + (j + 1) * L) L) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k =
      if accBase + (j + 1) * L ≤ k ∧ k < accBase + (j + 1) * L + L then
        xor (s1 k) (if s1 (aOff + j) then s1 (sumBase + j * L + (k - (accBase + (j + 1) * L))) else s1 (accBase + j * L + (k - (accBase + (j + 1) * L))))
      else s1 k := by
    rw [← hs2_def]; exact muxCopyOps_eval hN (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (Or.inr (by omega)) (Or.inl (by omega)) s1
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) (dblBase + j * L) tmp L) s2 = s3 := ⟨_, rfl⟩
  have hs3 : ∀ k, s3 k = if tmp ≤ k ∧ k < tmp + L then xor (s2 k) (s2 (dblBase + j * L + (k - tmp))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hN (Or.inl (by omega)) s2
  obtain ⟨s4, hs4_def⟩ : ∃ s4, evalOps (modAddOps (List.range N) (dblBase + j * L) tmp (dblBase + (j + 1) * L) mScr K L) s3 = s4 := ⟨_, rfl⟩
  have hs3_dbl : ∀ i < L, s3 (dblBase + j * L + i) = dbl.testBit i := fun i hi => by
    rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
    exact hdbl_val i hi
  have hs3_tmp : ∀ i < L, s3 (tmp + i) = dbl.testBit i := fun i hi => by
    rw [hs3, if_pos (by omega), show tmp + i - tmp = i by omega, hs2, if_neg (by omega), hs1_out _ (by omega),
      hs2, if_neg (by omega), hs1_out _ (by omega), htmp_zero i hi, hdbl_val i hi, Bool.false_xor]
  have hs3_mScr : ∀ t < 5 * L + 2, s3 (mScr + t) = false := fun t ht => by
    rw [hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
    exact hmScr_zero t ht
  have hm4 := modAddOps_eval (W := W) (aOff := dblBase + j * L) (bOff := tmp) (dst := dblBase + (j + 1) * L) (scr := mScr)
    hN hL (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK dbl dbl hdbl hdbl s3 hs3_dbl hs3_tmp hs3_mScr
  have hs4_out : ∀ k, ¬ (dblBase + (j + 1) * L ≤ k ∧ k < dblBase + (j + 1) * L + L) → s4 k = s3 k := fun k hk => by
    rw [← hs4_def]; exact hm4.1 k hk
  have hs4_in : ∀ i < L, s4 (dblBase + (j + 1) * L + i) = ((2 * dbl) % M).testBit i := fun i hi => by
    rw [← hs4_def, hm4.2 _ (by omega), show dblBase + (j + 1) * L + i - (dblBase + (j + 1) * L) = i by omega,
      hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega), hdbl1_zero i hi, Bool.false_xor, two_mul]
  obtain ⟨s5, hs5_def⟩ : ∃ s5, evalOps (cnotCopyOps (List.range N) (dblBase + j * L) tmp L) s4 = s5 := ⟨_, rfl⟩
  have hs5 : ∀ k, s5 k = if tmp ≤ k ∧ k < tmp + L then xor (s4 k) (s4 (dblBase + j * L + (k - tmp))) else s4 k := by
    rw [← hs5_def]; exact cnotCopyOps_eval hN (Or.inl (by omega)) s4
  have hst_eq : evalOps (modMulStepOps (List.range N) aOff scr K L j) s = s5 := by
    dsimp only [accBase, dblBase, sumBase, tmp, mScr] at hs1_def hs2_def hs3_def hs4_def hs5_def
    dsimp only [modMulStepOps]
    rw [evalOps_append, evalOps_append, evalOps_append, evalOps_append,
      hs1_def, hs2_def, hs3_def, hs4_def, hs5_def]
  dsimp only
  rw [hst_eq]
  have hs5_unchanged : ∀ k, k < scr + (j + 1) * L ∨ (scr + (j + 1) * L + L ≤ k ∧ k < dblBase + (j + 1) * L) ∨
      (dblBase + (j + 1) * L + L ≤ k ∧ k < sumBase + j * L) ∨
      (sumBase + j * L + L ≤ k ∧ k < tmp) ∨ tmp + L ≤ k → s5 k = s k := fun k hk => by
    rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega), hs1_out _ (by omega)]
  clear hs1_def hs2_def hs3_def hs4_def hs5_def hm1 hm4
  refine ⟨fun k hk => hs5_unchanged k (by rcases hk with h | h; exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun t ht => ?_,
    fun m hm i hi => ?_, fun m hm i hi => ?_, fun m hm1 hm2 i hi => ?_, fun m hm1 hm2 i hi => ?_, fun m hm1 hm2 i hi => ?_⟩
  · rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_pos (by omega),
      show accBase + (j + 1) * L + i - (accBase + (j + 1) * L) = i by omega,
      hs1_out _ (by omega), hacc1_zero i hi, Bool.false_xor,
      hs1_out (aOff + j) (by rcases has with h | h <;> omega), ha_val j hj]
    cases hx : x.testBit j
    · rw [hs1_out (accBase + j * L + i) (by omega)]
      dsimp only [accBase]
      rw [hacc_val i hi]
      simp [Nat.mod_eq_of_lt hacc]
    · simp [hs1_in i hi]
  · rw [hs5, if_neg (by omega), hs4_in i hi]
  · rw [hs5, if_pos (by omega), show tmp + i - tmp = i by omega, hs4_out _ (by omega), hs4_out _ (by omega),
      hs3_tmp i hi, hs3_dbl i hi, Bool.xor_self]
  · rw [hs5, if_neg (by omega), hs4_out _ (by omega), hs3, if_neg (by omega), hs2, if_neg (by omega),
      hs1_out _ (by omega), hmScr_zero t ht]
  · have hmj : m * L ≤ j * L := Nat.mul_le_mul_right L hm
    exact hs5_unchanged _ (by left; omega)
  · have hmj : m * L + L ≤ (j + 1) * L := by
      calc m * L + L = (m + 1) * L := by ring
        _ ≤ (j + 1) * L := Nat.mul_le_mul_right L (by omega)
    have hj2 : (j + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have hj2_eq : (j + 2) * L = (j + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; left; omega)
  · have h1 : (j + 2) * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h1_eq : (j + 2) * L = (j + 1) * L + L := by ring
    have h2_eq : (m + 2) * L = (m + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; right; left; omega)
  · have h1 : (j + 2) * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 2) * L ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
    have h1_eq : (j + 2) * L = (j + 1) * L + L := by ring
    have h2_eq : (m + 2) * L = (m + 1) * L + L := by ring
    exact hs5_unchanged _ (by right; left; omega)
  · have h1 : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (m + 1) * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
    have h2_eq : (m + 1) * L = m * L + L := by ring
    exact hs5_unchanged _ (by right; right; right; left; omega)

lemma modMulPOps_eval {W N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + L ≤ W) (hb : bOff + L ≤ W) (hd : dst + L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (had : aOff + L ≤ dst ∨ dst + L ≤ aOff) (has : aOff + L ≤ scr ∨ scr + modMulScrW L ≤ aOff)
    (hbd : bOff + L ≤ dst ∨ dst + L ≤ bOff) (hbs : bOff + L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + L ≤ scr ∨ scr + modMulScrW L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (x y : ℕ) (hx : x < M) (hy : y < M)
    (s : ℕ → Bool)
    (ha_val : ∀ i < L, s (aOff + i) = x.testBit i)
    (hb_val : ∀ i < L, s (bOff + i) = y.testBit i)
    (hscr_zero : ∀ j < modMulScrW L, s (scr + j) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + L) → evalOps (modMulPOps (List.range N) aOff bOff dst scr K L) s k = s k) ∧
    (∀ k, dst ≤ k ∧ k < dst + L → evalOps (modMulPOps (List.range N) aOff bOff dst scr K L) s k = xor (s k) (((x * y) % M).testBit (k - dst))) := by
  let outP := fun k => dst ≤ k ∧ k < dst + L
  have hLL : L ≤ L * L := Nat.le_mul_of_pos_left L hL
  have hL1L : (L + 1) * L = L * L + L := by ring
  have h2L1L : 2 * (L + 1) * L = 2 * (L * L) + 2 * L := by ring
  have h3L2L : (3 * L + 2) * L = 3 * (L * L) + 2 * L := by ring
  have h3L3L : (3 * L + 3) * L = 3 * (L * L) + 3 * L := by ring
  have hscrW : modMulScrW L = 3 * (L * L) + 8 * L + 2 := by dsimp [modMulScrW]; ring
  have hcompV : ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, ValidOp W op :=
    modMulPComp_valid hN hL ha hb hscr has hbs
  have hcompW : ∀ op ∈ modMulPComp (List.range N) aOff bOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    modMulPComp_wires hN (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega)
      (fun j hj => by dsimp [outP]; omega)
  obtain ⟨s0, hs0_def⟩ : ∃ s0, evalOps (cnotCopyOps (List.range N) bOff (scr + (L + 1) * L) L) s = s0 := ⟨_, rfl⟩
  have hs0 : ∀ k, s0 k = if scr + (L + 1) * L ≤ k ∧ k < scr + (L + 1) * L + L then xor (s k) (s (bOff + (k - (scr + (L + 1) * L)))) else s k := by
    rw [← hs0_def]; exact cnotCopyOps_eval hN (by rcases hbs with h | h <;> [left; right] <;> omega) s
  have hs0_a : ∀ i < L, s0 (aOff + i) = x.testBit i := fun i hi => by
    rw [hs0, if_neg (by rcases has with h | h <;> omega)]
    exact ha_val i hi
  have hinv : ∀ m ≤ L,
      let st := evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0
      (∀ k, k < scr ∨ scr + modMulScrW L ≤ k → st k = s0 k) ∧
      (∀ i < L, st (scr + m * L + i) = ((∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M).testBit i) ∧
      (∀ i < L, st (scr + (L + 1) * L + m * L + i) = ((2 ^ m * y) % M).testBit i) ∧
      (∀ t, m * L + L ≤ t → t < (L + 1) * L → st (scr + t) = false) ∧
      (∀ t, (L + 1) * L + m * L + L ≤ t → t < 2 * (L + 1) * L → st (scr + t) = false) ∧
      (∀ t, 2 * (L + 1) * L + m * L ≤ t → t < (3 * L + 2) * L → st (scr + t) = false) ∧
      (∀ t, (3 * L + 2) * L ≤ t → t < modMulScrW L → st (scr + t) = false) := by
    intro m hm
    have hL2_dbl : (L + 1) * L + L ≤ 2 * (L + 1) * L := by omega
    have hsum_end : 2 * (L + 1) * L + L * L = (3 * L + 2) * L := by ring
    induction m with
    | zero =>
      refine ⟨fun k _ => rfl, fun i hi => ?_, fun i hi => ?_, fun t ht1 ht2 => ?_,
        fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero, Finset.range_zero,
          Finset.sum_empty, Nat.zero_mod, Nat.zero_testBit]
        rw [hs0, if_neg (by omega)]; exact hscr_zero i (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero, pow_zero, one_mul,
          Nat.mod_eq_of_lt hy]
        rw [hs0, if_pos (by omega), show scr + (L + 1) * L + i - (scr + (L + 1) * L) = i by omega,
          show scr + (L + 1) * L + i = scr + ((L + 1) * L + i) by omega,
          hscr_zero _ (by omega), hb_val i hi, Bool.false_xor]
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs0, if_neg (by omega)]; exact hscr_zero t ht2
    | succ m ih =>
      have hm_le : m ≤ L := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_acc, ih_dbl, ih_hi1, ih_hi2, ih_hi3, ih_hi4⟩ := ih hm_le
      have hm1L : (m + 1) * L + L ≤ (L + 1) * L := by
        calc (m + 1) * L + L = (m + 2) * L := by ring
          _ ≤ (L + 1) * L := Nat.mul_le_mul_right L (by omega)
      have hstep_pres_a : ∀ i < L, evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0 (aOff + i) = x.testBit i := fun i hi => by
        rw [ih_out _ (by rcases has with h | h <;> [left; right] <;> omega)]; exact hs0_a i hi
      have hacc_lt : (∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M < M := Nat.mod_lt _ (by omega)
      have hdbl_lt : (2 ^ m * y) % M < M := Nat.mod_lt _ (by omega)
      have hmL_eq : (m + 1) * L = m * L + L := by ring
      have hm1_le_LL : m * L + L ≤ L * L := by
        have := Nat.mul_le_mul_right L hm; rw [hmL_eq] at this; exact this
      obtain ⟨hstep_out, hstep_acc, hstep_dbl, hstep_tmp, hstep_mScr,
          hstep_acc_le, hstep_dbl_le, hstep_dbl_gt, hstep_acc_gt, hstep_sum_gt⟩ :=
        modMulStepOps_eval hN hL hm ha hscr has hM1 hML hK x y
          ((∑ j ∈ Finset.range m, if x.testBit j then (2 ^ j * y) % M else 0) % M) ((2 ^ m * y) % M) hacc_lt hdbl_lt
          (evalOps ((List.range m).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0)
          hstep_pres_a ih_acc ih_dbl
          (fun i hi => by rw [show scr + (m + 1) * L + i = scr + ((m + 1) * L + i) by ring]; exact ih_hi1 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + (L + 1) * L + (m + 1) * L + i = scr + ((L + 1) * L + (m + 1) * L + i) by ring]
            exact ih_hi2 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + 2 * (L + 1) * L + m * L + i = scr + (2 * (L + 1) * L + m * L + i) by ring]
            exact ih_hi3 _ (by omega) (by omega))
          (fun i hi => by
            rw [show scr + (3 * L + 2) * L + i = scr + ((3 * L + 2) * L + i) by ring]
            exact ih_hi4 _ (by omega) (by omega))
          (fun t ht => by
            rw [show scr + (3 * L + 3) * L + t = scr + ((3 * L + 3) * L + t) by ring]
            exact ih_hi4 _ (by omega) (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => by rw [hstep_out k hk, ih_out k hk], fun i hi => ?_, fun i hi => ?_,
        fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · rw [hstep_acc i hi]; congr 1; rw [Finset.sum_range_succ]
        cases x.testBit m <;> simp [Nat.add_mod, Nat.mod_mod]
      · rw [hstep_dbl i hi, Nat.pow_succ', mul_assoc, Nat.mul_mod_mod]
      · have hq : t = ((m + (t - (m + 1) * L) / L) + 1) * L + (t - (m + 1) * L) % L := by
          have := Nat.div_add_mod (t - (m + 1) * L) L; rw [Nat.mul_comm L _] at this; ring_nf at *; omega
        set off := (t - (m + 1) * L) / L
        set rem := (t - (m + 1) * L) % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hoff_pos : 1 ≤ off := Nat.div_pos (by omega) hL
        have hoff_lt : m + off < L := by
          by_contra hge
          have : (L + 1) * L ≤ ((m + off) + 1) * L := Nat.mul_le_mul_right L (by omega)
          omega
        rw [hq]
        have heq_scr : scr + (((m + off) + 1) * L + rem) = scr + ((m + off) + 1) * L + rem := by ring
        rw [heq_scr, hstep_acc_gt (m + off) (by omega) hoff_lt rem hrem]
        rw [← heq_scr, ← hq]
        exact ih_hi1 t (by
          have : (m + 1) * L = m * L + L := by ring
          omega) ht2
      · have hq : t = (L + 1) * L + ((m + (t - ((L + 1) * L + (m + 1) * L)) / L) + 1) * L +
            (t - ((L + 1) * L + (m + 1) * L)) % L := by
          have := Nat.div_add_mod (t - ((L + 1) * L + (m + 1) * L)) L; rw [Nat.mul_comm L _] at this; ring_nf at *; omega
        set off := (t - ((L + 1) * L + (m + 1) * L)) / L
        set rem := (t - ((L + 1) * L + (m + 1) * L)) % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hoff_pos : 1 ≤ off := Nat.div_pos (by omega) hL
        have hoff_lt : m + off < L := by
          by_contra hge
          have : (L + 1) * L ≤ ((m + off) + 1) * L := Nat.mul_le_mul_right L (by omega)
          omega
        rw [hq]
        have heq_scr : scr + ((L + 1) * L + ((m + off) + 1) * L + rem) =
            scr + (L + 1) * L + ((m + off) + 1) * L + rem := by ring
        rw [heq_scr, hstep_dbl_gt (m + off) (by omega) hoff_lt rem hrem]
        rw [← heq_scr, ← hq]
        exact ih_hi2 t (by
          have : (m + 1) * L = m * L + L := by ring
          omega) ht2
      · set d := t - 2 * (L + 1) * L
        set q := d / L
        set rem := d % L
        have hrem : rem < L := Nat.mod_lt _ (by omega)
        have hqm : m < q := by
          have : 1 ≤ d / L - m := by
            have := Nat.div_le_div_right (c := L) (show (m + 1) * L ≤ d by omega)
            rw [Nat.mul_div_left _ (by omega)] at this; omega
          omega
        have hq_lt : q < L := by
          have hLL : 2 * (L + 1) * L + L * L = (3 * L + 2) * L := by ring
          exact Nat.div_lt_of_lt_mul (by omega)
        have heq_scr : scr + t = scr + 2 * (L + 1) * L + q * L + rem := by
          have hdiv : q * L + rem = d := by
            dsimp [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod d L
          omega
        rw [heq_scr, hstep_sum_gt q hqm hq_lt rem hrem]
        rw [← heq_scr]
        exact ih_hi3 t (by have : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (by omega); omega) ht2
      · by_cases htm : t < (3 * L + 3) * L
        · rw [show scr + t = scr + (3 * L + 2) * L + (t - (3 * L + 2) * L) by omega]
          exact hstep_tmp _ (by omega)
        · rw [show scr + t = scr + (3 * L + 3) * L + (t - (3 * L + 3) * L) by omega]
          exact hstep_mScr _ (by omega)
  have hcomp_eval := hinv L le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (modMulPComp (List.range N) aOff bOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range L).flatMap (modMulStepOps (List.range N) aOff scr K L)) s0 := by
    rw [← hsc_def, modMulPComp, rangeFuel_eq_range hN, evalOps_append, hs0_def]
  have hsc_out : ∀ k, ¬ outP k → evalOps (cnotCopyOps (List.range N) (scr + L * L) dst L) sc k = sc k := fun k hk => by
    have hdisj_copy : (scr + L * L) + L ≤ dst ∨ dst + L ≤ scr + L * L := by
      rcases hds with h | h <;> [right; left] <;> omega
    rw [cnotCopyOps_eval hN hdisj_copy sc k, if_neg (by dsimp [outP] at hk; exact hk)]
  have hb := evalOps_bennett_at outP (modMulPComp (List.range N) aOff bOff scr K L)
    (cnotCopyOps (List.range N) (scr + L * L) dst L) s hcompV hcompW
    (fun k hk => by rw [hsc_def]; exact hsc_out k hk)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · dsimp only [modMulPOps]; exact hb.1 k hk
  · dsimp only [modMulPOps]
    have hdisj_copy : (scr + L * L) + L ≤ dst ∨ dst + L ≤ scr + L * L := by
      rcases hds with h | h <;> [right; left] <;> omega
    rw [hb.2 k hk, hsc_def, cnotCopyOps_eval hN hdisj_copy sc k, if_pos hk]
    have hsc_k : sc k = s k := by
      rw [hsc_eq, hcomp_eval.1 k (by rcases hds with h | h <;> [left; right] <;> omega),
        hs0, if_neg (by rcases hds with h | h <;> omega)]
    have hmod_sum : (∑ j ∈ Finset.range L, if x.testBit j then (2 ^ j * y) % M else 0) % M =
        (∑ j ∈ Finset.range L, if x.testBit j then 2 ^ j * y else 0) % M := by
      have hterm : ∀ j, (if x.testBit j then (2 ^ j * y) % M else 0) % M =
          (if x.testBit j then 2 ^ j * y else 0) % M := fun j => by
        cases x.testBit j <;> simp [Nat.mod_mod]
      rw [Finset.sum_nat_mod]; conv_rhs => rw [Finset.sum_nat_mod]
      simp_rw [hterm]
    have hsc_acc : sc (scr + L * L + (k - dst)) = ((x * y) % M).testBit (k - dst) := by
      rw [hsc_eq, hcomp_eval.2.1 (k - dst) (by omega), hmod_sum, sum_testBit_mul x y L (by omega)]
    rw [hsc_k, hsc_acc]

lemma list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma modAddOps_length_le {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) :
    (modAddOps (List.range N) aOff bOff dst scr K L).length ≤ 25 * L + 2 := by
  have h1 : (rippleAddOps (List.range N) aOff bOff scr (scr + L) L).length = 5 * L := by
    simp [rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
    ring
  have h2 : (modReduceOps (List.range N) dst scr (scr + 2 * L + 1) K L).length ≤ 15 * L + 2 := by
    have hc : (modReduceComp (List.range N) scr (scr + 2 * L + 1) K L).length ≤ 6 * L := by
      simp [modReduceComp, initConstOps, rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
      have : ((List.range L).filter fun i => K.bits[i]?.getD false).length ≤ L :=
        (List.length_filter_le _ _).trans (by simp)
      omega
    have hcp : (modReduceCopy (List.range N) dst scr (scr + 2 * L + 1) L).length = 2 * L + 2 := by
      simp [modReduceCopy, ctrlCopyInvOps, ctrlCopyOps, rangeFuel_eq_range hN]
      omega
    simp [modReduceOps]; omega
  simp [modAddOps]; omega

lemma modSubOps_length_le {N aOff bOff dst scr M K L : ℕ} (hN : L ≤ N) :
    (modSubOps (List.range N) aOff bOff dst scr M K L).length ≤ 41 * L + 4 := by
  have hc : (modSubComp (List.range N) aOff bOff scr M L).length ≤ 13 * L + 1 := by
    simp [modSubComp, initConstOps, rippleAddOps, cnotCopyOps, flipRangeOps, rangeFuel_eq_range hN, List.length_flatMap]
    have : ((List.range L).filter fun i => M.bits[i]?.getD false).length ≤ L :=
      (List.length_filter_le _ _).trans (by simp)
    omega
  have hr : (modReduceOps (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L).length ≤ 15 * L + 2 := by
    have hc1 : (modReduceComp (List.range N) (scr + 4 * L + 1) (scr + 6 * L + 2) K L).length ≤ 6 * L := by
      simp [modReduceComp, initConstOps, rippleAddOps, rangeFuel_eq_range hN, List.length_flatMap]
      have : ((List.range L).filter fun i => K.bits[i]?.getD false).length ≤ L :=
        (List.length_filter_le _ _).trans (by simp)
      omega
    have hcp : (modReduceCopy (List.range N) dst (scr + 4 * L + 1) (scr + 6 * L + 2) L).length = 2 * L + 2 := by
      simp [modReduceCopy, ctrlCopyInvOps, ctrlCopyOps, rangeFuel_eq_range hN]
      omega
    simp [modReduceOps]; omega
  simp [modSubOps]; omega

lemma modMulPOps_length_le {N aOff bOff dst scr K L : ℕ} (hN : L ≤ N) :
    (modMulPOps (List.range N) aOff bOff dst scr K L).length ≤ 112 * L * L + 15 * L := by
  have hstep : ∀ j, (modMulStepOps (List.range N) aOff scr K L j).length ≤ 56 * L + 6 := fun j => by
    have h1 := modAddOps_length_le (N := N) (aOff := scr + j * L) (bOff := scr + (L + 1) * L + j * L)
      (dst := scr + 2 * (L + 1) * L + j * L) (scr := scr + (3 * L + 3) * L) (K := K) hN
    have h2 := muxCopyOps_length N (aOff + j) (scr + 2 * (L + 1) * L + j * L) (scr + j * L) (scr + (j + 1) * L) L
    have h3 : (cnotCopyOps (List.range N) (scr + (L + 1) * L + j * L) (scr + (3 * L + 2) * L) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hN]
    have h4 := modAddOps_length_le (N := N) (aOff := scr + (L + 1) * L + j * L) (bOff := scr + (3 * L + 2) * L)
      (dst := scr + (L + 1) * L + (j + 1) * L) (scr := scr + (3 * L + 3) * L) (K := K) hN
    simp [modMulStepOps]; omega
  have hflat : ((List.range L).flatMap (modMulStepOps (List.range N) aOff scr K L)).length ≤ L * (56 * L + 6) := by
    rw [List.length_flatMap]
    calc (List.map (fun j => (modMulStepOps (List.range N) aOff scr K L j).length) (List.range L)).sum
        ≤ (List.map (fun _ => 56 * L + 6) (List.range L)).sum := by
          have hs : ∀ l : List ℕ, (l.map (fun j => (modMulStepOps (List.range N) aOff scr K L j).length)).sum ≤
              (l.map (fun _ => 56 * L + 6)).sum := fun l => by
            induction l with
            | nil => simp
            | cons j _ ih => simp only [List.map_cons, List.sum_cons]; have := hstep j; omega
          exact hs (List.range L)
      _ = L * (56 * L + 6) := by rw [list_sum_map_const, List.length_range]
  have hcomp : (modMulPComp (List.range N) aOff bOff scr K L).length ≤ L * (56 * L + 6) + L := by
    dsimp [modMulPComp]; rw [rangeFuel_eq_range hN, List.length_append]
    have hc : (cnotCopyOps (List.range N) bOff (scr + (L + 1) * L) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hN]
    omega
  have hcopy : (cnotCopyOps (List.range N) (scr + L * L) dst L).length = L := by
    simp [cnotCopyOps, rangeFuel_eq_range hN]
  simp only [modMulPOps, List.length_append, List.length_reverse]
  have : 2 * (L * (56 * L + 6) + L) + L = 112 * L * L + 15 * L := by ring
  omega

/-! ### `fqAddOps`, `fqSubOps`, `fqScalarMulOps`, `fqMulXOps`, `fqMulOps`, `fqPowOps` -/

lemma fqAddOps_valid {W N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + r * L ≤ bOff ∨ bOff + r * L ≤ aOff)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ dst) :
    ∀ op ∈ fqAddOps (List.range N) r aOff bOff dst scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop
  simp only [fqAddOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ r * L := Nat.mul_le_mul_right L hj
  exact modAddOps_valid hNL hL (by omega) (by omega) (by omega) hscr
    (by rcases hab with h | h <;> [left; right] <;> omega)
    (by rcases had with h | h <;> [left; right] <;> omega)
    (by rcases has with h | h <;> [left; right] <;> omega)
    (by rcases hbd with h | h <;> [left; right] <;> omega)
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqAddOps_wires {P : ℕ → Prop} {N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < 5 * L + 2, P (scr + k)) :
    ∀ op ∈ fqAddOps (List.range N) r aOff bOff dst scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop
  simp only [fqAddOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by
    calc j * L + L = (j + 1) * L := by ring
      _ ≤ r * L := Nat.mul_le_mul_right L hj
  exact modAddOps_wires hNL
    (fun i hi => by rw [show aOff + j * L + i = aOff + (j * L + i) by omega]; exact ha _ (by omega))
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqAddOps_eval {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 5 * L + 2 ≤ W)
    (hab : aOff + r * L ≤ bOff ∨ bOff + r * L ≤ aOff)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 5 * L + 2 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (u v : ℕ → ℕ)
    (hu : ∀ j < r, u j < M) (hv : ∀ j < r, v j < M) (s : ℕ → Bool)
    (ha_val : ∀ j < r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < 5 * L + 2, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqAddOps (List.range N) r aOff bOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqAddOps (List.range N) r aOff bOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((u j + v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((u j + v j) % M).testBit i)) := by
    intro m hm
    induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by
        calc m * L + L = (m + 1) * L := by ring
          _ ≤ r * L := Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)) s
      have hma : ∀ i < L, st (aOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases had with h | h <;> omega)]; exact ha_val m hm i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < 5 * L + 2, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modAddOps_eval (W := W) (aOff := aOff + m * L) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL (by omega) (by omega) (by omega) hscr
        (by rcases hab with h | h <;> [left; right] <;> omega)
        (by rcases had with h | h <;> [left; right] <;> omega)
        (by rcases has with h | h <;> [left; right] <;> omega)
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK (u m) (v m) (hu m hm) (hv m hm) st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
              _ = (j + 1) * L := by ring
              _ ≤ m * L := Nat.mul_le_mul_right L hjm
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje
          rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega,
            ih_out _ (by omega)]
  simpa [fqAddOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqSubOps_valid {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ dst) :
    ∀ op ∈ fqSubOps (List.range N) r aOff bOff dst scr M K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqSubOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modSubOps_valid hNL hL (by omega) (by omega) (by omega) hscr
    (by rcases has with h | h <;> [left; right] <;> omega)
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqSubOps_wires {P : ℕ → Prop} {N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < 9 * L + 3, P (scr + k)) :
    ∀ op ∈ fqSubOps (List.range N) r aOff bOff dst scr M K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqSubOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modSubOps_wires hNL
    (fun i hi => by rw [show aOff + j * L + i = aOff + (j * L + i) by omega]; exact ha _ (by omega))
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqSubOps_eval {W N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + 9 * L + 3 ≤ W)
    (had : aOff + r * L ≤ dst ∨ dst + r * L ≤ aOff)
    (has : aOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ aOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + 9 * L + 3 ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (u v : ℕ → ℕ)
    (hu : ∀ j < r, u j < M) (hv : ∀ j < r, v j < M) (s : ℕ → Bool)
    (ha_val : ∀ j < r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < 9 * L + 3, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqSubOps (List.range N) r aOff bOff dst scr M K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqSubOps (List.range N) r aOff bOff dst scr M K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((M + u j - v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((M + u j - v j) % M).testBit i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by rw [show m * L + L = (m + 1) * L by ring]; exact Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)) s
      have hma : ∀ i < L, st (aOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases had with h | h <;> omega)]; exact ha_val m hm i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < 9 * L + 3, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modSubOps_eval (W := W) (aOff := aOff + m * L) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL (by omega) (by omega) (by omega) hscr
        (by rcases had with h | h <;> [left; right] <;> omega)
        (by rcases has with h | h <;> [left; right] <;> omega)
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK (u m) (v m) (hu m hm) (hv m hm) st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega, ih_out _ (by omega)]
  simpa [fqSubOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqScalarMulOps_valid {W N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (hc : cOff + L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (hcs : cOff + L ≤ scr ∨ scr + modMulScrW L ≤ cOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + modMulScrW L ≤ dst) :
    ∀ op ∈ fqScalarMulOps (List.range N) r cOff bOff dst scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqScalarMulOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modMulPOps_valid hNL hL hc (by omega) (by omega) hscr hcs
    (by rcases hbs with h | h <;> [left; right] <;> omega)
    (by rcases hds with h | h <;> [left; right] <;> omega) op hop'

lemma fqScalarMulOps_wires {P : ℕ → Prop} {N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N)
    (hc : ∀ i < L, P (cOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hd : ∀ i < r * L, P (dst + i)) (hscr : ∀ k < modMulScrW L, P (scr + k)) :
    ∀ op ∈ fqScalarMulOps (List.range N) r cOff bOff dst scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  intro op hop; simp only [fqScalarMulOps, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
  exact modMulPOps_wires hNL hc
    (fun i hi => by rw [show bOff + j * L + i = bOff + (j * L + i) by omega]; exact hb _ (by omega))
    (fun i hi => by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hd _ (by omega))
    hscr op hop'

lemma fqScalarMulOps_eval {W N r cOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) (hL : 1 ≤ L)
    (hc : cOff + L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + modMulScrW L ≤ W)
    (hcd : cOff + L ≤ dst ∨ dst + r * L ≤ cOff) (hcs : cOff + L ≤ scr ∨ scr + modMulScrW L ≤ cOff)
    (hbd : bOff + r * L ≤ dst ∨ dst + r * L ≤ bOff) (hbs : bOff + r * L ≤ scr ∨ scr + modMulScrW L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + modMulScrW L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M) (c : ℕ) (hc_lt : c < M) (v : ℕ → ℕ) (hv : ∀ j < r, v j < M)
    (s : ℕ → Bool) (hc_val : ∀ i < L, s (cOff + i) = c.testBit i)
    (hb_val : ∀ j < r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < modMulScrW L, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqScalarMulOps (List.range N) r cOff bOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqScalarMulOps (List.range N) r cOff bOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) (((c * v j) % M).testBit i)) := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L)) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) (((c * v j) % M).testBit i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      have hm_le : m ≤ r := Nat.le_of_lt hm
      obtain ⟨ih_out, ih_in⟩ := ih hm_le
      have hm1 : m * L + L ≤ r * L := by rw [show m * L + L = (m + 1) * L by ring]; exact Nat.mul_le_mul_right L hm
      have hLr : L ≤ r * L := Nat.le_mul_of_pos_left L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j => modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L)) s
      have hmc : ∀ i < L, st (cOff + i) = c.testBit i := fun i hi => by
        rw [ih_out _ (by rcases hcd with h | h <;> omega)]; exact hc_val i hi
      have hmb : ∀ i < L, st (bOff + m * L + i) = (v m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hbd with h | h <;> omega)]; exact hb_val m hm i hi
      have hmscr : ∀ k < modMulScrW L, st (scr + k) = false := fun k hk => by
        rw [ih_out _ (by rcases hds with h | h <;> omega)]; exact hscr_zero k hk
      have hstep := modMulPOps_eval (W := W) (aOff := cOff) (bOff := bOff + m * L) (dst := dst + m * L) (scr := scr)
        hNL hL hc (by omega) (by omega) hscr
        (by rcases hcd with h | h <;> [left; right] <;> omega) hcs
        (by rcases hbd with h | h <;> [left; right] <;> omega)
        (by rcases hbs with h | h <;> [left; right] <;> omega)
        (by rcases hds with h | h <;> [left; right] <;> omega)
        hM1 hML hK c (v m) hc_lt (hv m hm) st hmc hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (dst + m * L ≤ k ∧ k < dst + m * L + L) := by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + L := h.2
              _ = dst + (m + 1) * L := by ring
        have hm_eq : (m + 1) * L = m * L + L := by ring
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hstep.2 _ (by omega), show dst + j * L + i - (dst + j * L) = i by omega, ih_out _ (by omega)]
  simpa [fqScalarMulOps, rangeFuel_eq_range hNr] using hinv r le_rfl

lemma fqMulXComp_valid {W N : ℕ} (negF : List ℕ) {r xOff scr K L : ℕ}
    (hN : max r L ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff) :
    ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, ValidOp W op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hxlast : (r - 1) * L + L ≤ r * L := by
    rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hL_mod : L ≤ modMulScrW L := by omega
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  rw [hXscrW] at hscr hxs
  intro op hop
  simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.mem_append,
    List.mem_flatMap, List.mem_range] at hop
  rcases hop with ((⟨j, hj, h1⟩ | h2) | h3) | ⟨j, hj, h4⟩
  · have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
    exact initConstOps_valid hNL (by omega) op h1
  · exact fqScalarMulOps_valid hN hL (by omega) (by omega)
      (by omega) (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) (Or.inl (by omega)) op h2
  · exact cnotCopyOps_valid hNL (by omega) (by omega) (Or.inl (by omega)) op h3
  · have hj1 : (j + 1) * L + L ≤ r * L := by
      rw [show (j + 1) * L + L = (j + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have hj0 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    exact modAddOps_valid hNL hL (by omega) (by omega)
      (by omega) (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4

lemma fqMulXComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r xOff scr K L : ℕ}
    (hN : max r L ≤ N) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hscr : ∀ k < fqMulXScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, opAllWires P op := by
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hL_mod : L ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hmem : ∀ off len, off + len ≤ fqMulXScrW r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hxlast : (r - 1) * L + L ≤ r * L := by rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  have hsub_mod : 3 * (r * L) + modMulScrW L ≤ fqMulXScrW r L := by rw [hXscrW]
  intro op hop
  simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.mem_append,
    List.mem_flatMap, List.mem_range] at hop
  rcases hop with ((⟨j, hj, h1⟩ | h2) | h3) | ⟨j, hj, h4⟩
  · have hj1 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L hj
    exact initConstOps_wires hNL (hmem (j * L) L (by rw [hXscrW]; omega)) op h1
  · exact fqScalarMulOps_wires hN
      (fun i hi => by rw [show xOff + (r - 1) * L + i = xOff + ((r - 1) * L + i) by omega]; exact hx _ (by omega))
      (hmem 0 (r * L) (by rw [hXscrW]; omega) |> fun f i hi => by simpa using f i hi)
      (hmem (r * L) (r * L) (by rw [hXscrW]; omega))
      (hmem (3 * (r * L)) (modMulScrW L) hsub_mod) op h2
  · exact cnotCopyOps_wires hNL (fun i hi => ⟨hmem (r * L) L (by rw [hXscrW]; omega) i hi,
      hmem (2 * (r * L)) L (by rw [hXscrW]; omega) i hi⟩) op h3
  · have hj1 : (j + 1) * L + L ≤ r * L := by rw [show (j + 1) * L + L = (j + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have hj0 : j * L + L ≤ r * L := by rw [show j * L + L = (j + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    exact modAddOps_wires hNL
      (fun i hi => by rw [show xOff + j * L + i = xOff + (j * L + i) by omega]; exact hx _ (by omega))
      (fun i hi => by
        rw [show scr + r * L + (j + 1) * L + i = scr + (r * L + (j + 1) * L) + i by omega]
        exact hmem (r * L + (j + 1) * L) L (by rw [hXscrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + 2 * (r * L) + (j + 1) * L + i = scr + (2 * (r * L) + (j + 1) * L) + i by omega]
        exact hmem (2 * (r * L) + (j + 1) * L) L (by rw [hXscrW]; omega) i hi)
      (fun k hk => hmem (3 * (r * L)) (modMulScrW L) hsub_mod k (by dsimp [modMulScrW] at *; omega)) op h4

lemma fqMulXOps_valid {W N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ dst) :
    ∀ op ∈ fqMulXOps (List.range N) negF r xOff dst scr K L, ValidOp W op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have h2R : scr + 2 * (r * L) + r * L = scr + 3 * (r * L) := by ring
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hL_mod : L ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  intro op hop; simp only [fqMulXOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulXComp_valid negF hN1 hL hr hx hscr hxs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd
      (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact fqMulXComp_valid negF hN1 hL hr hx hscr hxs op h3

lemma fqMulXOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqMulXScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulXOps (List.range N) negF r xOff dst scr K L, opAllWires P op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have h2R : 2 * (r * L) + r * L = 3 * (r * L) := by ring
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  intro op hop; simp only [fqMulXOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulXComp_wires negF hN1 hr hx hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + 2 * (r * L) + i = scr + (2 * (r * L) + i) by omega]
      exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqMulXComp_wires negF hN1 hr hx hscr op h3

lemma fqMulXOps_eval {W N : ℕ} (negF : List ℕ) {r xOff dst scr M K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulXScrW r L ≤ W)
    (hxd : xOff + r * L ≤ dst ∨ dst + r * L ≤ xOff)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulXScrW r L ≤ dst)
    (hM1 : 1 ≤ M) (hML : 2 * M < 2 ^ L) (hK : K = 2 ^ L - M)
    (hnegF : ∀ j < r, negF[j]?.getD 0 < M) (u : ℕ → ℕ) (hu : ∀ j < r, u j < M)
    (s : ℕ → Bool)
    (hx_val : ∀ j < r, ∀ i < L, s (xOff + j * L + i) = (u j).testBit i)
    (hscr_zero : ∀ k < fqMulXScrW r L, s (scr + k) = false) :
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → evalOps (fqMulXOps (List.range N) negF r xOff dst scr K L) s k = s k) ∧
    (∀ j < r, ∀ i < L, evalOps (fqMulXOps (List.range N) negF r xOff dst scr K L) s (dst + j * L + i) =
      xor (s (dst + j * L + i)) ((((if j = 0 then 0 else u (j - 1)) + u (r - 1) * (negF[j]?.getD 0)) % M).testBit i)) := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN1
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have hL_mod : L ≤ modMulScrW L := by omega
  have h3R : 3 * (r * L) = 2 * (r * L) + r * L := by ring
  rw [hXscrW] at hscr hxs hds hscr_zero
  let outP := fun k => dst ≤ k ∧ k < dst + r * L
  have hcompV : ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, ValidOp W op :=
    fqMulXComp_valid negF hN1 hL hr hx hscr hxs
  have hcompW : ∀ op ∈ fqMulXComp (List.range N) negF r xOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    fqMulXComp_wires negF hN1 hr (fun i hi => by dsimp [outP]; omega) (fun k hk => by dsimp [outP]; omega)
  have hinit_inv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap (fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L)) s
      (∀ k, k < scr ∨ scr + m * L ≤ k → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (scr + j * L + i) = (negF[j]?.getD 0).testBit i) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      have hm_eq : (m + 1) * L = m * L + L := by ring
      have hm1 : m * L + L ≤ r * L := by rw [← hm_eq]; exact Nat.mul_le_mul_right L hm
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [initConstOps_eval hNL, if_neg (by omega), ih_out k (by rcases hk with h | h <;> [left; right] <;> omega)]
      · rw [initConstOps_eval hNL]
        by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            have := Nat.mul_le_mul_right L (by omega : j + 1 ≤ m)
            rw [show (j + 1) * L = j * L + L by ring] at this; omega
          rw [if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [if_pos (by omega), ih_out _ (by omega),
            show scr + j * L + i = scr + (j * L + i) by omega, hscr_zero _ (by omega),
            Bool.false_xor, show scr + (j * L + i) - (scr + j * L) = i by omega]
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps ((List.range r).flatMap (fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L)) s = s1 := ⟨_, rfl⟩
  have hs1 := hinit_inv r le_rfl
  rw [hs1_def] at hs1
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOps (fqScalarMulOps (List.range N) r (xOff + (r - 1) * L) scr (scr + r * L) (scr + 3 * (r * L)) K L) s1 = s2 := ⟨_, rfl⟩
  have hxlast : (r - 1) * L + L ≤ r * L := by rw [show (r - 1) * L + L = ((r - 1) + 1) * L by ring, show r - 1 + 1 = r by omega]
  have hs2 := fqScalarMulOps_eval (W := W) (N := N) (r := r) (cOff := xOff + (r - 1) * L) (bOff := scr) (dst := scr + r * L) (scr := scr + 3 * (r * L))
    hN1 hL (by omega) (by omega) (by omega) (by omega)
    (by rcases hxs with h | h <;> [left; right] <;> omega)
    (by rcases hxs with h | h <;> [left; right] <;> omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    hM1 hML hK (u (r - 1)) (hu (r - 1) (by omega)) (fun j => negF[j]?.getD 0) hnegF s1
    (fun i hi => by rw [hs1.1 _ (by rcases hxs with h | h <;> [left; right] <;> omega)]; exact hx_val (r - 1) (by omega) i hi)
    hs1.2 (fun k hk => by
      rw [hs1.1 _ (by omega), show scr + 3 * (r * L) + k = scr + (3 * (r * L) + k) by omega]
      exact hscr_zero _ (by omega))
  rw [hs2_def] at hs2
  obtain ⟨s3, hs3_def⟩ : ∃ s3, evalOps (cnotCopyOps (List.range N) (scr + r * L) (scr + 2 * (r * L)) L) s2 = s3 := ⟨_, rfl⟩
  have hR_le : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have hs3 : ∀ k, s3 k = if scr + 2 * (r * L) ≤ k ∧ k < scr + 2 * (r * L) + L then xor (s2 k) (s2 (scr + r * L + (k - (scr + 2 * (r * L))))) else s2 k := by
    rw [← hs3_def]; exact cnotCopyOps_eval hNL (Or.inl (by omega)) s2
  have hadd_inv : ∀ m ≤ r - 1,
      let st := evalOps ((List.range m).flatMap (fun j =>
        modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3
      (∀ k, ¬ (scr + 2 * (r * L) + L ≤ k ∧ k < scr + 2 * (r * L) + (m + 1) * L) → st k = s3 k) ∧
      (∀ j < m, ∀ i < L, st (scr + 2 * (r * L) + (j + 1) * L + i) = ((u j + u (r - 1) * (negF[j + 1]?.getD 0)) % M).testBit i) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k hk => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm_eq : (m + 1) * L = m * L + L := by ring
      have hm2_eq : (m + 1 + 1) * L = (m + 1) * L + L := by ring
      have hL_le_m1 : L ≤ (m + 1) * L := Nat.le_mul_of_pos_left L (by omega)
      have hm1 : (m + 1) * L + L ≤ r * L := by rw [show (m + 1) * L + L = (m + 2) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
      have hm0 : m * L + L ≤ r * L := by rw [← hm_eq]; exact Nat.mul_le_mul_right L (by omega)
      set st := evalOps ((List.range m).flatMap (fun j =>
        modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3
      have hma : ∀ i < L, st (xOff + m * L + i) = (u m).testBit i := fun i hi => by
        rw [ih_out _ (by rcases hxs with h | h <;> intro hbad <;> omega),
          hs3, if_neg (by rcases hxs with h | h <;> omega),
          hs2.1 _ (by rcases hxs with h | h <;> omega),
          hs1.1 _ (by rcases hxs with h | h <;> omega)]
        exact hx_val m (by omega) i hi
      have hmb : ∀ i < L, st (scr + r * L + (m + 1) * L + i) = ((u (r - 1) * (negF[m + 1]?.getD 0)) % M).testBit i := fun i hi => by
        rw [ih_out _ (by omega), hs3, if_neg (by omega), hs2.2 (m + 1) (by omega) i hi,
          hs1.1 _ (by omega), show scr + r * L + (m + 1) * L + i = scr + (r * L + (m + 1) * L + i) by omega,
          hscr_zero _ (by omega), Bool.false_xor]
      have hmscr : ∀ k < 5 * L + 2, st (scr + 3 * (r * L) + k) = false := fun k hk => by
        rw [ih_out _ (by omega), hs3, if_neg (by omega), hs2.1 _ (by omega), hs1.1 _ (by omega),
          show scr + 3 * (r * L) + k = scr + (3 * (r * L) + k) by omega]
        exact hscr_zero _ (by omega)
      have hstep := modAddOps_eval (W := W) (aOff := xOff + m * L) (bOff := scr + r * L + (m + 1) * L)
        (dst := scr + 2 * (r * L) + (m + 1) * L) (scr := scr + 3 * (r * L))
        hNL hL (by omega) (by omega) (by omega) (by omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (by rcases hxs with h | h <;> [left; right] <;> omega)
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK (u m) ((u (r - 1) * (negF[m + 1]?.getD 0)) % M) (hu m (by omega)) (Nat.mod_lt _ (by omega))
        st hma hmb hmscr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · have hk1 : ¬ (scr + 2 * (r * L) + (m + 1) * L ≤ k ∧ k < scr + 2 * (r * L) + (m + 1) * L + L) := by
          intro h; apply hk; constructor <;> omega
        rw [hstep.1 k hk1, ih_out k (by intro h; apply hk; omega)]
      · by_cases hjm : j < m
        · have hj1 : (j + 1) * L + i < (m + 1) * L := by
            have := Nat.mul_le_mul_right L (by omega : j + 2 ≤ m + 1)
            rw [show (j + 2) * L = (j + 1) * L + L by ring] at this; omega
          rw [hstep.1 _ (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje
          rw [hstep.2 _ (by omega), show scr + 2 * (r * L) + (j + 1) * L + i - (scr + 2 * (r * L) + (j + 1) * L) = i by omega,
            ih_out _ (by omega), hs3, if_neg (by omega), hs2.1 _ (by omega), hs1.1 _ (by omega),
            show scr + 2 * (r * L) + (j + 1) * L + i = scr + (2 * (r * L) + (j + 1) * L + i) by omega,
            hscr_zero _ (by omega), Bool.false_xor, Nat.add_mod_mod]
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqMulXComp (List.range N) negF r xOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range (r - 1)).flatMap (fun j =>
      modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L)) s3 := by
    rw [← hsc_def, fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, evalOps_append, evalOps_append,
      evalOps_append, hs1_def, hs2_def, hs3_def]
  have hadd := hadd_inv (r - 1) le_rfl
  rw [← hsc_eq] at hadd
  have hrm1 : (r - 1 + 1) * L = r * L := by rw [show r - 1 + 1 = r by omega]
  have hcopy_disj : scr + 2 * (r * L) + r * L ≤ dst ∨ dst + r * L ≤ scr + 2 * (r * L) := by
    rcases hds with h | h <;> [right; left] <;> omega
  have hb := evalOps_bennett_at outP (fqMulXComp (List.range N) negF r xOff scr K L)
    (cnotCopyOps (List.range N) (scr + 2 * (r * L)) dst (r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hcopy_disj sc k, if_neg hk])
  refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
  · dsimp only [fqMulXOps]; exact hb.1 k hk
  · have hj1 : j * L + i < r * L := by calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                                            _ = (j + 1) * L := by ring
                                            _ ≤ r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqMulXOps]
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hcopy_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega]
    have hsc_dst : sc (dst + j * L + i) = s (dst + j * L + i) := by
      rw [hadd.1 _ (by rcases hds with h | h <;> omega),
        hs3, if_neg (by rcases hds with h | h <;> omega),
        hs2.1 _ (by rcases hds with h | h <;> omega),
        hs1.1 _ (by rcases hds with h | h <;> omega)]
    rw [hsc_dst]; congr 1
    cases j with
    | zero =>
      have hs2_0 := hs2.2 0 hr i hi
      simp only [Nat.zero_mul, Nat.add_zero] at hs2_0
      simp only [Nat.zero_mul, ↓reduceIte, zero_add]
      rw [hadd.1 _ (by omega), hs3, if_pos (by omega), show scr + 2 * (r * L) + i - (scr + 2 * (r * L)) = i by omega,
        hs2.1 _ (by omega), hs1.1 _ (by omega), show scr + 2 * (r * L) + i = scr + (2 * (r * L) + i) by omega,
        hscr_zero _ (by omega), Bool.false_xor, hs2_0,
        hs1.1 _ (by omega), show scr + r * L + i = scr + (r * L + i) by omega,
        hscr_zero _ (by omega), Bool.false_xor]
    | succ j' =>
      have hj' : j' < r - 1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      simpa [Nat.add_assoc] using hadd.2 j' hj' i hi

lemma fqMulComp_valid {W N : ℕ} (negF : List ℕ) {r aOff bOff scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hscr : scr + fqMulScrW r L ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ bOff) :
    ∀ op ∈ fqMulComp (List.range N) negF r aOff bOff scr K L, ValidOp W op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hScrW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  rw [hScrW, hXscrW] at hscr has hbs
  have h_r1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
  have h_2r1 : (2 * r + 1) * (r * L) = 2 * r * (r * L) + r * L := by ring
  have h_3r1 : (3 * r + 1) * (r * L) = 3 * r * (r * L) + r * L := by ring
  have hR_le : r * L ≤ r * (r * L) := Nat.le_mul_of_pos_left (r * L) hr
  have h1_le_3 : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  have h2_le_3 : (2 * r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  intro op hop
  simp only [fqMulComp, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range, List.mem_append] at hop
  rcases hop with ⟨k, hk, (h1 | h2) | h3⟩
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have hk1 : k * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show k * (r * L) + r * L = (k + 1) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk_ge : (r + 1) * (r * L) ≤ (r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulXOps_valid negF hN hL hr (by omega) (by omega) (by rw [hXscrW]; omega) (Or.inl (by omega)) (Or.inl (by omega)) op h1
  · have har : (r - 1 - k) * L + L ≤ r * L := by
      rw [show (r - 1 - k) * L + L = ((r - 1 - k) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk_ge : (2 * r + 1) * (r * L) ≤ (2 * r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqScalarMulOps_valid hN1 hL (by omega) hb (by omega) (by omega)
      (by rcases has with h | h <;> [left; right] <;> omega)
      (by rcases hbs with h | h <;> [left; right] <;> omega)
      (Or.inl (by omega)) op h2
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have h_k1 : (k + 1) * (r * L) = k * (r * L) + r * L := by ring
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk_ge : (r + 1) * (r * L) ≤ (r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk_ge : (2 * r + 1) * (r * L) ≤ (2 * r + 1 + k) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have hak1 : (k + 1) * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show (k + 1) * (r * L) + r * L = (k + 2) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqAddOps_valid hN1 hL (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h3

lemma fqMulComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r aOff bOff scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i))
    (hscr : ∀ k < fqMulScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulComp (List.range N) negF r aOff bOff scr K L, opAllWires P op := by
  have hN1 : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : r ≤ N := le_trans (le_max_left _ _) hN1
  have hScrW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hXscrW : fqMulXScrW r L = 3 * (r * L) + modMulScrW L := rfl
  have hmem : ∀ off len, off + len ≤ fqMulScrW r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hsub_le : (3 * r + 1) * (r * L) + fqMulXScrW r L ≤ fqMulScrW r L := by rw [hScrW]
  have h_r1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
  have h_2r1 : (2 * r + 1) * (r * L) = 2 * r * (r * L) + r * L := by ring
  have h_3r1 : (3 * r + 1) * (r * L) = 3 * r * (r * L) + r * L := by ring
  have hR_le : r * L ≤ r * (r * L) := Nat.le_mul_of_pos_left (r * L) hr
  have h1_le_3 : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  have h2_le_3 : (2 * r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
  intro op hop
  simp only [fqMulComp, rangeFuel_eq_range hNr, List.mem_flatMap, List.mem_range, List.mem_append] at hop
  rcases hop with ⟨k, hk, (h1 | h2) | h3⟩
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have hk1 : k * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show k * (r * L) + r * L = (k + 1) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulXOps_wires (K := K) (L := L) negF hN hr
      (fun i hi => hmem (k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + (r + 1) * (r * L) + k * (r * L) + i = scr + ((r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le) op h1
  · have har : (r - 1 - k) * L + L ≤ r * L := by rw [show (r - 1 - k) * L + L = ((r - 1 - k) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqScalarMulOps_wires (K := K) (L := L) hN1
      (fun i hi => by rw [show aOff + (r - 1 - k) * L + i = aOff + ((r - 1 - k) * L + i) by omega]; exact ha _ (by omega))
      hb
      (fun i hi => by
        rw [show scr + (2 * r + 1) * (r * L) + k * (r * L) + i = scr + ((2 * r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((2 * r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun j hj => hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le j (by rw [hXscrW]; omega)) op h2
  · have h_r1k : (r + 1 + k) * (r * L) = (r + 1) * (r * L) + k * (r * L) := by ring
    have h_2r1k : (2 * r + 1 + k) * (r * L) = (2 * r + 1) * (r * L) + k * (r * L) := by ring
    have h_k1 : (k + 1) * (r * L) = k * (r * L) + r * L := by ring
    have hsk : (r + 1 + k) * (r * L) + r * L ≤ (2 * r + 1) * (r * L) := by rw [show (r + 1 + k) * (r * L) + r * L = (r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have htk : (2 * r + 1 + k) * (r * L) + r * L ≤ (3 * r + 1) * (r * L) := by rw [show (2 * r + 1 + k) * (r * L) + r * L = (2 * r + 1 + (k + 1)) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    have hak1 : (k + 1) * (r * L) + r * L ≤ (r + 1) * (r * L) := by rw [show (k + 1) * (r * L) + r * L = (k + 2) * (r * L) by ring]; exact Nat.mul_le_mul_right (r * L) (by omega)
    exact fqAddOps_wires (K := K) (L := L) hN1
      (fun i hi => by
        rw [show scr + (r + 1) * (r * L) + k * (r * L) + i = scr + ((r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => by
        rw [show scr + (2 * r + 1) * (r * L) + k * (r * L) + i = scr + ((2 * r + 1) * (r * L) + k * (r * L)) + i by omega]
        exact hmem ((2 * r + 1) * (r * L) + k * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun i hi => hmem ((k + 1) * (r * L)) (r * L) (by rw [hScrW]; omega) i hi)
      (fun j hj => hmem ((3 * r + 1) * (r * L)) (fqMulXScrW r L) hsub_le j (by rw [hXscrW]; dsimp [modMulScrW] at *; omega)) op h3

lemma fqMulOps_valid {W N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (ha : aOff + r * L ≤ W) (hb : bOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqMulScrW r L ≤ W)
    (has : aOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ aOff)
    (hbs : bOff + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ bOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqMulScrW r L ≤ dst) :
    ∀ op ∈ fqMulOps (List.range N) negF r aOff bOff dst scr K L, ValidOp W op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hacc : scr + r * (r * L) + r * L ≤ scr + fqMulScrW r L := by
    have : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
    have h1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
    dsimp [fqMulScrW]; omega
  intro op hop; simp only [fqMulOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulComp_valid negF hN hL hr ha hb hscr has hbs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd (by rcases hds with h | h <;> [right; left] <;> omega) op h2
  · exact fqMulComp_valid negF hN hL hr ha hb hscr has hbs op h3

lemma fqMulOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hr : 1 ≤ r)
    (ha : ∀ i < r * L, P (aOff + i)) (hb : ∀ i < r * L, P (bOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqMulScrW r L, P (scr + k)) :
    ∀ op ∈ fqMulOps (List.range N) negF r aOff bOff dst scr K L, opAllWires P op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hacc : r * (r * L) + r * L ≤ fqMulScrW r L := by
    have : (r + 1) * (r * L) ≤ (3 * r + 1) * (r * L) := Nat.mul_le_mul_right _ (by omega)
    have h1 : (r + 1) * (r * L) = r * (r * L) + r * L := by ring
    dsimp [fqMulScrW]; omega
  intro op hop; simp only [fqMulOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqMulComp_wires negF hN hr ha hb hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + r * (r * L) + i = scr + (r * (r * L) + i) by omega]; exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqMulComp_wires negF hN hr ha hb hscr op h3

lemma negFList_lt (D : FieldData) (j : ℕ) (hj : j < D.r) :
    (negFList D)[j]?.getD 0 < D.p := by
  simp only [negFList, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ D.hp.pos

lemma negFList_val (D : FieldData) (j : ℕ) (hj : j < D.r) :
    (negFList D)[j]?.getD 0 = (D.p - (D.f.coeff j).val) % D.p := by
  simp [negFList, hj]

lemma hornerRec_eq (D : FieldData) (u v : ℕ → ℕ) :
    ∀ k ≤ D.r, hornerRec D u v k =
      (∑ i ∈ Finset.range k, ((u (D.r - k + i) : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ i) * polyEvalFq D v := by
  intro k hk
  induction k with
  | zero => simp [hornerRec]
  | succ k ih =>
    have ih' := ih (Nat.le_of_lt hk)
    rw [hornerRec, ih', Finset.sum_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ', add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show D.r - (k + 1) + (i + 1) = D.r - k + i by omega, pow_succ']
      ring
    · simp [show D.r - (k + 1) = D.r - 1 - k by omega]

lemma hornerRec_full (D : FieldData) (u v : ℕ → ℕ) :
    hornerRec D u v D.r = polyEvalFq D u * polyEvalFq D v := by
  have := hornerRec_eq D u v D.r le_rfl
  simpa [polyEvalFq] using this

lemma fqMulOps_eval (D : FieldData) {W N aOff bOff dst scr K L : ℕ}
    (hN : max (D.r * L) (max D.r L) ≤ N) (hL : 1 ≤ L)
    (ha : aOff + D.r * L ≤ W) (hb : bOff + D.r * L ≤ W) (hd : dst + D.r * L ≤ W) (hscr : scr + fqMulScrW D.r L ≤ W)
    (had : aOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ aOff)
    (has : aOff + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ aOff)
    (hbd : bOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ bOff)
    (hbs : bOff + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ bOff)
    (hds : dst + D.r * L ≤ scr ∨ scr + fqMulScrW D.r L ≤ dst)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) (u v : ℕ → ℕ)
    (hu : ∀ j < D.r, u j < D.p) (hv : ∀ j < D.r, v j < D.p)
    (s : ℕ → Bool)
    (ha_val : ∀ j < D.r, ∀ i < L, s (aOff + j * L + i) = (u j).testBit i)
    (hb_val : ∀ j < D.r, ∀ i < L, s (bOff + j * L + i) = (v j).testBit i)
    (hscr_zero : ∀ k < fqMulScrW D.r L, s (scr + k) = false) :
    let st := evalOps (fqMulOps (List.range N) (negFList D) D.r aOff bOff dst scr K L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + D.r * L) → st k = s k) ∧
    ∃ w : ℕ → ℕ, (∀ j < D.r, w j < D.p) ∧
      polyEvalFq D w = polyEvalFq D u * polyEvalFq D v ∧
      ∀ j < D.r, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) ((w j).testBit i) := by
  have hr : 1 ≤ D.r := D.hr
  have hM1 : 1 ≤ D.p := D.hp.pos
  have hN1 : max D.r L ≤ N := le_trans (le_max_right _ _) hN
  have hNr : D.r ≤ N := le_trans (le_max_left _ _) hN1
  have hNR : D.r * L ≤ N := le_trans (le_max_left _ _) hN
  let outP := fun k => dst ≤ k ∧ k < dst + D.r * L
  have hcompV : ∀ op ∈ fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L, ValidOp W op :=
    fqMulComp_valid (negFList D) hN hL hr ha hb hscr has hbs
  have hcompW : ∀ op ∈ fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L, opAllWires (fun k => ¬ outP k) op :=
    fqMulComp_wires (negFList D) hN hr (fun i hi => by dsimp [outP]; omega) (fun i hi => by dsimp [outP]; omega)
      (fun k hk => by dsimp [outP]; omega)
  let stepFn (k : ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
    fun j => ((((if j = 0 then 0 else w (j - 1)) + w (D.r - 1) * (negFList D)[j]?.getD 0) % D.p +
      (u (D.r - 1 - k) * v j) % D.p) % D.p)
  let wSeq : ℕ → (ℕ → ℕ) := Nat.rec (fun _ => 0) stepFn
  have hw_lt : ∀ m, ∀ j < D.r, wSeq m j < D.p := fun m j hj => by
    cases m with
    | zero => exact hM1
    | succ m => exact Nat.mod_lt _ D.hp.pos
  have hw_poly : ∀ m ≤ D.r, polyEvalFq D (wSeq m) = hornerRec D u v m := fun m hm => by
    induction m with
    | zero => simp [wSeq, polyEvalFq_zero, hornerRec]
    | succ m ih =>
      rw [hornerRec, ← ih (Nat.le_of_lt hm)]
      change polyEvalFq D (stepFn m (wSeq m)) = _
      have heq1 : polyEvalFq D (stepFn m (wSeq m)) =
          polyEvalFq D (fun j => ((if j = 0 then 0 else wSeq m (j - 1)) + wSeq m (D.r - 1) * (negFList D)[j]?.getD 0) % D.p) +
          polyEvalFq D (fun j => (u (D.r - 1 - m) * v j) % D.p) := by
        rw [polyEvalFq_add]
      rw [heq1]
      congr 1
      · rw [polyEvalFq_mulX]; apply polyEvalFq_congr; intro j hj; rw [negFList_val D j hj]
      · rw [polyEvalFq_smul]
  have hScrW_eq : fqMulScrW D.r L = (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L := rfl
  have hXscrW_eq : fqMulXScrW D.r L = 3 * (D.r * L) + modMulScrW L := rfl
  have hmodW : 5 * L + 2 ≤ modMulScrW L := by dsimp [modMulScrW]; omega
  have h1_le_3 : (D.r + 1) * (D.r * L) ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
  have h2_le_3 : (2 * D.r + 1) * (D.r * L) ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
  have hR1_eq : (D.r + 1) * (D.r * L) = D.r * (D.r * L) + D.r * L := by ring
  have hR_le : D.r * L ≤ D.r * (D.r * L) := Nat.le_mul_of_pos_left (D.r * L) hr
  have hinv : ∀ m ≤ D.r,
      let st := evalOps ((List.range m).flatMap fun k =>
        fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s
      (∀ k, k < scr ∨ scr + fqMulScrW D.r L ≤ k → st k = s k) ∧
      (∀ j < D.r, ∀ i < L, st (scr + m * (D.r * L) + j * L + i) = (wSeq m j).testBit i) ∧
      (∀ t, m * (D.r * L) + D.r * L ≤ t → t < (D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (D.r + 1) * (D.r * L) + m * (D.r * L) ≤ t → t < (2 * D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (2 * D.r + 1) * (D.r * L) + m * (D.r * L) ≤ t → t < (3 * D.r + 1) * (D.r * L) → st (scr + t) = false) ∧
      (∀ t, (3 * D.r + 1) * (D.r * L) ≤ t → t < fqMulScrW D.r L → st (scr + t) = false) := by
    intro m hm; induction m with
    | zero =>
      refine ⟨fun k _ => rfl, fun j hj i hi => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp [wSeq]
        rw [show scr + j * L + i = scr + (j * L + i) by omega, hscr_zero]
        rw [hScrW_eq]; omega
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t (by rw [hScrW_eq]; omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]; exact hscr_zero t ht2
    | succ m ih =>
      obtain ⟨ih_out, ih_acc, ih_a, ih_s, ih_t, ih_sub⟩ := ih (Nat.le_of_lt hm)
      obtain ⟨st0, hst0_def⟩ : ∃ st0, evalOps ((List.range m).flatMap fun k =>
        fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
        fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s = st0 := ⟨_, rfl⟩
      rw [hst0_def] at ih_out ih_acc ih_a ih_s ih_t ih_sub
      have hm1_eq : (m + 1) * (D.r * L) = m * (D.r * L) + D.r * L := by ring
      have hm_s1_eq : (D.r + 1) * (D.r * L) + (m + 1) * (D.r * L) =
          (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L := by ring
      have hm_t1_eq : (2 * D.r + 1) * (D.r * L) + (m + 1) * (D.r * L) =
          (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L := by ring
      have hm_mul : m * (D.r * L) + D.r * L ≤ (D.r + 1) * (D.r * L) := by
        calc m * (D.r * L) + D.r * L = (m + 1) * (D.r * L) := by ring
             _ ≤ (D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hm_s : (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L ≤ (2 * D.r + 1) * (D.r * L) := by
        calc (D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L = (D.r + 1 + (m + 1)) * (D.r * L) := by ring
             _ ≤ (2 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hm_t : (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L ≤ (3 * D.r + 1) * (D.r * L) := by
        calc (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + D.r * L = (2 * D.r + 1 + (m + 1)) * (D.r * L) := by ring
             _ ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hscr_le : scr + (3 * D.r + 1) * (D.r * L) ≤ W := by
        have hscr' := hscr; rw [hScrW_eq] at hscr'; omega
      have hsub_x_w : scr + (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L ≤ W := by
        have := hscr; rw [hScrW_eq] at this; omega
      have hsub_mul_w : scr + (3 * D.r + 1) * (D.r * L) + modMulScrW L ≤ W := by
        have := hscr; rw [hScrW_eq, hXscrW_eq] at this; omega
      have hsub_add_w : scr + (3 * D.r + 1) * (D.r * L) + (5 * L + 2) ≤ W := by
        have := hscr; rw [hScrW_eq, hXscrW_eq] at this; omega
      have hstep1 := fqMulXOps_eval (W := W) (negFList D)
        (xOff := scr + m * (D.r * L)) (dst := scr + (D.r + 1) * (D.r * L) + m * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN hL hr (by omega) (by omega) hsub_x_w
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK (fun j hj => negFList_lt D j hj) (wSeq m) (hw_lt m) st0
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_acc j hj i hi)
        (fun k hk => by rw [show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]; exact ih_sub _ (by omega) (by rw [hScrW_eq]; omega))
      obtain ⟨st1, hst1_def⟩ : ∃ st1, evalOps (fqMulXOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st0 = st1 := ⟨_, rfl⟩
      rw [hst1_def] at hstep1
      have ha_m : (D.r - 1 - m) * L + L ≤ D.r * L := by
        rw [show (D.r - 1 - m) * L + L = ((D.r - 1 - m) + 1) * L by ring]; exact Nat.mul_le_mul_right L (by omega)
      have hstep2 := fqScalarMulOps_eval (W := W)
        (cOff := aOff + (D.r - 1 - m) * L) (bOff := bOff)
        (dst := scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN1 hL (by omega) hb (by omega) hsub_mul_w
        (by rcases has with h | h
            · left; omega
            · right; rw [hScrW_eq, hXscrW_eq] at h; omega)
        (by rcases has with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq, hXscrW_eq] at h; omega))
        (Or.inl (by omega)) hM1 hML hK (u (D.r - 1 - m)) (hu _ (by omega)) v hv st1
        (fun i hi => by
          rw [hstep1.1 _ (by omega),
            ih_out _ (by rcases has with h | h <;> first | (left; omega) | (right; rw [hScrW_eq] at h; omega))]
          exact ha_val _ (by omega) i hi)
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep1.1 _ (by intro h1; rcases hbs with h | h; omega; rw [hScrW_eq, hXscrW_eq] at h; omega),
            ih_out _ (by rcases hbs with h | h <;> first | (left; omega) | (right; rw [hScrW_eq] at h; omega))]
          exact hb_val j hj i hi)
        (fun k hk => by
          rw [hstep1.1 _ (by omega), show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]
          exact ih_sub _ (by omega) (by rw [hScrW_eq, hXscrW_eq]; omega))
      obtain ⟨st2, hst2_def⟩ : ∃ st2, evalOps (fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - m) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st1 = st2 := ⟨_, rfl⟩
      rw [hst2_def] at hstep2
      have hm1_acc : (m + 1) * (D.r * L) + D.r * L ≤ (D.r + 1) * (D.r * L) := by
        rw [show (m + 1) * (D.r * L) + D.r * L = (m + 2) * (D.r * L) by ring]; exact Nat.mul_le_mul_right (D.r * L) (by omega)
      let dShift := fun j => ((if j = 0 then 0 else wSeq m (j - 1)) + wSeq m (D.r - 1) * (negFList D)[j]?.getD 0) % D.p
      let dTerm := fun j => (u (D.r - 1 - m) * v j) % D.p
      have hstep3 := fqAddOps_eval (W := W)
        (aOff := scr + (D.r + 1) * (D.r * L) + m * (D.r * L))
        (bOff := scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L))
        (dst := scr + (m + 1) * (D.r * L))
        (scr := scr + (3 * D.r + 1) * (D.r * L))
        hN1 hL (by omega) (by omega) (by omega) hsub_add_w
        (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
        (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hM1 hML hK dShift dTerm (fun j _ => Nat.mod_lt _ D.hp.pos) (fun j _ => Nat.mod_lt _ D.hp.pos) st2
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep2.1 _ (by omega), hstep1.2 j hj i hi,
            show scr + (D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i = scr + ((D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i) by omega,
            ih_s _ (by omega) (by omega), Bool.false_xor])
        (fun j hj i hi => by
          have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hstep2.2 j hj i hi,
            show scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i = scr + ((2 * D.r + 1) * (D.r * L) + m * (D.r * L) + j * L + i) by omega,
            hstep1.1 _ (by omega), ih_t _ (by omega) (by omega), Bool.false_xor])
        (fun k hk => by
          rw [hstep2.1 _ (by omega), hstep1.1 _ (by omega),
            show scr + (3 * D.r + 1) * (D.r * L) + k = scr + ((3 * D.r + 1) * (D.r * L) + k) by omega]
          exact ih_sub _ (by omega) (by rw [hScrW_eq, hXscrW_eq]; omega))
      obtain ⟨st3, hst3_def⟩ : ∃ st3, evalOps (fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) st2 = st3 := ⟨_, rfl⟩
      rw [hst3_def] at hstep3
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append, hst0_def,
        evalOps_append, evalOps_append, hst1_def, hst2_def, hst3_def]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
      · rw [hstep3.1 k (by omega), hstep2.1 k (by omega), hstep1.1 k (by omega), ih_out k hk]
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
            _ = (j + 1) * L := by ring
            _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        rw [hstep3.2 j hj i hi, show scr + (m + 1) * (D.r * L) + j * L + i = scr + ((m + 1) * (D.r * L) + j * L + i) by omega,
          hstep2.1 _ (by omega), hstep1.1 _ (by omega), ih_a _ (by omega) (by omega), Bool.false_xor]
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_a t (by omega) ht2
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_s t (by omega) ht2
      · rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_t t (by omega) ht2
      · rw [hScrW_eq, hXscrW_eq] at ht2
        rw [hstep3.1 _ (by omega), hstep2.1 _ (by omega), hstep1.1 _ (by omega)]
        exact ih_sub t ht1 ht2
  have hcomp_eval := hinv D.r le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range D.r).flatMap fun k =>
      fqMulXOps (List.range N) (negFList D) D.r (scr + k * (D.r * L)) (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
      fqScalarMulOps (List.range N) D.r (aOff + (D.r - 1 - k) * L) bOff (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L ++
      fqAddOps (List.range N) D.r (scr + (D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (2 * D.r + 1) * (D.r * L) + k * (D.r * L)) (scr + (k + 1) * (D.r * L)) (scr + (3 * D.r + 1) * (D.r * L)) K L) s := by
    rw [← hsc_def, fqMulComp, rangeFuel_eq_range hNr]
  have hrl_le : D.r * (D.r * L) + D.r * L ≤ (3 * D.r + 1) * (D.r * L) := by
    calc D.r * (D.r * L) + D.r * L = (D.r + 1) * (D.r * L) := by ring
         _ ≤ (3 * D.r + 1) * (D.r * L) := Nat.mul_le_mul_right _ (by omega)
  have hcopy_disj : scr + D.r * (D.r * L) + D.r * L ≤ dst ∨ dst + D.r * L ≤ scr + D.r * (D.r * L) := by
    rcases hds with h | h
    · right; omega
    · left; rw [hScrW_eq] at h; omega
  have hb := evalOps_bennett_at outP (fqMulComp (List.range N) (negFList D) D.r aOff bOff scr K L)
    (cnotCopyOps (List.range N) (scr + D.r * (D.r * L)) dst (D.r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hcopy_disj sc k, if_neg hk])
  refine ⟨fun k hk => ?_, wSeq D.r, hw_lt D.r, ?_, fun j hj i hi => ?_⟩
  · dsimp only [fqMulOps]; exact hb.1 k hk
  · rw [hw_poly D.r le_rfl, hornerRec_full]
  · have hj1 : j * L + i < D.r * L := by
      calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
           _ = (j + 1) * L := by ring
           _ ≤ D.r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqMulOps]
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hcopy_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega, hsc_eq,
      hcomp_eval.1 _ (by rcases hds with h | h <;> [left; right] <;> omega)]
    simpa [Nat.add_assoc] using congrArg (xor (s (dst + j * L + i))) (hcomp_eval.2.1 j hj i hi)

lemma fqPowComp_valid {W N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hscr : scr + fqPowScrW expBits.length r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ xOff) :
    ∀ op ∈ fqPowComp (List.range N) negF expBits r xOff scr K L, ValidOp W op := by
  have hN1 : max (r * L) (max r L) ≤ N := max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hR_pos : 0 < r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (r * L) = (expBits.length + 1) * (r * L) + (expBits.length + 1) * (r * L) := by ring
  have he1 : (expBits.length + 1) * (r * L) ≤ 2 * (expBits.length + 1) * (r * L) := by rw [h2e_eq]; omega
  have he_pos : r * L ≤ (expBits.length + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  rw [hPowW] at hscr hxs
  intro op hop
  simp only [fqPowComp, rangeFuel_eq_range hNE, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_range] at hop
  rcases hop with ((h1 | rfl) | ⟨t, ht, h3 | h4⟩)
  · exact cnotCopyOps_valid hNR hx (by omega)
      (by rcases hxs with h | h <;> [left; right] <;> omega) op h1
  · exact Or.inl ⟨rfl, by dsimp [opX]; omega⟩
  · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulOps_valid (K := K) (L := L) negF hN1 hL hr (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h3
  · split_ifs at h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have hm_mul : (t + 1) * (r * L) = t * (r * L) + r * L := by ring
      exact fqMulOps_valid (K := K) (L := L) negF hN1 hL hr (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) op h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have hm_mul : (t + 1) * (r * L) = t * (r * L) + r * L := by ring
      exact cnotCopyOps_valid hNR (by omega) (by omega) (Or.inl (by omega)) op h4

lemma fqPowComp_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hscr : ∀ k < fqPowScrW expBits.length r L, P (scr + k)) :
    ∀ op ∈ fqPowComp (List.range N) negF expBits r xOff scr K L, opAllWires P op := by
  have hN1 : max (r * L) (max r L) ≤ N := max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hmem : ∀ off len, off + len ≤ fqPowScrW expBits.length r L → ∀ i < len, P (scr + off + i) := fun off len hle i hi => by
    rw [show scr + off + i = scr + (off + i) by omega]; exact hscr (off + i) (by omega)
  have hR_pos : 0 < r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (r * L) = (expBits.length + 1) * (r * L) + (expBits.length + 1) * (r * L) := by ring
  have he1 : (expBits.length + 1) * (r * L) ≤ 2 * (expBits.length + 1) * (r * L) := by rw [h2e_eq]; omega
  have he_pos : r * L ≤ (expBits.length + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  have hsub_le : 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L ≤ fqPowScrW expBits.length r L := by rw [hPowW]
  intro op hop
  simp only [fqPowComp, rangeFuel_eq_range hNE, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_range] at hop
  rcases hop with ((h1 | rfl) | ⟨t, ht, h3 | h4⟩)
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨hx i hi, hmem 0 (r * L) (by rw [hPowW]; omega) i hi⟩) op h1
  · exact Or.inl ⟨rfl, hmem ((expBits.length + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) 0 hR_pos⟩
  · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
      calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
           _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
    exact fqMulOps_wires (K := K) (L := L) negF hN1 hr (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega))
      (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega)) (hmem ((t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega))
      (hmem (2 * (expBits.length + 1) * (r * L)) (fqMulScrW r L) hsub_le) op h3
  · split_ifs at h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      exact fqMulOps_wires (K := K) (L := L) negF hN1 hr
        (fun i hi => by
          rw [show scr + (expBits.length + 1) * (r * L) + t * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + t * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + t * (r * L)) (r * L) (by rw [hPowW]; omega) i hi)
        (hmem (t * (r * L)) (r * L) (by rw [hPowW]; omega))
        (fun i hi => by
          rw [show scr + (expBits.length + 1) * (r * L) + (t + 1) * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) i hi)
        (hmem (2 * (expBits.length + 1) * (r * L)) (fqMulScrW r L) hsub_le) op h4
    · have ht1 : t * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc t * (r * L) + r * L = (t + 1) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      have ht2 : (t + 1) * (r * L) + r * L ≤ (expBits.length + 1) * (r * L) := by
        calc (t + 1) * (r * L) + r * L = (t + 2) * (r * L) := by ring
             _ ≤ (expBits.length + 1) * (r * L) := Nat.mul_le_mul_right (r * L) (by omega)
      exact cnotCopyOps_wires hNR (fun i hi =>
        ⟨by
          rw [show scr + (expBits.length + 1) * (r * L) + t * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + t * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + t * (r * L)) (r * L) (by rw [hPowW]; omega) i hi,
        by
          rw [show scr + (expBits.length + 1) * (r * L) + (t + 1) * (r * L) + i = scr + ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) + i by omega]
          exact hmem ((expBits.length + 1) * (r * L) + (t + 1) * (r * L)) (r * L) (by rw [hPowW]; omega) i hi⟩) op h4

lemma fqPowOps_valid {W N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : xOff + r * L ≤ W) (hd : dst + r * L ≤ W) (hscr : scr + fqPowScrW expBits.length r L ≤ W)
    (hxs : xOff + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ xOff)
    (hds : dst + r * L ≤ scr ∨ scr + fqPowScrW expBits.length r L ≤ dst) :
    ∀ op ∈ fqPowOps (List.range N) negF expBits r xOff dst scr K L, ValidOp W op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hMulW : fqMulScrW r L = (3 * r + 1) * (r * L) + fqMulXScrW r L := rfl
  have hMul_ge : r * L ≤ fqMulScrW r L := by
    rw [hMulW]
    have : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hres_eq : (expBits.length + 1 + expBits.length) * (r * L) + r * L = 2 * (expBits.length + 1) * (r * L) := by ring
  have hres : scr + (expBits.length + 1 + expBits.length) * (r * L) + r * L ≤ scr + fqPowScrW expBits.length r L := by
    rw [hPowW]; omega
  intro op hop; simp only [fqPowOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqPowComp_valid negF expBits hN hL hr hx hscr hxs op h1
  · exact cnotCopyOps_valid hNR (by omega) hd (by rcases hds with h | h <;> [right; left] <;> rw [hPowW] at * <;> omega) op h2
  · exact fqPowComp_valid negF expBits hN hL hr hx hscr hxs op h3

lemma decodeBits_take_succ (bs : List Bool) (t : ℕ) (ht : t < bs.length) :
    decodeBits (bs.take (t + 1)) = decodeBits (bs.take t) + (if bs[t]?.getD false then 2 ^ t else 0) := by
  induction bs generalizing t with
  | nil => simp at ht
  | cons b bs ih =>
    cases t with
    | zero => cases b <;> simp [decodeBits]
    | succ t =>
      simp only [List.take_succ_cons, decodeBits, List.length_cons, List.getElem?_cons_succ] at ht ⊢
      rw [ih t (by omega), Nat.pow_succ']
      by_cases hbt : bs[t]?.getD false = true <;> simp [hbt] <;> ring

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring

lemma fqPowOps_eval (D : FieldData) (expBits : List Bool) {W N xOff dst scr K L : ℕ}
    (hN : max (D.r * L) (max (max D.r L) expBits.length) ≤ N) (hL : 1 ≤ L)
    (hx : xOff + D.r * L ≤ W) (hd : dst + D.r * L ≤ W) (hscr : scr + fqPowScrW expBits.length D.r L ≤ W)
    (hxd : xOff + D.r * L ≤ dst ∨ dst + D.r * L ≤ xOff)
    (hxs : xOff + D.r * L ≤ scr ∨ scr + fqPowScrW expBits.length D.r L ≤ xOff)
    (hds : dst + D.r * L ≤ scr ∨ scr + fqPowScrW expBits.length D.r L ≤ dst)
    (hML : 2 * D.p < 2 ^ L) (hK : K = 2 ^ L - D.p) (u : ℕ → ℕ)
    (hu : ∀ j < D.r, u j < D.p) (s : ℕ → Bool)
    (hx_val : ∀ j < D.r, ∀ i < L, s (xOff + j * L + i) = (u j).testBit i)
    (hscr_zero : ∀ k < fqPowScrW expBits.length D.r L, s (scr + k) = false) :
    let st := evalOps (fqPowOps (List.range N) (negFList D) expBits D.r xOff dst scr K L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + D.r * L) → st k = s k) ∧
    ∃ w : ℕ → ℕ, (∀ j < D.r, w j < D.p) ∧
      polyEvalFq D w = (polyEvalFq D u) ^ (decodeBits expBits) ∧
      ∀ j < D.r, ∀ i < L, st (dst + j * L + i) = xor (s (dst + j * L + i)) ((w j).testBit i) := by
  have hr : 1 ≤ D.r := D.hr
  have hN1 : max (D.r * L) (max D.r L) ≤ N :=
    max_le (le_trans (le_max_left _ _) hN) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNR : D.r * L ≤ N := le_trans (le_max_left _ _) hN1
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  let outP := fun k => dst ≤ k ∧ k < dst + D.r * L
  have hR_pos : 0 < D.r * L := Nat.mul_pos hr hL
  have hPowW : fqPowScrW expBits.length D.r L = 2 * (expBits.length + 1) * (D.r * L) + fqMulScrW D.r L := rfl
  have hMulW : fqMulScrW D.r L = (3 * D.r + 1) * (D.r * L) + fqMulXScrW D.r L := rfl
  have hMul_ge : D.r * L ≤ fqMulScrW D.r L := by
    rw [hMulW]
    have : D.r * L ≤ (3 * D.r + 1) * (D.r * L) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2e_eq : 2 * (expBits.length + 1) * (D.r * L) =
      (expBits.length + 1) * (D.r * L) + (expBits.length + 1) * (D.r * L) := by ring
  have he1 : (expBits.length + 1) * (D.r * L) ≤ 2 * (expBits.length + 1) * (D.r * L) := by rw [h2e_eq]; omega
  have he_pos : D.r * L ≤ (expBits.length + 1) * (D.r * L) := Nat.le_mul_of_pos_left _ (by omega)
  have hcompV : ∀ op ∈ fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L, ValidOp W op :=
    fqPowComp_valid (negFList D) expBits hN hL hr hx hscr hxs
  have hcompW : ∀ op ∈ fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L,
      opAllWires (fun k => ¬ outP k) op :=
    fqPowComp_wires (negFList D) expBits hN hL hr (fun i hi => by dsimp [outP]; omega)
      (fun k hk => by dsimp [outP]; omega)
  rw [hPowW] at hscr hxs hds hscr_zero
  obtain ⟨s1, hs1_def⟩ : ∃ s1, evalOps (cnotCopyOps (List.range N) xOff scr (D.r * L)) s = s1 := ⟨_, rfl⟩
  have hs1 : ∀ k, s1 k = if scr ≤ k ∧ k < scr + D.r * L then xor (s k) (s (xOff + (k - scr))) else s k := by
    rw [← hs1_def]
    exact cnotCopyOps_eval hNR (by rcases hxs with h | h <;> [left; right] <;> omega) s
  obtain ⟨s2, hs2_def⟩ : ∃ s2, evalOp (opX (scr + (expBits.length + 1) * (D.r * L))) s1 = s2 := ⟨_, rfl⟩
  have hs2 : ∀ k, s2 k = if k = scr + (expBits.length + 1) * (D.r * L) then !(s1 (scr + (expBits.length + 1) * (D.r * L))) else s1 k := fun k => by
    rw [← hs2_def]; simp [evalOp, Function.update_apply]
  have hinv : ∀ t ≤ expBits.length,
      let st := evalOps ((List.range t).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2
      (∀ k, k < scr ∨ scr + fqPowScrW expBits.length D.r L ≤ k → st k = s k) ∧
      (∃ sq : ℕ → ℕ, (∀ j < D.r, sq j < D.p) ∧ polyEvalFq D sq = (polyEvalFq D u) ^ (2 ^ t) ∧
        ∀ j < D.r, ∀ i < L, st (scr + t * (D.r * L) + j * L + i) = (sq j).testBit i) ∧
      (∃ rv : ℕ → ℕ, (∀ j < D.r, rv j < D.p) ∧ polyEvalFq D rv = (polyEvalFq D u) ^ (decodeBits (expBits.take t)) ∧
        ∀ j < D.r, ∀ i < L, st (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + j * L + i) = (rv j).testBit i) ∧
      (∀ k, t * (D.r * L) + D.r * L ≤ k → k < (expBits.length + 1) * (D.r * L) → st (scr + k) = false) ∧
      (∀ k, (expBits.length + 1) * (D.r * L) + t * (D.r * L) + D.r * L ≤ k → k < fqPowScrW expBits.length D.r L → st (scr + k) = false) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun k hk => ?_, ⟨u, hu, by simp, fun j hj i hi => ?_⟩,
        ⟨fun j => if j = 0 then 1 else 0, fun j hj => by by_cases hj0 : j = 0 <;> simp [hj0, D.hp.one_lt, D.hp.pos],
          by simp [decodeBits, polyEvalFq_one], fun j hj i hi => ?_⟩,
        fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hPowW] at hk
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero]
        rw [hs2, if_neg (by omega), hs1, if_pos (by omega),
          show scr + j * L + i - scr = j * L + i by omega,
          show scr + j * L + i = scr + (j * L + i) by omega,
          hscr_zero _ (by omega), Bool.false_xor]
        simpa [Nat.add_assoc] using hx_val j hj i hi
      · have hj1 : j * L + i < D.r * L := by
          calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
               _ = (j + 1) * L := by ring
               _ ≤ D.r * L := Nat.mul_le_mul_right L hj
        simp only [List.range_zero, List.flatMap_nil, evalOps_nil, Nat.zero_mul, Nat.add_zero]
        by_cases hj0 : j = 0 ∧ i = 0
        · rcases hj0 with ⟨rfl, rfl⟩
          simp only [Nat.zero_mul, Nat.add_zero, ↓reduceIte, Nat.testBit_zero, Nat.one_mod, Nat.mod_self]
          rw [hs2, if_pos rfl, hs1, if_neg (by omega), hscr_zero _ (by omega)]
          rfl
        · have hji_pos : 0 < j * L + i := by
            by_cases hjz : j = 0
            · subst hjz; omega
            · have := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero hjz); omega
          rw [hs2, if_neg (by omega), hs1, if_neg (by omega),
            show scr + (expBits.length + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + j * L + i) by omega,
            hscr_zero _ (by omega)]
          cases j with
          | zero =>
            simp only [↓reduceIte]
            have hi0 : i ≠ 0 := fun h => hj0 ⟨rfl, h⟩
            simp [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hi0)]
          | succ j' => simp
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]; exact hscr_zero k (by omega)
      · simp only [List.range_zero, List.flatMap_nil, evalOps_nil]
        rw [hPowW] at hk2
        rw [hs2, if_neg (by omega), hs1, if_neg (by omega)]; exact hscr_zero k hk2
    | succ t ih =>
      obtain ⟨ih_out, ⟨sq, hsq_lt, hsq_poly, ih_sq⟩, ⟨rv, hrv_lt, hrv_poly, ih_rv⟩, ih_hi1, ih_hi2⟩ := ih (Nat.le_of_lt ht)
      obtain ⟨st0, hst0_def⟩ : ∃ st0, evalOps ((List.range t).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2 = st0 := ⟨_, rfl⟩
      rw [hst0_def] at ih_out ih_sq ih_rv ih_hi1 ih_hi2
      have hm_mul : (t + 1) * (D.r * L) = t * (D.r * L) + D.r * L := by ring
      have ht1 : t * (D.r * L) + D.r * L ≤ (expBits.length + 1) * (D.r * L) := by
        calc t * (D.r * L) + D.r * L = (t + 1) * (D.r * L) := by ring
             _ ≤ (expBits.length + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have ht2 : (t + 1) * (D.r * L) + D.r * L ≤ (expBits.length + 1) * (D.r * L) := by
        calc (t + 1) * (D.r * L) + D.r * L = (t + 2) * (D.r * L) := by ring
             _ ≤ (expBits.length + 1) * (D.r * L) := Nat.mul_le_mul_right (D.r * L) (by omega)
      have hsub_le : scr + 2 * (expBits.length + 1) * (D.r * L) + fqMulScrW D.r L ≤ W := by omega
      have hmul1 := fqMulOps_eval D (W := W) (aOff := scr + t * (D.r * L)) (bOff := scr + t * (D.r * L))
        (dst := scr + (t + 1) * (D.r * L)) (scr := scr + 2 * (expBits.length + 1) * (D.r * L)) hN1 hL
        (by omega) (by omega) (by omega) hsub_le
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        hML hK sq sq hsq_lt hsq_lt st0
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_sq j hj i hi)
        (fun j hj i hi => by simpa [Nat.add_assoc] using ih_sq j hj i hi)
        (fun k hk => by
          rw [show scr + 2 * (expBits.length + 1) * (D.r * L) + k = scr + (2 * (expBits.length + 1) * (D.r * L) + k) by omega]
          exact ih_hi2 _ (by omega) (by rw [hPowW]; omega))
      obtain ⟨st1, hst1_def⟩ : ∃ st1, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + t * (D.r * L)) (scr + t * (D.r * L)) (scr + (t + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L) st0 = st1 := ⟨_, rfl⟩
      rw [hst1_def] at hmul1
      rcases hmul1 with ⟨hst1_out, sq', hsq'_lt, hsq'_poly, hst1_in⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append, hst0_def,
        evalOps_append, hst1_def]
      by_cases hbit : expBits[t]?.getD false = true
      · rw [if_pos hbit]
        have hmul2 := fqMulOps_eval D (W := W)
          (aOff := scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L))
          (bOff := scr + t * (D.r * L))
          (dst := scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L))
          (scr := scr + 2 * (expBits.length + 1) * (D.r * L)) hN1 hL
          (by omega) (by omega) (by omega) hsub_le
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          hML hK rv sq hrv_lt hsq_lt st1
          (fun j hj i hi => by
            have hj1 : j * L + i < D.r * L := by
              calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                   _ = (j + 1) * L := by ring
                   _ ≤ D.r * L := Nat.mul_le_mul_right L hj
            rw [hst1_out _ (by omega)]; simpa [Nat.add_assoc] using ih_rv j hj i hi)
          (fun j hj i hi => by
            have hj1 : j * L + i < D.r * L := by
              calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                   _ = (j + 1) * L := by ring
                   _ ≤ D.r * L := Nat.mul_le_mul_right L hj
            rw [hst1_out _ (by omega)]; simpa [Nat.add_assoc] using ih_sq j hj i hi)
          (fun k hk => by
            rw [hst1_out _ (by omega), show scr + 2 * (expBits.length + 1) * (D.r * L) + k = scr + (2 * (expBits.length + 1) * (D.r * L) + k) by omega]
            exact ih_hi2 _ (by omega) (by rw [hPowW]; omega))
        obtain ⟨st2, hst2_def⟩ : ∃ st2, evalOps (fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L)) (scr + t * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L) st1 = st2 := ⟨_, rfl⟩
        rw [hst2_def] at hmul2
        rw [hst2_def]
        rcases hmul2 with ⟨hst2_out, rv', hrv'_lt, hrv'_poly, hst2_in⟩
        refine ⟨fun k hk => by rw [hPowW] at hk; rw [hst2_out k (by omega), hst1_out k (by omega), ih_out k (by rw [hPowW]; omega)],
          ⟨sq', hsq'_lt, by rw [hsq'_poly, hsq_poly, Nat.pow_succ', pow_mul]; ring, fun j hj i hi => ?_⟩,
          ⟨rv', hrv'_lt, by rw [hrv'_poly, hrv_poly, hsq_poly, decodeBits_take_succ expBits t ht, if_pos hbit, pow_add], fun j hj i hi => ?_⟩,
          fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hst2_out _ (by omega),
            hst1_in j hj i hi, show scr + (t + 1) * (D.r * L) + j * L + i = scr + ((t + 1) * (D.r * L) + j * L + i) by omega,
            ih_hi1 _ (by omega) (by omega), Bool.false_xor]
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hst2_in j hj i hi, show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) by omega,
            hst1_out _ (by omega), ih_hi2 _ (by omega) (by rw [hPowW]; omega), Bool.false_xor]
        · rw [hst2_out _ (by omega), hst1_out _ (by omega)]; exact ih_hi1 k (by omega) hk2
        · rw [hst2_out _ (by omega), hst1_out _ (by omega)]; exact ih_hi2 k (by omega) hk2
      · rw [if_neg hbit]
        have hdisj_c : scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + D.r * L ≤ scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) ∨
            scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + D.r * L ≤ scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) := Or.inl (by omega)
        have hc := cnotCopyOps_eval hNR hdisj_c st1
        refine ⟨fun k hk => by rw [hPowW] at hk; rw [hc k, if_neg (by omega), hst1_out k (by omega), ih_out k (by rw [hPowW]; omega)],
          ⟨sq', hsq'_lt, by rw [hsq'_poly, hsq_poly, Nat.pow_succ', pow_mul]; ring, fun j hj i hi => ?_⟩,
          ⟨rv, hrv_lt, by rw [hrv_poly, decodeBits_take_succ expBits t ht, if_neg hbit, add_zero], fun j hj i hi => ?_⟩,
          fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hc _, if_neg (by omega),
            hst1_in j hj i hi, show scr + (t + 1) * (D.r * L) + j * L + i = scr + ((t + 1) * (D.r * L) + j * L + i) by omega,
            ih_hi1 _ (by omega) (by omega), Bool.false_xor]
        · have hj1 : j * L + i < D.r * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
                 _ = (j + 1) * L := by ring
                 _ ≤ D.r * L := Nat.mul_le_mul_right L hj
          rw [hc _, if_pos (by omega),
            show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i - (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L)) = j * L + i by omega]
          have hzero : st1 (scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) = false := by
            rw [hst1_out _ (by omega), show scr + (expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i = scr + ((expBits.length + 1) * (D.r * L) + (t + 1) * (D.r * L) + j * L + i) by omega]
            exact ih_hi2 _ (by omega) (by rw [hPowW]; omega)
          have hprev : st1 (scr + (expBits.length + 1) * (D.r * L) + t * (D.r * L) + (j * L + i)) = (rv j).testBit i := by
            rw [hst1_out _ (by omega)]
            simpa [Nat.add_assoc] using ih_rv j hj i hi
          rw [hzero, hprev, Bool.false_xor]
        · rw [hc _, if_neg (by omega), hst1_out _ (by omega)]; exact ih_hi1 k (by omega) hk2
        · rw [hc _, if_neg (by omega), hst1_out _ (by omega)]; exact ih_hi2 k (by omega) hk2
  have hcomp_eval := hinv expBits.length le_rfl
  obtain ⟨sc, hsc_def⟩ : ∃ sc, evalOps (fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L) s = sc := ⟨_, rfl⟩
  have hsc_eq : sc = evalOps ((List.range expBits.length).flatMap fun m =>
      fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
      (if expBits[m]?.getD false then
        fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
       else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2 := by
    rw [← hsc_def, fqPowComp, rangeFuel_eq_range hNE, evalOps_append, evalOps_append, evalOps_cons, evalOps_nil,
      hs1_def, hs2_def]
  have hres_end : (expBits.length + 1 + expBits.length) * (D.r * L) + D.r * L = 2 * (expBits.length + 1) * (D.r * L) := by ring
  have hres_add : (expBits.length + 1 + expBits.length) * (D.r * L) = (expBits.length + 1) * (D.r * L) + expBits.length * (D.r * L) := by ring
  have hres_disj : scr + (expBits.length + 1 + expBits.length) * (D.r * L) + D.r * L ≤ dst ∨
      dst + D.r * L ≤ scr + (expBits.length + 1 + expBits.length) * (D.r * L) := by
    rcases hds with h | h <;> [right; left] <;> omega
  have hb := evalOps_bennett_at outP (fqPowComp (List.range N) (negFList D) expBits D.r xOff scr K L)
    (cnotCopyOps (List.range N) (scr + (expBits.length + 1 + expBits.length) * (D.r * L)) dst (D.r * L)) s hcompV hcompW
    (fun k hk => by rw [hsc_def, cnotCopyOps_eval hNR hres_disj sc k, if_neg hk])
  rcases hcomp_eval with ⟨hcomp_out, _, ⟨rv, hrv_lt, hrv_poly, hcomp_rv⟩, _⟩
  rw [List.take_length] at hrv_poly
  refine ⟨fun k hk => ?_, rv, hrv_lt, hrv_poly, fun j hj i hi => ?_⟩
  · dsimp only [fqPowOps]; exact hb.1 k hk
  · have hj1 : j * L + i < D.r * L := by
      calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
           _ = (j + 1) * L := by ring
           _ ≤ D.r * L := Nat.mul_le_mul_right L hj
    dsimp only [fqPowOps]
    have hdst_out : dst + j * L + i < scr ∨ scr + fqPowScrW expBits.length D.r L ≤ dst + j * L + i := by
      rw [hPowW]; rcases hds with h | h <;> [left; right] <;> omega
    rw [hb.2 _ (by dsimp [outP]; omega), hsc_def, cnotCopyOps_eval hNR hres_disj sc _, if_pos (by omega),
      show dst + j * L + i - dst = j * L + i by omega, hsc_eq, hcomp_out _ hdst_out]
    have hcomp_rv' : evalOps ((List.range expBits.length).flatMap fun m =>
        fqMulOps (List.range N) (negFList D) D.r (scr + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L ++
        (if expBits[m]?.getD false then
          fqMulOps (List.range N) (negFList D) D.r (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (scr + 2 * (expBits.length + 1) * (D.r * L)) K L
         else cnotCopyOps (List.range N) (scr + (expBits.length + 1) * (D.r * L) + m * (D.r * L)) (scr + (expBits.length + 1) * (D.r * L) + (m + 1) * (D.r * L)) (D.r * L))) s2
        (scr + (expBits.length + 1 + expBits.length) * (D.r * L) + (j * L + i)) = (rv j).testBit i := by
      rw [hres_add]
      simpa [Nat.add_assoc] using hcomp_rv j hj i hi
    exact congrArg (xor (s (dst + j * L + i))) hcomp_rv'

/-! ### Section 3B: `encClassOps` circuit and verification -/

def encInW (r dW : ℕ) : ℕ := 4 * r * dW

def encOutW (r labW : ℕ) : ℕ := 1 + 4 * ((r + 1) * labW)

def encOutStart (r dW labW : ℕ) : ℕ := max (encInW r dW) (encOutW r labW)

def encScrStart (r dW labW : ℕ) : ℕ := encOutStart r dW labW + encOutW r labW

def encTotalW (E r dW labW : ℕ) : ℕ :=
  encScrStart r dW labW + 15 * (r * (dW + 2)) + fqPowScrW E r (dW + 2) + 1

def allZeroWiresFuel (fuel : List ℕ) (cOff r dW L : ℕ) : List ℕ :=
  (rangeFuel fuel r).flatMap fun j => (rangeFuel fuel dW).map fun d => cOff + j * L + d

def copyInRegOps (fuel : List ℕ) (e r dW dst L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel ((e * r + j) * dW) (dst + j * L) dW

def copyOutInRegOps (fuel : List ℕ) (e r dW src L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel (src + j * L) ((e * r + j) * dW) dW

def copyOutTagOps (fuel : List ℕ) (r dW labW src dstTag : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel (src + j * (dW + 2)) (dstTag + (j + 1) * labW) dW

def copyFromOutTagOps (fuel : List ℕ) (r dW labW srcTag dst : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap fun j => cnotCopyOps fuel (srcTag + (j + 1) * labW) (dst + j * (dW + 2)) dW

def fwdComp (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r dW labW M K : ℕ) : List Op :=
  let L := dW + 2
  let R := r * L
  let scr := encScrStart r dW labW
  let zFlag := scr + 14 * R
  let workScr := scr + 14 * R + 1
  copyInRegOps fuel 0 r dW scr L ++
  copyInRegOps fuel 1 r dW (scr + R) L ++
  copyInRegOps fuel 2 r dW (scr + 2 * R) L ++
  copyInRegOps fuel 3 r dW (scr + 3 * R) L ++
  allZeroFlagOps (allZeroWiresFuel fuel (scr + 2 * R) r dW L) workScr zFlag ++
  fqPowOps fuel negF expBits r (scr + 2 * R) (scr + 4 * R) workScr K L ++
  fqMulOps fuel negF r scr (scr + 4 * R) (scr + 6 * R) workScr K L ++
  ([opX zFlag] ++ ctrlCopyOps fuel zFlag (scr + 6 * R) (scr + 5 * R) R ++ [opX zFlag]) ++
  fqMulOps fuel negF r (scr + 5 * R) (scr + 3 * R) (scr + 7 * R) workScr K L ++
  fqSubOps fuel r (scr + R) (scr + 7 * R) (scr + 8 * R) workScr M K L ++
  muxCopyOps fuel zFlag scr (scr + 2 * R) (scr + 9 * R) R ++
  muxCopyOps fuel zFlag (scr + 3 * R) (scr + 8 * R) (scr + 10 * R) R ++
  muxCopyOps fuel zFlag (scr + R) (scr + 3 * R) (scr + 11 * R) R ++
  fqPowOps fuel negF expBits r (scr + 10 * R) (scr + 12 * R) workScr K L ++
  fqMulOps fuel negF r (scr + 11 * R) (scr + 12 * R) (scr + 13 * R) workScr K L

def fwdCopyOut (fuel : List ℕ) (r dW labW : ℕ) : List Op :=
  let L := dW + 2
  let R := r * L
  let out := encOutStart r dW labW
  let T := (r + 1) * labW
  let scr := encScrStart r dW labW
  let zFlag := scr + 14 * R
  [opX zFlag, opCnot zFlag out, opX zFlag] ++
  copyOutTagOps fuel r dW labW (scr + 5 * R) (out + 1) ++
  copyOutTagOps fuel r dW labW (scr + 9 * R) (out + 1 + T) ++
  copyOutTagOps fuel r dW labW (scr + 10 * R) (out + 1 + 2 * T) ++
  copyOutTagOps fuel r dW labW (scr + 13 * R) (out + 1 + 3 * T)

def fwdOps (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r dW labW M K : ℕ) : List Op :=
  fwdComp fuel negF expBits r dW labW M K ++
  fwdCopyOut fuel r dW labW ++
  (fwdComp fuel negF expBits r dW labW M K).reverse

def bwdComp (fuel : List ℕ) (negF : List ℕ) (r dW labW K : ℕ) : List Op :=
  let L := dW + 2
  let R := r * L
  let out := encOutStart r dW labW
  let T := (r + 1) * labW
  let scr := encScrStart r dW labW
  let wFlag := scr + 14 * R
  let workScr := scr + 14 * R + 1
  [opCnot out wFlag] ++
  copyFromOutTagOps fuel r dW labW (out + 1) scr ++
  copyFromOutTagOps fuel r dW labW (out + 1 + T) (scr + R) ++
  copyFromOutTagOps fuel r dW labW (out + 1 + 2 * T) (scr + 2 * R) ++
  copyFromOutTagOps fuel r dW labW (out + 1 + 3 * T) (scr + 3 * R) ++
  fqMulOps fuel negF r (scr + 3 * R) (scr + 2 * R) (scr + 4 * R) workScr K L ++
  fqMulOps fuel negF r scr (scr + R) (scr + 5 * R) workScr K L ++
  fqMulOps fuel negF r scr (scr + 4 * R) (scr + 6 * R) workScr K L ++
  fqAddOps fuel r (scr + 6 * R) (scr + 2 * R) (scr + 7 * R) workScr K L ++
  muxCopyOps fuel wFlag (scr + 5 * R) (scr + R) (scr + 8 * R) R ++
  muxCopyOps fuel wFlag (scr + 7 * R) (scr + 4 * R) (scr + 9 * R) R ++
  ctrlCopyOps fuel wFlag (scr + R) (scr + 10 * R) R ++
  muxCopyOps fuel wFlag (scr + 4 * R) (scr + 2 * R) (scr + 11 * R) R

def bwdCopyIn (fuel : List ℕ) (r dW labW : ℕ) : List Op :=
  let L := dW + 2
  let R := r * L
  let scr := encScrStart r dW labW
  copyOutInRegOps fuel 0 r dW (scr + 8 * R) L ++
  copyOutInRegOps fuel 1 r dW (scr + 9 * R) L ++
  copyOutInRegOps fuel 2 r dW (scr + 10 * R) L ++
  copyOutInRegOps fuel 3 r dW (scr + 11 * R) L

def bwdOps (fuel : List ℕ) (negF : List ℕ) (r dW labW K : ℕ) : List Op :=
  bwdComp fuel negF r dW labW K ++
  bwdCopyIn fuel r dW labW ++
  (bwdComp fuel negF r dW labW K).reverse

def encClassOps (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r dW labW M K : ℕ) : List Op :=
  fwdOps fuel negF expBits r dW labW M K ++
  (bwdOps fuel negF r dW labW K).reverse ++
  swapRangeOps fuel 0 (encOutStart r dW labW) (encOutW r labW)

lemma allZeroWiresFuel_eq {N cOff r dW L : ℕ} (hN : max r dW ≤ N) :
    allZeroWiresFuel (List.range N) cOff r dW L =
      (List.range r).flatMap fun j => (List.range dW).map fun d => cOff + j * L + d := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  simp only [allZeroWiresFuel, rangeFuel_eq_range hrN, rangeFuel_eq_range hdN]

lemma allZeroWiresFuel_nodup {N cOff r dW L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L) :
    (allZeroWiresFuel (List.range N) cOff r dW L).Nodup := by
  rw [allZeroWiresFuel_eq hN]
  have hf_inj : ∀ j₁ j₂ d₁ d₂, d₁ < dW → d₂ < dW → cOff + j₁ * L + d₁ = cOff + j₂ * L + d₂ → j₁ = j₂ ∧ d₁ = d₂ := by
    intro j₁ j₂ d₁ d₂ h1 h2 heq
    have hL : 0 < L := by omega
    have hj : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exfalso
        have : j₁ * L + L ≤ j₂ * L := by
          calc j₁ * L + L = (j₁ + 1) * L := by ring
               _ ≤ j₂ * L := Nat.mul_le_mul_right L hlt
        omega
      · rfl
      · exfalso
        have : j₂ * L + L ≤ j₁ * L := by
          calc j₂ * L + L = (j₂ + 1) * L := by ring
               _ ≤ j₁ * L := Nat.mul_le_mul_right L hgt
        omega
    subst hj; exact ⟨rfl, by omega⟩
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => List.Nodup.map (fun d₁ d₂ h => by omega) List.nodup_range, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i₁ i₂ h1 h2 hlt w hw1 hw2
  simp only [List.length_range] at h1 h2
  simp only [List.getElem_range, List.mem_map, List.mem_range] at hw1 hw2
  rcases hw1 with ⟨d₁, hd₁, rfl⟩
  rcases hw2 with ⟨d₂, hd₂, heq⟩
  have := hf_inj i₁ i₂ d₁ d₂ hd₁ hd₂ heq.symm
  omega

lemma allZeroWiresFuel_mem_iff {N cOff r dW L w : ℕ} (hN : max r dW ≤ N) :
    w ∈ allZeroWiresFuel (List.range N) cOff r dW L ↔ ∃ j < r, ∃ d < dW, w = cOff + j * L + d := by
  rw [allZeroWiresFuel_eq hN, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hw⟩; rw [List.mem_map] at hw; rcases hw with ⟨d, hd, rfl⟩
    exact ⟨j, List.mem_range.mp hj, d, List.mem_range.mp hd, rfl⟩
  · rintro ⟨j, hj, d, hd, rfl⟩
    exact ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩⟩

lemma allZeroWiresFuel_length {N cOff r dW L : ℕ} (hN : max r dW ≤ N) :
    (allZeroWiresFuel (List.range N) cOff r dW L).length = r * dW := by
  rw [allZeroWiresFuel_eq hN, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rw [list_sum_map_const, List.length_range]

lemma copyInRegOps_valid {W N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ dst) (hdst : dst + r * L ≤ W) :
    ∀ op ∈ copyInRegOps (List.range N) e r dW dst L, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have h1 : (e * r + j) * dW + dW ≤ (e + 1) * r * dW := by
    calc (e * r + j) * dW + dW = (e * r + (j + 1)) * dW := by ring
      _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
      _ = (e + 1) * r * dW := by ring
  have hj1 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (Or.inl (by omega)) op hop'

lemma copyInRegOps_wires {P : ℕ → Prop} {N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : ∀ k < r * dW, P (e * r * dW + k)) (hdst : ∀ k < r * L, P (dst + k)) :
    ∀ op ∈ copyInRegOps (List.range N) e r dW dst L, opAllWires P op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * dW + dW ≤ r * dW := by calc j * dW + dW = (j + 1) * dW := by ring
                                             _ ≤ r * dW := Nat.mul_le_mul_right dW hj
  have hj2 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_wires hdN (fun i hi => ⟨by
    rw [show (e * r + j) * dW + i = e * r * dW + (j * dW + i) by ring]; exact hin _ (by omega),
    by rw [show dst + j * L + i = dst + (j * L + i) by omega]; exact hdst _ (by omega)⟩) op hop'

lemma copyInRegOps_eval {N e r dW dst L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ dst) (s : ℕ → Bool) :
    let st := evalOps (copyInRegOps (List.range N) e r dW dst L) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * L) → st k = s k) ∧
    (∀ j < r, ∀ i < L, st (dst + j * L + i) =
      if i < dW then xor (s (dst + j * L + i)) (s ((e * r + j) * dW + i)) else s (dst + j * L + i)) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) ((e * r + j) * dW) (dst + j * L) dW) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * L) → st k = s k) ∧
      (∀ j < m, ∀ i < L, st (dst + j * L + i) =
        if i < dW then xor (s (dst + j * L + i)) (s ((e * r + j) * dW + i)) else s (dst + j * L + i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm1 : (e * r + m) * dW + dW ≤ (e + 1) * r * dW := by
        calc (e * r + m) * dW + dW = (e * r + (m + 1)) * dW := by ring
          _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
          _ = (e + 1) * r * dW := by ring
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) ((e * r + j) * dW) (dst + j * L) dW) s
      have hc := cnotCopyOps_eval (src := (e * r + m) * dW) (dst := dst + m * L) hdN (Or.inl (by omega)) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : m * L ≤ (m + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ m)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * L + dW := h.2
              _ ≤ dst + m * L + L := by omega
              _ = dst + (m + 1) * L := by ring)]
        exact ih_out k (by intro h; apply hk; omega)
      · by_cases hjm : j < m
        · have hj1 : j * L + i < m * L := by
            calc j * L + i < j * L + L := Nat.add_lt_add_left hi _
              _ = (j + 1) * L := by ring
              _ ≤ m * L := Nat.mul_le_mul_right L hjm
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _]
          by_cases hid : i < dW
          · rw [if_pos (by omega), if_pos hid, show dst + j * L + i - (dst + j * L) = i by omega,
              ih_out _ (by omega), ih_out _ (by omega)]
          · rw [if_neg (by omega), if_neg hid, ih_out _ (by omega)]
  simpa [copyInRegOps, rangeFuel_eq_range hrN] using hinv r le_rfl

lemma copyOutInRegOps_valid {W N e r dW src L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ src) (hsrc : src + r * L ≤ W) :
    ∀ op ∈ copyOutInRegOps (List.range N) e r dW src L, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyOutInRegOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have h1 : (e * r + j) * dW + dW ≤ (e + 1) * r * dW := by
    calc (e * r + j) * dW + dW = (e * r + (j + 1)) * dW := by ring
      _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
      _ = (e + 1) * r * dW := by ring
  have hj1 : j * L + dW ≤ r * L := by
    have : j * L + L ≤ r * L := by calc j * L + L = (j + 1) * L := by ring
                                        _ ≤ r * L := Nat.mul_le_mul_right L hj
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (Or.inr (by omega)) op hop'

lemma copyOutInRegOps_eval {N e r dW src L : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ L)
    (hin : (e + 1) * r * dW ≤ src) (s : ℕ → Bool) :
    let st := evalOps (copyOutInRegOps (List.range N) e r dW src L) s
    (∀ k, ¬ (e * r * dW ≤ k ∧ k < (e + 1) * r * dW) → st k = s k) ∧
    (∀ j < r, ∀ i < dW, st ((e * r + j) * dW + i) = xor (s ((e * r + j) * dW + i)) (s (src + j * L + i))) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * L) ((e * r + j) * dW) dW) s
      (∀ k, ¬ (e * r * dW ≤ k ∧ k < (e * r + m) * dW) → st k = s k) ∧
      (∀ j < m, ∀ i < dW, st ((e * r + j) * dW + i) = xor (s ((e * r + j) * dW + i)) (s (src + j * L + i))) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm1 : (e * r + m) * dW + dW ≤ (e + 1) * r * dW := by
        calc (e * r + m) * dW + dW = (e * r + (m + 1)) * dW := by ring
          _ ≤ (e * r + r) * dW := Nat.mul_le_mul_right dW (by omega)
          _ = (e + 1) * r * dW := by ring
      have heq_add : (e * r + m) * dW = e * r * dW + m * dW := by ring
      have heq_succ : (e * r + (m + 1)) * dW = (e * r + m) * dW + dW := by ring
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * L) ((e * r + j) * dW) dW) s
      have hc := cnotCopyOps_eval (src := src + m * L) (dst := (e * r + m) * dW) hdN (Or.inr (by omega)) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : (e * r + m) * dW ≤ (e * r + (m + 1)) * dW := Nat.mul_le_mul_right dW (by omega)
      have hjL_le : m * L + dW ≤ r * L := by
        have : m * L + L ≤ r * L := by
          calc m * L + L = (m + 1) * L := by ring
            _ ≤ r * L := Nat.mul_le_mul_right L hm
        omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by omega)]; exact ih_out k (by omega)
      · by_cases hjm : j < m
        · have hj1 : (e * r + j) * dW + i < (e * r + m) * dW := by
            calc (e * r + j) * dW + i < (e * r + j) * dW + dW := Nat.add_lt_add_left hi _
              _ = (e * r + (j + 1)) * dW := by ring
              _ ≤ (e * r + m) * dW := Nat.mul_le_mul_right dW (by omega)
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _, if_pos (by omega), show (e * r + j) * dW + i - (e * r + j) * dW = i by omega,
            ih_out _ (by omega), ih_out _ (by omega)]
  have hfin := hinv r le_rfl
  rw [show e * r + r = (e + 1) * r by ring] at hfin
  simpa [copyOutInRegOps, rangeFuel_eq_range hrN] using hfin

lemma copyOutTagOps_valid {W N r dW labW src dstTag : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW) (hdL2 : dW ≤ dW + 2)
    (hsrc : src + r * (dW + 2) ≤ W) (hdst : dstTag + (r + 1) * labW ≤ W)
    (hdisj : dstTag + (r + 1) * labW ≤ src ∨ src + r * (dW + 2) ≤ dstTag) :
    ∀ op ∈ copyOutTagOps (List.range N) r dW labW src dstTag, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyOutTagOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * (dW + 2) + dW ≤ r * (dW + 2) := by
    have : j * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by calc j * (dW + 2) + (dW + 2) = (j + 1) * (dW + 2) := by ring
                                                             _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hj
    omega
  have hj2 : (j + 1) * labW + dW ≤ (r + 1) * labW := by
    have : (j + 1) * labW + labW ≤ (r + 1) * labW := by calc (j + 1) * labW + labW = (j + 2) * labW := by ring
                                                             _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (by rcases hdisj with h | h <;> [right; left] <;> omega) op hop'

lemma copyOutTagOps_eval {N r dW labW src dstTag : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW)
    (hdisj : dstTag + (r + 1) * labW ≤ src ∨ src + r * (dW + 2) ≤ dstTag) (s : ℕ → Bool) :
    let st := evalOps (copyOutTagOps (List.range N) r dW labW src dstTag) s
    (∀ k, ¬ (dstTag + labW ≤ k ∧ k < dstTag + (r + 1) * labW) → st k = s k) ∧
    (∀ j < r, ∀ i < labW, st (dstTag + (j + 1) * labW + i) =
      if i < dW then xor (s (dstTag + (j + 1) * labW + i)) (s (src + j * (dW + 2) + i)) else s (dstTag + (j + 1) * labW + i)) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * (dW + 2)) (dstTag + (j + 1) * labW) dW) s
      (∀ k, ¬ (dstTag + labW ≤ k ∧ k < dstTag + (m + 1) * labW) → st k = s k) ∧
      (∀ j < m, ∀ i < labW, st (dstTag + (j + 1) * labW + i) =
        if i < dW then xor (s (dstTag + (j + 1) * labW + i)) (s (src + j * (dW + 2) + i)) else s (dstTag + (j + 1) * labW + i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k hk => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm1 : m * (dW + 2) + dW ≤ r * (dW + 2) := by
        have : m * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by calc m * (dW + 2) + (dW + 2) = (m + 1) * (dW + 2) := by ring
                                                                 _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hm
        omega
      have hm2 : (m + 1) * labW + dW ≤ (r + 1) * labW := by
        have : (m + 1) * labW + labW ≤ (r + 1) * labW := by calc (m + 1) * labW + labW = (m + 2) * labW := by ring
                                                                 _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
        omega
      have h1L : 1 * labW = labW := one_mul _
      have hm2' : (m + 1) * labW + labW = (m + 2) * labW := by ring
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (src + j * (dW + 2)) (dstTag + (j + 1) * labW) dW) s
      have hc := cnotCopyOps_eval (src := src + m * (dW + 2)) (dst := dstTag + (m + 1) * labW) hdN
        (by rcases hdisj with h | h <;> [right; left] <;> omega) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : (m + 1) * labW + dW ≤ (m + 1 + 1) * labW := by
        calc (m + 1) * labW + dW ≤ (m + 1) * labW + labW := by omega
             _ = (m + 1 + 1) * labW := by ring
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by
          intro h; apply hk; constructor
          · calc dstTag + labW = dstTag + 1 * labW := by ring
              _ ≤ dstTag + (m + 1) * labW := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
              _ ≤ k := h.1
          · omega)]
        exact ih_out k (by intro h; apply hk; constructor <;> [exact h.1; omega])
      · by_cases hjm : j < m
        · have hj1 : (j + 1) * labW + i < (m + 1) * labW := by
            calc (j + 1) * labW + i < (j + 1) * labW + labW := Nat.add_lt_add_left hi _
                 _ = (j + 2) * labW := by ring
                 _ ≤ (m + 1) * labW := Nat.mul_le_mul_right _ (by omega : j + 2 ≤ m + 1)
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _]
          by_cases hid : i < dW
          · have hj_r : (j + 1) * labW ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
            rw [if_pos (by omega), if_pos hid, show dstTag + (j + 1) * labW + i - (dstTag + (j + 1) * labW) = i by omega,
              ih_out _ (by omega), ih_out _ (by intro h; rcases hdisj with hd | hd <;> omega)]
          · rw [if_neg (by omega), if_neg hid, ih_out _ (by omega)]
  simpa [copyOutTagOps, rangeFuel_eq_range hrN] using hinv r le_rfl

lemma copyFromOutTagOps_valid {W N r dW labW srcTag dst : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW)
    (hsrc : srcTag + (r + 1) * labW ≤ W) (hdst : dst + r * (dW + 2) ≤ W)
    (hdisj : srcTag + (r + 1) * labW ≤ dst ∨ dst + r * (dW + 2) ≤ srcTag) :
    ∀ op ∈ copyFromOutTagOps (List.range N) r dW labW srcTag dst, ValidOp W op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyFromOutTagOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * (dW + 2) + dW ≤ r * (dW + 2) := by
    have : j * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by calc j * (dW + 2) + (dW + 2) = (j + 1) * (dW + 2) := by ring
                                                             _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hj
    omega
  have hj2 : (j + 1) * labW + dW ≤ (r + 1) * labW := by
    have : (j + 1) * labW + labW ≤ (r + 1) * labW := by calc (j + 1) * labW + labW = (j + 2) * labW := by ring
                                                             _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
    omega
  exact cnotCopyOps_valid hdN (by omega) (by omega) (by rcases hdisj with h | h <;> [left; right] <;> omega) op hop'

lemma copyFromOutTagOps_wires {P : ℕ → Prop} {N r dW labW srcTag dst : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW)
    (hsrc : ∀ k < (r + 1) * labW, P (srcTag + k)) (hdst : ∀ k < r * (dW + 2), P (dst + k)) :
    ∀ op ∈ copyFromOutTagOps (List.range N) r dW labW srcTag dst, opAllWires P op := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  intro op hop; simp only [copyFromOutTagOps, rangeFuel_eq_range hrN, List.mem_flatMap, List.mem_range] at hop
  rcases hop with ⟨j, hj, hop'⟩
  have hj1 : j * (dW + 2) + dW ≤ r * (dW + 2) := by
    have : j * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by calc j * (dW + 2) + (dW + 2) = (j + 1) * (dW + 2) := by ring
                                                             _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hj
    omega
  have hj2 : (j + 1) * labW + dW ≤ (r + 1) * labW := by
    have : (j + 1) * labW + labW ≤ (r + 1) * labW := by calc (j + 1) * labW + labW = (j + 2) * labW := by ring
                                                             _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
    omega
  exact cnotCopyOps_wires hdN (fun i hi => ⟨by rw [show srcTag + (j + 1) * labW + i = srcTag + ((j + 1) * labW + i) by omega]; exact hsrc _ (by omega),
    by rw [show dst + j * (dW + 2) + i = dst + (j * (dW + 2) + i) by omega]; exact hdst _ (by omega)⟩) op hop'

lemma copyFromOutTagOps_eval {N r dW labW srcTag dst : ℕ} (hN : max r dW ≤ N) (hdL : dW ≤ labW)
    (hdisj : srcTag + (r + 1) * labW ≤ dst ∨ dst + r * (dW + 2) ≤ srcTag) (s : ℕ → Bool) :
    let st := evalOps (copyFromOutTagOps (List.range N) r dW labW srcTag dst) s
    (∀ k, ¬ (dst ≤ k ∧ k < dst + r * (dW + 2)) → st k = s k) ∧
    (∀ j < r, ∀ i < dW + 2, st (dst + j * (dW + 2) + i) =
      if i < dW then xor (s (dst + j * (dW + 2) + i)) (s (srcTag + (j + 1) * labW + i)) else s (dst + j * (dW + 2) + i)) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hdN : dW ≤ N := le_trans (le_max_right _ _) hN
  have hinv : ∀ m ≤ r,
      let st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (srcTag + (j + 1) * labW) (dst + j * (dW + 2)) dW) s
      (∀ k, ¬ (dst ≤ k ∧ k < dst + m * (dW + 2)) → st k = s k) ∧
      (∀ j < m, ∀ i < dW + 2, st (dst + j * (dW + 2) + i) =
        if i < dW then xor (s (dst + j * (dW + 2) + i)) (s (srcTag + (j + 1) * labW + i)) else s (dst + j * (dW + 2) + i)) := by
    intro m hm; induction m with
    | zero => refine ⟨fun k _ => rfl, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ih_out, ih_in⟩ := ih (Nat.le_of_lt hm)
      have hm0 : m * (dW + 2) + dW ≤ r * (dW + 2) := by
        have : m * (dW + 2) + (dW + 2) ≤ r * (dW + 2) := by
          calc m * (dW + 2) + (dW + 2) = (m + 1) * (dW + 2) := by ring
               _ ≤ r * (dW + 2) := Nat.mul_le_mul_right _ hm
        omega
      have hm1 : (m + 1) * labW + dW ≤ (r + 1) * labW := by
        have : (m + 1) * labW + labW ≤ (r + 1) * labW := by calc (m + 1) * labW + labW = (m + 2) * labW := by ring
                                                                 _ ≤ (r + 1) * labW := Nat.mul_le_mul_right _ (by omega)
        omega
      set st := evalOps ((List.range m).flatMap fun j => cnotCopyOps (List.range N) (srcTag + (j + 1) * labW) (dst + j * (dW + 2)) dW) s
      have hc := cnotCopyOps_eval (src := srcTag + (m + 1) * labW) (dst := dst + m * (dW + 2)) hdN
        (by rcases hdisj with h | h <;> [left; right] <;> omega) st
      dsimp only [st] at hc ih_out ih_in
      have hm_le : m * (dW + 2) ≤ (m + 1) * (dW + 2) := Nat.mul_le_mul_right _ (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalOps_append]
      refine ⟨fun k hk => ?_, fun j hj i hi => ?_⟩
      · rw [hc k, if_neg (by
          intro h; apply hk; constructor
          · omega
          · calc k < dst + m * (dW + 2) + dW := h.2
              _ ≤ dst + m * (dW + 2) + (dW + 2) := by omega
              _ = dst + (m + 1) * (dW + 2) := by ring)]
        exact ih_out k (by intro h; apply hk; omega)
      · by_cases hjm : j < m
        · have hj1 : j * (dW + 2) + i < m * (dW + 2) := by
            calc j * (dW + 2) + i < j * (dW + 2) + (dW + 2) := Nat.add_lt_add_left hi _
                 _ = (j + 1) * (dW + 2) := by ring
                 _ ≤ m * (dW + 2) := Nat.mul_le_mul_right _ hjm
          rw [hc _, if_neg (by omega), ih_in j hjm i hi]
        · have hje : j = m := by omega
          subst hje; rw [hc _]
          by_cases hid : i < dW
          · have hj_r : j * (dW + 2) ≤ r * (dW + 2) := Nat.mul_le_mul_right _ (by omega)
            rw [if_pos (by omega), if_pos hid, show dst + j * (dW + 2) + i - (dst + j * (dW + 2)) = i by omega,
              ih_out _ (by omega), ih_out _ (by intro h; rcases hdisj with hd | hd <;> omega)]
          · rw [if_neg (by omega), if_neg hid, ih_out _ (by omega)]
  simpa [copyFromOutTagOps, rangeFuel_eq_range hrN] using hinv r le_rfl

lemma fqPowOps_wires {P : ℕ → Prop} {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hx : ∀ i < r * L, P (xOff + i)) (hd : ∀ i < r * L, P (dst + i))
    (hscr : ∀ k < fqPowScrW expBits.length r L, P (scr + k)) :
    ∀ op ∈ fqPowOps (List.range N) negF expBits r xOff dst scr K L, opAllWires P op := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hPowW : fqPowScrW expBits.length r L = 2 * (expBits.length + 1) * (r * L) + fqMulScrW r L := rfl
  have hres : (expBits.length + 1 + expBits.length) * (r * L) + r * L ≤ fqPowScrW expBits.length r L := by
    have : (expBits.length + 1 + expBits.length) * (r * L) + r * L = 2 * (expBits.length + 1) * (r * L) := by ring
    rw [hPowW]; omega
  intro op hop; simp only [fqPowOps, List.mem_append, List.mem_reverse] at hop
  rcases hop with (h1 | h2) | h3
  · exact fqPowComp_wires negF expBits hN hL hr hx hscr op h1
  · exact cnotCopyOps_wires hNR (fun i hi => ⟨by
      rw [show scr + (expBits.length + 1 + expBits.length) * (r * L) + i =
        scr + ((expBits.length + 1 + expBits.length) * (r * L) + i) by omega]
      exact hscr _ (by omega), hd i hi⟩) op h2
  · exact fqPowComp_wires negF expBits hN hL hr hx hscr op h3

lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

lemma digitW_eq_bits_length (D : FieldData) : D.digitW = (D.p - 1).bits.length := by
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hle : D.digitW ≤ (D.p - 1).bits.length := by
    unfold FieldData.digitW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hlt := natBits_length_le_iff.mp (le_refl (D.p - 1).bits.length)
    omega
  have hge : (D.p - 1).bits.length ≤ D.digitW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) D.p
    change D.p ≤ 2 ^ D.digitW at hp
    omega
  omega

lemma digit_lt_p (D : FieldData) (x : D.Fq) (j : ℕ) : D.digit x j < D.p :=
  ZMod.val_lt _

lemma two_mul_p_lt_pow_L (D : FieldData) : 2 * D.p < 2 ^ (D.digitW + 2) := by
  have hp_le : D.p ≤ 2 ^ D.digitW := Nat.le_pow_clog (by decide : 1 < 2) D.p
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hdW1 : 1 ≤ D.digitW := digitW_pos D
  have hpow : 1 ≤ 2 ^ D.digitW := Nat.one_le_two_pow
  rw [Nat.pow_add]; norm_num; omega

lemma digit_testBit_of_ge (D : FieldData) (x : D.Fq) (j i : ℕ) (hi : D.digitW ≤ i) :
    (D.digit x j).testBit i = false := by
  have hlt : D.digit x j < 2 ^ D.digitW :=
    lt_of_lt_of_le (digit_lt_p D x j) (Nat.le_pow_clog (by decide : 1 < 2) D.p)
  have hlt_i : D.digit x j < 2 ^ i :=
    lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hi)
  exact Nat.testBit_eq_false_of_lt hlt_i

lemma digit_zero (D : FieldData) (j : ℕ) : D.digit 0 j = 0 := by
  simp [FieldData.digit]

lemma eq_zero_of_testBit_lt {x W : ℕ} (hx : x < 2 ^ W) (ht : ∀ i < W, x.testBit i = false) :
    x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  by_cases hi : i < W
  · exact ht i hi
  · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))

lemma fq_eq_zero_iff_digits_zero (D : FieldData) (x : D.Fq) :
    x = 0 ↔ ∀ j < D.r, D.digit x j = 0 := by
  constructor
  · rintro rfl j _; exact digit_zero D j
  · intro h
    rw [← polyEvalFq_digits D x]
    rw [polyEvalFq_congr D h, polyEvalFq_zero]

lemma fqMulScrW_ge_nine_add_three (r L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    9 * L + 3 ≤ fqMulScrW r L := by
  have hL_le_R : L ≤ r * L := Nat.le_mul_of_pos_left L hr
  have h1_le_LL : L ≤ L * L := Nat.le_mul_of_pos_left L hL
  have h3r1 : r * L ≤ (3 * r + 1) * (r * L) := Nat.le_mul_of_pos_left _ (by omega)
  dsimp [fqMulScrW, fqMulXScrW, modMulScrW]
  omega

lemma fqMulScrW_le_fqPowScrW (E r L : ℕ) : fqMulScrW r L ≤ fqPowScrW E r L := by
  dsimp [fqPowScrW]; omega

lemma fqAddOps_length_le {N r aOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) :
    (fqAddOps (List.range N) r aOff bOff dst scr K L).length ≤ r * (25 * L + 2) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqAddOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modAddOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L).length).sum ≤
      (l.map fun _ => 25 * L + 2).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modAddOps_length_le (N := N) (aOff := aOff + hd * L) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 25 * L + 2) (List.range r)).sum := hs (List.range r)
    _ = r * (25 * L + 2) := by rw [list_sum_map_const, List.length_range]

lemma fqSubOps_length_le {N r aOff bOff dst scr M K L : ℕ} (hN : max r L ≤ N) :
    (fqSubOps (List.range N) r aOff bOff dst scr M K L).length ≤ r * (41 * L + 4) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqSubOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modSubOps (List.range N) (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L).length).sum ≤
      (l.map fun _ => 41 * L + 4).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modSubOps_length_le (N := N) (aOff := aOff + hd * L) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (M := M) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 41 * L + 4) (List.range r)).sum := hs (List.range r)
    _ = r * (41 * L + 4) := by rw [list_sum_map_const, List.length_range]

lemma fqScalarMulOps_length_le {N r cOff bOff dst scr K L : ℕ} (hN : max r L ≤ N) :
    (fqScalarMulOps (List.range N) r cOff bOff dst scr K L).length ≤ r * (112 * L * L + 15 * L) := by
  have hrN : r ≤ N := le_trans (le_max_left _ _) hN
  have hLN : L ≤ N := le_trans (le_max_right _ _) hN
  dsimp [fqScalarMulOps]; rw [rangeFuel_eq_range hrN, List.length_flatMap]
  have hs : ∀ l : List ℕ, (l.map fun j => (modMulPOps (List.range N) cOff (bOff + j * L) (dst + j * L) scr K L).length).sum ≤
      (l.map fun _ => 112 * L * L + 15 * L).sum := fun l => by
    induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := modMulPOps_length_le (N := N) (aOff := cOff) (bOff := bOff + hd * L) (dst := dst + hd * L) (scr := scr) (K := K) hLN; omega
  calc _ ≤ (List.map (fun _ => 112 * L * L + 15 * L) (List.range r)).sum := hs (List.range r)
    _ = r * (112 * L * L + 15 * L) := by rw [list_sum_map_const, List.length_range]

lemma fqMulXOps_length_le {N : ℕ} (negF : List ℕ) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqMulXOps (List.range N) negF r xOff dst scr K L).length ≤ 320 * r * L * L := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNL : L ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNr1 : r - 1 ≤ N := le_trans (Nat.sub_le r 1) hNr
  have hi_len : ((List.range r).flatMap fun j => initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length ≤ r * L := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j => (initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length).sum ≤
        (l.map fun _ => L).sum := fun l => by
      induction l with | nil => simp | cons j js ih =>
        simp only [List.map_cons, List.sum_cons]
        have hhd : (initConstOps (List.range N) (scr + j * L) (negF[j]?.getD 0) L).length ≤ L := by
          simp only [initConstOps, rangeFuel_eq_range hNL, List.length_map]
          exact (List.length_filter_le _ _).trans (by simp)
        omega
    calc _ ≤ (List.map (fun _ => L) (List.range r)).sum := hs (List.range r)
      _ = r * L := by rw [list_sum_map_const, List.length_range]
  have ha_len : ((List.range (r - 1)).flatMap fun j =>
      modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L).length ≤
      r * (25 * L + 2) := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun j =>
        (modAddOps (List.range N) (xOff + j * L) (scr + r * L + (j + 1) * L) (scr + 2 * (r * L) + (j + 1) * L) (scr + 3 * (r * L)) K L).length).sum ≤
        (l.map fun _ => 25 * L + 2).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have := modAddOps_length_le (N := N) (aOff := xOff + hd * L) (bOff := scr + r * L + (hd + 1) * L) (dst := scr + 2 * (r * L) + (hd + 1) * L) (scr := scr + 3 * (r * L)) (K := K) hNL; omega
    calc _ ≤ (List.map (fun _ => 25 * L + 2) (List.range (r - 1))).sum := hs (List.range (r - 1))
      _ = (r - 1) * (25 * L + 2) := by rw [list_sum_map_const, List.length_range]
      _ ≤ r * (25 * L + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hsc_len := fqScalarMulOps_length_le (N := N) (r := r) (cOff := xOff + (r - 1) * L) (bOff := scr) (dst := scr + r * L) (scr := scr + 3 * (r * L)) (K := K) (le_trans (le_max_right _ _) hN)
  have hcomp_len : (fqMulXComp (List.range N) negF r xOff scr K L).length ≤
      r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2) := by
    simp only [fqMulXComp, rangeFuel_eq_range hNr, rangeFuel_eq_range hNr1, List.length_append]
    have hc1 : (cnotCopyOps (List.range N) (scr + r * L) (scr + 2 * (r * L)) L).length = L := by
      simp [cnotCopyOps, rangeFuel_eq_range hNL]
    omega
  have hc2 : (cnotCopyOps (List.range N) (scr + 2 * (r * L)) dst (r * L)).length = r * L := by
    simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have h_num : 2 * (r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2)) + r * L ≤ 320 * r * L * L := by
    have hrL : L ≤ r * L := Nat.le_mul_of_pos_left L hr
    have hrLL : r * L ≤ r * L * L := Nat.le_mul_of_pos_right (r * L) hL
    have : r * L + r * (112 * L * L + 15 * L) + L + r * (25 * L + 2) =
        112 * (r * L * L) + 41 * (r * L) + L + 2 * r := by ring
    have h2r : r ≤ r * L * L := by
      have : r ≤ r * L := Nat.le_mul_of_pos_right r hL; exact le_trans this hrLL
    have h320 : 320 * r * L * L = 320 * (r * L * L) := by ring
    omega
  simp only [fqMulXOps, List.length_append, List.length_reverse]; omega

lemma fqMulOps_length_le {N : ℕ} (negF : List ℕ) {r aOff bOff dst scr K L : ℕ}
    (hN : max (r * L) (max r L) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqMulOps (List.range N) negF r aOff bOff dst scr K L).length ≤ 950 * r * r * L * L := by
  have hNr : r ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNrL : max r L ≤ N := le_trans (le_max_right _ _) hN
  have hstep : ∀ k, (fqMulXOps (List.range N) negF r (scr + k * (r * L)) (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
      fqScalarMulOps (List.range N) r (aOff + (r - 1 - k) * L) bOff (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
      fqAddOps (List.range N) r (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (k + 1) * (r * L)) (scr + (3 * r + 1) * (r * L)) K L).length ≤
      320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2) := fun k => by
    have h1 := fqMulXOps_length_le negF (xOff := scr + k * (r * L)) (dst := scr + (r + 1) * (r * L) + k * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hN hL hr
    have h2 := fqScalarMulOps_length_le (N := N) (r := r) (cOff := aOff + (r - 1 - k) * L) (bOff := bOff) (dst := scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hNrL
    have h3 := fqAddOps_length_le (N := N) (r := r) (aOff := scr + (r + 1) * (r * L) + k * (r * L)) (bOff := scr + (2 * r + 1) * (r * L) + k * (r * L)) (dst := scr + (k + 1) * (r * L)) (scr := scr + (3 * r + 1) * (r * L)) (K := K) hNrL
    simp only [List.length_append]; omega
  have hcomp : (fqMulComp (List.range N) negF r aOff bOff scr K L).length ≤
      r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) := by
    dsimp [fqMulComp]; rw [rangeFuel_eq_range hNr, List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun k =>
        (fqMulXOps (List.range N) negF r (scr + k * (r * L)) (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
          fqScalarMulOps (List.range N) r (aOff + (r - 1 - k) * L) bOff (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (3 * r + 1) * (r * L)) K L ++
          fqAddOps (List.range N) r (scr + (r + 1) * (r * L) + k * (r * L)) (scr + (2 * r + 1) * (r * L) + k * (r * L)) (scr + (k + 1) * (r * L)) (scr + (3 * r + 1) * (r * L)) K L).length).sum ≤
        (l.map fun _ => 320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := hstep hd; omega
    calc _ ≤ (List.map (fun _ => 320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) (List.range r)).sum := hs (List.range r)
      _ = r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2)) := by rw [list_sum_map_const, List.length_range]
  have hc : (cnotCopyOps (List.range N) (scr + r * (r * L)) dst (r * L)).length = r * L := by
    simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hrL2 : r * L ≤ r * r * L * L := by
    have h1 : r ≤ r * r := Nat.le_mul_of_pos_right r hr
    have h2 : L ≤ L * L := Nat.le_mul_of_pos_right L hL
    calc r * L ≤ (r * r) * (L * L) := Nat.mul_le_mul h1 h2
      _ = r * r * L * L := by ring
  have hbound : 2 * (r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2))) + r * L ≤ 950 * r * r * L * L := by
    have hrr : r * r ≤ r * r * L * L := by
      have : 1 ≤ L * L := Nat.mul_pos hL hL
      calc r * r = (r * r) * 1 := by ring
           _ ≤ (r * r) * (L * L) := Nat.mul_le_mul_left _ this
           _ = r * r * L * L := by ring
    have hrrL : r * r * L ≤ r * r * L * L := Nat.le_mul_of_pos_right _ hL
    have : 2 * (r * (320 * r * L * L + r * (112 * L * L + 15 * L) + r * (25 * L + 2))) =
        864 * (r * r * L * L) + 80 * (r * r * L) + 4 * (r * r) := by ring
    have h950 : 950 * r * r * L * L = 950 * (r * r * L * L) := by ring
    omega
  simp only [fqMulOps, List.length_append, List.length_reverse]; omega

lemma fqPowOps_length_le {N : ℕ} (negF : List ℕ) (expBits : List Bool) {r xOff dst scr K L : ℕ}
    (hN : max (r * L) (max (max r L) expBits.length) ≤ N) (hL : 1 ≤ L) (hr : 1 ≤ r) :
    (fqPowOps (List.range N) negF expBits r xOff dst scr K L).length ≤ 3810 * (expBits.length + 1) * r * r * L * L := by
  have hNR : r * L ≤ N := le_trans (le_max_left _ _) hN
  have hNE : expBits.length ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNmul : max (r * L) (max r L) ≤ N := max_le hNR (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  let E := expBits.length
  let R := r * L
  have hrrLL : R ≤ r * r * L * L := by
    calc R = r * L := rfl
      _ ≤ (r * r) * (L * L) := Nat.mul_le_mul (Nat.le_mul_of_pos_right r hr) (Nat.le_mul_of_pos_right L hL)
      _ = r * r * L * L := by ring
  have h1_rrLL : 1 ≤ r * r * L * L := le_trans (Nat.mul_pos hr hL) hrrLL
  have hstep : ∀ t, (fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
      (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
       else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length ≤ 1900 * r * r * L * L := fun t => by
    have hm1 := fqMulOps_length_le negF (aOff := scr + t * R) (bOff := scr + t * R) (dst := scr + (t + 1) * R) (scr := scr + 2 * (E + 1) * R) (K := K) hNmul hL hr
    have hm2 := fqMulOps_length_le negF (aOff := scr + (E + 1) * R + t * R) (bOff := scr + t * R) (dst := scr + (E + 1) * R + (t + 1) * R) (scr := scr + 2 * (E + 1) * R) (K := K) hNmul hL hr
    have hc : (cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R).length = R := by
      dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
    have h1900 : 1900 * r * r * L * L = 1900 * (r * r * L * L) := by ring
    have h950 : 950 * r * r * L * L = 950 * (r * r * L * L) := by ring
    rw [List.length_append]
    split_ifs <;> omega
  have hflat : ((List.range E).flatMap fun t =>
      fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
      (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
       else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length ≤ E * (1900 * r * r * L * L) := by
    rw [List.length_flatMap]
    have hs : ∀ l : List ℕ, (l.map fun t =>
        (fqMulOps (List.range N) negF r (scr + t * R) (scr + t * R) (scr + (t + 1) * R) (scr + 2 * (E + 1) * R) K L ++
        (if expBits[t]?.getD false then fqMulOps (List.range N) negF r (scr + (E + 1) * R + t * R) (scr + t * R) (scr + (E + 1) * R + (t + 1) * R) (scr + 2 * (E + 1) * R) K L
         else cnotCopyOps (List.range N) (scr + (E + 1) * R + t * R) (scr + (E + 1) * R + (t + 1) * R) R)).length).sum ≤
        (l.map fun _ => 1900 * r * r * L * L).sum := fun l => by
      induction l with | nil => simp | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; have := hstep hd; omega
    calc _ ≤ (List.map (fun _ => 1900 * r * r * L * L) (List.range E)).sum := hs (List.range E)
      _ = E * (1900 * r * r * L * L) := by rw [list_sum_map_const, List.length_range]
  have hc0 : (cnotCopyOps (List.range N) xOff scr R).length = R := by dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hc1 : (cnotCopyOps (List.range N) (scr + (E + 1 + E) * R) dst R).length = R := by dsimp only [R]; simp [cnotCopyOps, rangeFuel_eq_range hNR]
  have hcomp : (fqPowComp (List.range N) negF expBits r xOff scr K L).length ≤ R + 1 + E * (1900 * r * r * L * L) := by
    simp only [fqPowComp, rangeFuel_eq_range hNE, List.length_append, List.length_singleton]
    dsimp only [R, E] at hc0 hflat ⊢
    omega
  simp only [fqPowOps, List.length_append, List.length_reverse]
  have h_final : 2 * (R + 1 + E * (1900 * r * r * L * L)) + R ≤ 3810 * (E + 1) * r * r * L * L := by
    have : 2 * (R + 1 + E * (1900 * r * r * L * L)) + R = 3800 * (E * (r * r * L * L)) + 3 * R + 2 := by ring
    have : E * (1900 * r * r * L * L) = 1900 * (E * (r * r * L * L)) := by ring
    have : 3810 * (E + 1) * r * r * L * L = 3810 * (E * (r * r * L * L)) + 3810 * (r * r * L * L) := by ring
    omega
  dsimp only [R, E] at hc1 hcomp h_final ⊢
  omega


end BaseFieldProgramCoreRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL

namespace BranchOutputArithmeticRL

def expressionValues (D : FieldData) (a b : D.Fq) : ℕ → D.Fq :=
  fun n =>
  let u := D.F.coeff 1
  let v := D.F.coeff 0
  let c := 1+a
  let den := denominator D c b
  let d := den^(D.q-2)
  [a,b,1,u,v,c,c*b,u*(c*b),c*c,b*b,v*(b*b),c*c-u*(c*b),den,d,
    c^(D.q-2),u*b,c-u*b,(c-u*b)*d,1-(c-u*b)*d,b*d,a-1].getD n 0

def interpret (D : FieldData) (v : ℕ → D.Fq) : Instruction → D.Fq
  | .add a b => v a+v b
  | .sub a b => v a-v b
  | .mul a b => v a*v b
  | .power a => v a^(D.q-2)

def validInstruction (t : ℕ) : Instruction → Prop
  | .add a b => a < t ∧ b < t ∧ a≠b
  | .sub a b => a < t ∧ b < t
  | .mul a b => a < t ∧ b < t
  | .power a => a < t

lemma program_valid (j : ℕ) (hj : j < program.length) :
    validInstruction (5+j) (program[j]) := by
  have h : j < 16 := hj
  interval_cases j <;> simp [program,validInstruction] <;> omega

lemma program_values (D : FieldData) (a b : D.Fq) (j : ℕ) (hj : j < program.length) :
    interpret D (expressionValues D a b) (program[j]) = expressionValues D a b (5+j) := by
  have h : j < 16 := hj
  interval_cases j <;> simp [interpret,program,expressionValues,denominator,mul_assoc]

def Read (D : FieldData) (s : ℕ → Bool) (off : ℕ) (x : D.Fq) : Prop :=
  ∀ j < D.r,∀ i < D.labW,s (off+j*D.labW+i)=(D.digit x j).testBit i

def XorWord (D : FieldData) (s : ℕ → Bool) (off : ℕ) (x : D.Fq) : ℕ → Bool := fun k=>
  if off ≤ k ∧ k < off+wordSize D then
    xor (s k) ((D.digit x ((k-off)/D.labW)).testBit ((k-off)%D.labW)) else s k

lemma xorWord_out (D : FieldData) (s : ℕ → Bool) (off : ℕ) (x : D.Fq) (k : ℕ)
    (hk : ¬(off ≤ k ∧ k < off+wordSize D)) : XorWord D s off x k=s k := by
  simp [XorWord,hk]

lemma xorWord_in (D : FieldData) (s : ℕ → Bool) (off : ℕ) (x : D.Fq)
    (j : ℕ) (hj : j < D.r) (i : ℕ) (hi : i < D.labW) :
    XorWord D s off x (off+j*D.labW+i)=xor (s (off+j*D.labW+i)) ((D.digit x j).testBit i) := by
  have hw : 0 < D.labW := Nat.clog_pos (by decide) (by have := D.one_lt_q; nlinarith)
  have hb : j*D.labW+i < D.r*D.labW := by
    calc _ < (j+1)*D.labW := by simpa [Nat.add_mul] using Nat.add_lt_add_left hi (j*D.labW)
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  have hd : (j*D.labW+i)/D.labW=j := by
    rw [add_comm,Nat.add_mul_div_right _ _ hw,Nat.div_eq_of_lt hi]; omega
  have hm : (j*D.labW+i)%D.labW=i := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]
  simp [XorWord,wordSize,show off ≤ off+j*D.labW+i by omega,show off+j*D.labW+i < off+D.r*D.labW by omega,
    show off+j*D.labW+i-off=j*D.labW+i by omega,hd,hm]

lemma state_eq_xorWord (D : FieldData) (s t : ℕ → Bool) (off : ℕ) (x : D.Fq)
    (hout : ∀ k,¬(off ≤ k ∧ k < off+wordSize D) → t k=s k)
    (hin : ∀ j < D.r,∀ i < D.labW,t (off+j*D.labW+i)=xor (s (off+j*D.labW+i)) ((D.digit x j).testBit i)) :
    t=XorWord D s off x := by
  funext k
  by_cases hk : off ≤ k ∧ k < off+wordSize D
  · have hw : 0 < D.labW := Nat.clog_pos (by decide) (by have := D.one_lt_q; nlinarith)
    have hr : (k-off)/D.labW < D.r := (Nat.div_lt_iff_lt_mul hw).mpr (by dsimp [wordSize] at hk; omega)
    have hm : (k-off)%D.labW < D.labW := Nat.mod_lt _ hw
    have he : off+((k-off)/D.labW)*D.labW+(k-off)%D.labW=k := by
      have h := Nat.div_add_mod (k-off) D.labW
      rw [Nat.mul_comm] at h
      omega
    rw [←he,hin _ hr _ hm,xorWord_in D s off x _ hr _ hm]
  · rw [hout k hk,xorWord_out D s off x k hk]

lemma two_mul_p_lt (D : FieldData) (hq : 2 < D.q) : 2*D.p < 2^D.labW := by
  have hpq : D.p ≤ D.q := by change D.p ≤ D.p^D.r; exact Nat.le_self_pow D.hr.ne' D.p
  have hpow : D.q^2 ≤ 2^D.labW := Nat.le_pow_clog (by decide : 1 < 2) _
  nlinarith

lemma digits_unique (D : FieldData) (w : ℕ → ℕ) (hw : ∀ j < D.r,w j < D.p) (x : D.Fq)
    (hx : polyEvalFq D w=x) : ∀ j < D.r,w j=D.digit x j := by
  intro j hj
  rw [←hx,digit_polyEvalFq D w hw j hj]

lemma digit_add (D : FieldData) (a b : D.Fq) (j : ℕ) (hj : j < D.r) :
    (D.digit a j+D.digit b j)%D.p=D.digit (a+b) j := by
  apply digits_unique D _ (fun _ _=>Nat.mod_lt _ D.hp.pos) _ _ j hj
  rw [←polyEvalFq_add,polyEvalFq_digits,polyEvalFq_digits]

lemma digit_sub (D : FieldData) (a b : D.Fq) (j : ℕ) (hj : j < D.r) :
    (D.p+D.digit a j-D.digit b j)%D.p=D.digit (a-b) j := by
  apply digits_unique D _ (fun _ _=>Nat.mod_lt _ D.hp.pos) _ _ j hj
  rw [←polyEvalFq_sub _ _ _ (fun _ _=>digit_lt_p D _ _) (fun _ _=>digit_lt_p D _ _),
    polyEvalFq_digits,polyEvalFq_digits]


lemma labW_pos (D : FieldData) : 0 < D.labW :=
  Nat.clog_pos (by decide) (by have := D.one_lt_q; nlinarith)

lemma ready_small (D : FieldData) {N : ℕ} (h : Ready D N) : max D.r D.labW ≤ N := by
  dsimp [Ready] at h; omega
lemma ready_mul (D : FieldData) {N : ℕ} (h : Ready D N) :
    max (D.r*D.labW) (max D.r D.labW) ≤ N := by
  dsimp [Ready,wordSize] at h; omega
lemma scratch_add (D : FieldData) : 5*D.labW+2 ≤ scratchSize D := by
  have := le_max_left (9*D.labW+3) (fqPowScrW (D.q-2).bits.length D.r D.labW)
  dsimp [scratchSize]; omega
lemma scratch_sub (D : FieldData) : 9*D.labW+3 ≤ scratchSize D := le_max_left _ _
lemma scratch_mul (D : FieldData) : fqMulScrW D.r D.labW ≤ scratchSize D := by
  have := le_max_right (9*D.labW+3) (fqPowScrW (D.q-2).bits.length D.r D.labW)
  dsimp [scratchSize,fqPowScrW] at *; omega
lemma scratch_pow (D : FieldData) : fqPowScrW (D.q-2).bits.length D.r D.labW ≤ scratchSize D := le_max_right _ _

lemma word_before (D : FieldData) {start scr n a : ℕ}
    (h : start+(n+1)*wordSize D ≤ scr) (ha : a ≤ n) :
    wordAt D start a+wordSize D ≤ scr := by
  have hh := Nat.mul_le_mul_right (wordSize D) (Nat.add_le_add_right ha 1)
  dsimp [wordAt]; simp only [Nat.add_mul,Nat.one_mul] at h hh; omega

lemma word_disjoint (D : FieldData) {start a b : ℕ} (h : a≠b) :
    wordAt D start a+wordSize D ≤ wordAt D start b ∨
    wordAt D start b+wordSize D ≤ wordAt D start a := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left
    have := Nat.mul_le_mul_right (wordSize D) h
    dsimp [wordAt]; simp only [Nat.succ_mul] at this; omega
  · right
    have := Nat.mul_le_mul_right (wordSize D) h
    dsimp [wordAt]; simp only [Nat.succ_mul] at this; omega

lemma stage_valid (D : FieldData) {W N start scr n : ℕ} (ins : Instruction)
    (hN : Ready D N) (hn : start+(n+1)*wordSize D ≤ scr)
    (hW : scr+scratchSize D ≤ W) (hi : validInstruction n ins) :
    ∀ op∈stage D (List.range N) start scr n ins, ValidOp W op := by
  have hL := labW_pos D
  have hd := word_before D hn (le_refl n)
  have hadd := scratch_add D
  have hsub := scratch_sub D
  have hmul := scratch_mul D
  have hpow := scratch_pow D
  cases ins with
  | add a b =>
    obtain ⟨ha,hb,hab⟩ := hi
    have has := word_before D hn (Nat.le_of_lt ha)
    have hbs := word_before D hn (Nat.le_of_lt hb)
    exact fqAddOps_valid (ready_small D hN) hL (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega)
      (word_disjoint D hab) (word_disjoint D (by dsimp only [wordSize] at *; omega : a≠n)) (.inl has)
      (word_disjoint D (by dsimp only [wordSize] at *; omega : b≠n)) (.inl hbs) (.inl hd)
  | sub a b =>
    obtain ⟨ha,hb⟩ := hi
    have has := word_before D hn (Nat.le_of_lt ha)
    have hbs := word_before D hn (Nat.le_of_lt hb)
    exact fqSubOps_valid (ready_small D hN) hL (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega)
      (.inl has) (.inl hbs) (.inl hd)
  | mul a b =>
    obtain ⟨ha,hb⟩ := hi
    have has := word_before D hn (Nat.le_of_lt ha)
    have hbs := word_before D hn (Nat.le_of_lt hb)
    exact fqMulOps_valid (negFList D) (ready_mul D hN) hL D.hr
      (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (.inl has) (.inl hbs) (.inl hd)
  | power a =>
    change a < n at hi
    have has := word_before D hn (Nat.le_of_lt hi)
    exact fqPowOps_valid (negFList D) (D.q-2).bits hN hL D.hr
      (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (.inl has) (.inl hd)

lemma stage_wires (D : FieldData) {P : ℕ → Prop} {N start scr n : ℕ} (ins : Instruction)
    (hN : Ready D N) (hi : validInstruction n ins)
    (hc : ∀ t ≤ n,∀ k < wordSize D,P (wordAt D start t+k))
    (hs : ∀ k < scratchSize D,P (scr+k)) :
    ∀ op∈stage D (List.range N) start scr n ins,opAllWires P op := by
  have hadd := scratch_add D
  have hsub := scratch_sub D
  have hmul := scratch_mul D
  have hpow := scratch_pow D
  cases ins with
  | add a b =>
    obtain ⟨ha,hb,_⟩ := hi
    exact fqAddOps_wires (ready_small D hN) (hc a (by dsimp only [wordSize] at *; omega)) (hc b (by dsimp only [wordSize] at *; omega))
      (hc n le_rfl) (fun k hk=>hs k (by dsimp only [wordSize] at *; omega))
  | sub a b =>
    obtain ⟨ha,hb⟩ := hi
    exact fqSubOps_wires (ready_small D hN) (hc a (by dsimp only [wordSize] at *; omega)) (hc b (by dsimp only [wordSize] at *; omega))
      (hc n le_rfl) (fun k hk=>hs k (by dsimp only [wordSize] at *; omega))
  | mul a b =>
    obtain ⟨ha,hb⟩ := hi
    exact fqMulOps_wires (negFList D) (ready_mul D hN) D.hr (hc a (by dsimp only [wordSize] at *; omega)) (hc b (by dsimp only [wordSize] at *; omega))
      (hc n le_rfl) (fun k hk=>hs k (by dsimp only [wordSize] at *; omega))
  | power a =>
    change a < n at hi
    exact fqPowOps_wires (negFList D) (D.q-2).bits hN (labW_pos D) D.hr (hc a (by dsimp only [wordSize] at *; omega))
      (hc n le_rfl) (fun k hk=>hs k (by dsimp only [wordSize] at *; omega))

lemma stage_eval (D : FieldData) (hq : 2 < D.q) {W N start scr n : ℕ} (ins : Instruction)
    (hN : Ready D N) (hn : start+(n+1)*wordSize D ≤ scr)
    (hW : scr+scratchSize D ≤ W) (hi : validInstruction n ins)
    (v : ℕ→D.Fq) (s : ℕ→Bool)
    (hc : ∀ t < n,Read D s (wordAt D start t) (v t))
    (hs : ∀ k < scratchSize D,s (scr+k)=false) :
    evalOps (stage D (List.range N) start scr n ins) s =
      XorWord D s (wordAt D start n) (interpret D v ins) := by
  have hL := labW_pos D
  have hd := word_before D hn (le_refl n)
  have hadd := scratch_add D
  have hsub := scratch_sub D
  have hmul := scratch_mul D
  have hpow := scratch_pow D
  have hML := two_mul_p_lt D hq
  cases ins with
  | add a b =>
    obtain ⟨ha,hb,hab⟩ := hi
    have has := word_before D hn (Nat.le_of_lt ha)
    have hbs := word_before D hn (Nat.le_of_lt hb)
    obtain ⟨hout,hin⟩ := fqAddOps_eval (ready_small D hN) hL
      (by dsimp only [wordSize] at *; omega : wordAt D start a+D.r*D.labW ≤ W) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega)
      (word_disjoint D hab) (word_disjoint D (by dsimp only [wordSize] at *; omega : a≠n)) (.inl has)
      (word_disjoint D (by dsimp only [wordSize] at *; omega : b≠n)) (.inl hbs) (.inl hd)
      D.hp.pos hML rfl (D.digit (v a)) (D.digit (v b))
      (fun j _=>digit_lt_p D _ j) (fun j _=>digit_lt_p D _ j) s (hc a ha) (hc b hb)
      (fun k hk=>hs k (by dsimp only [wordSize] at *; omega))
    apply state_eq_xorWord D _ _ _ _ hout
    intro j hj i hi
    simpa only [digit_add D (v a) (v b) j hj,interpret,stage] using hin j hj i hi
  | sub a b =>
    obtain ⟨ha,hb⟩ := hi
    have has := word_before D hn (Nat.le_of_lt ha)
    have hbs := word_before D hn (Nat.le_of_lt hb)
    obtain ⟨hout,hin⟩ := fqSubOps_eval (ready_small D hN) hL
      (by dsimp only [wordSize] at *; omega : wordAt D start a+D.r*D.labW ≤ W) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega)
      (word_disjoint D (by dsimp only [wordSize] at *; omega : a≠n)) (.inl has)
      (word_disjoint D (by dsimp only [wordSize] at *; omega : b≠n)) (.inl hbs) (.inl hd)
      D.hp.pos hML rfl (D.digit (v a)) (D.digit (v b))
      (fun j _=>digit_lt_p D _ j) (fun j _=>digit_lt_p D _ j) s (hc a ha) (hc b hb)
      (fun k hk=>hs k (by dsimp only [wordSize] at *; omega))
    apply state_eq_xorWord D _ _ _ _ hout
    intro j hj i hi
    simpa only [digit_sub D (v a) (v b) j hj,interpret,stage] using hin j hj i hi
  | mul a b =>
    obtain ⟨ha,hb⟩ := hi
    have has := word_before D hn (Nat.le_of_lt ha)
    have hbs := word_before D hn (Nat.le_of_lt hb)
    obtain ⟨hout,w,hw,hv,hin⟩ := fqMulOps_eval D (ready_mul D hN) hL
      (by dsimp only [wordSize] at *; omega : wordAt D start a+D.r*D.labW ≤ W) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega)
      (word_disjoint D (by dsimp only [wordSize] at *; omega : a≠n)) (.inl has)
      (word_disjoint D (by dsimp only [wordSize] at *; omega : b≠n)) (.inl hbs) (.inl hd)
      hML rfl (D.digit (v a)) (D.digit (v b))
      (fun j _=>digit_lt_p D _ j) (fun j _=>digit_lt_p D _ j) s (hc a ha) (hc b hb)
      (fun k hk=>hs k (by dsimp only [wordSize] at *; omega))
    rw [polyEvalFq_digits,polyEvalFq_digits] at hv
    apply state_eq_xorWord D _ _ _ _ hout
    intro j hj i hi
    simpa only [digits_unique D w hw (v a*v b) hv j hj,interpret,stage] using hin j hj i hi
  | power a =>
    change a < n at hi
    have has := word_before D hn (Nat.le_of_lt hi)
    obtain ⟨hout,w,hw,hv,hin⟩ := fqPowOps_eval D (D.q-2).bits hN hL
      (by dsimp only [wordSize] at *; omega : wordAt D start a+D.r*D.labW ≤ W) (by dsimp only [wordSize] at *; omega) (by dsimp only [wordSize] at *; omega)
      (word_disjoint D (by dsimp only [wordSize] at *; omega : a≠n)) (.inl has) (.inl hd)
      hML rfl (D.digit (v a)) (fun j _=>digit_lt_p D _ j) s (hc a hi)
      (fun k hk=>hs k (by dsimp only [wordSize] at *; omega))
    rw [polyEvalFq_digits,decodeBits_bits] at hv
    apply state_eq_xorWord D _ _ _ _ hout
    intro j hj i hi
    simpa only [digits_unique D w hw (v a^(D.q-2)) hv j hj,interpret,stage] using hin j hj i hi


lemma command_valid (j : ℕ) (hj : j < 16) : validInstruction (5+j) (command j) := by
  interval_cases j <;> simp [command,program,validInstruction]

lemma command_values (D : FieldData) (a b : D.Fq) (j : ℕ) (hj : j < 16) :
    interpret D (expressionValues D a b) (command j)=expressionValues D a b (5+j) := by
  interval_cases j <;> simp [interpret,command,program,expressionValues,denominator,mul_assoc]

lemma word_point_lt (D : FieldData) {j i : ℕ} (hj : j < D.r) (hi : i < D.labW) :
    j*D.labW+i < wordSize D := by
  have h := Nat.mul_le_mul_right D.labW hj
  simp only [Nat.succ_mul] at h
  dsimp [wordSize]; omega

lemma word_read_xor (D : FieldData) (s : ℕ→Bool) (off : ℕ) (x : D.Fq)
    (hz : ∀ k < wordSize D,s (off+k)=false) : Read D (XorWord D s off x) off x := by
  intro j hj i hi
  rw [xorWord_in D s off x j hj i hi,
    show off+j*D.labW+i=off+(j*D.labW+i) by omega,hz _ (word_point_lt D hj hi),Bool.false_xor]

lemma word_read_keep (D : FieldData) (s : ℕ→Bool) {start n t : ℕ} (h : t≠n)
    (x y : D.Fq) (hr : Read D s (wordAt D start t) y) :
    Read D (XorWord D s (wordAt D start n) x) (wordAt D start t) y := by
  intro j hj i hi
  rw [xorWord_out D s _ x _ (by
    have hb := word_point_lt D hj hi
    rcases word_disjoint D (start:=start) h with h | h <;> omega)]
  exact hr j hj i hi

lemma execPrefix_eval (D : FieldData) (hq : 2 < D.q) {N start scr : ℕ} (hN : Ready D N)
    (hscr : start+21*wordSize D ≤ scr) (a b : D.Fq) (s : ℕ→Bool)
    (hinit : ∀ t < 5,Read D s (wordAt D start t) (expressionValues D a b t))
    (hzero : ∀ k,start+5*wordSize D ≤ k → k < scr+scratchSize D → s k=false)
    (m : ℕ) (hm : m ≤ 16) :
    let st := evalOps (execPrefix D (List.range N) start scr m) s
    (∀ k,k < start+5*wordSize D ∨ start+(5+m)*wordSize D ≤ k → st k=s k) ∧
    (∀ t < 5+m,Read D st (wordAt D start t) (expressionValues D a b t)) := by
  induction m with
  | zero =>
    constructor
    · intro k _; rfl
    · simpa only [Nat.add_zero,execPrefix,List.range_zero,List.flatMap_nil,evalOps_nil] using hinit
  | succ m ih =>
    obtain ⟨hout,hin⟩ := ih (by omega)
    let st := evalOps (execPrefix D (List.range N) start scr m) s
    change ∀ k,k < start+5*wordSize D ∨ start+(5+m)*wordSize D ≤ k → st k=s k at hout
    change ∀ t < 5+m,Read D st (wordAt D start t) (expressionValues D a b t) at hin
    have hbase := Nat.mul_le_mul_right (wordSize D) (by omega : 5≤5+m)
    have hm16 : m < 16 := by omega
    have hnext : start+(5+m+1)*wordSize D ≤ scr := by
      have := Nat.mul_le_mul_right (wordSize D) (by omega : 5+m+1 ≤ 21)
      omega
    have hs : ∀ k < scratchSize D,st (scr+k)=false := by
      intro k hk
      have hb : start+(5+m)*wordSize D ≤ scr := by
        have := Nat.mul_le_mul_right (wordSize D) (by omega : 5+m ≤ 21); omega
      have hb5 : start+5*wordSize D ≤ scr := by
        have := Nat.mul_le_mul_right (wordSize D) (by omega : 5 ≤ 21); omega
      rw [hout _ (.inr (by omega)),hzero _ (by omega) (by omega)]
    have he := stage_eval D hq (W:=scr+scratchSize D) (command m) hN hnext le_rfl
      (command_valid m hm16) (expressionValues D a b) st hin hs
    rw [command_values D a b m hm16] at he
    change _ ∧ _
    simp only [execPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,evalOps_append]
    change (∀ k,k < start+5*wordSize D ∨ start+(5+(m+1))*wordSize D ≤ k →
      evalOps (stage D (List.range N) start scr (5+m) (command m)) st k=s k) ∧
      (∀ t < 5+(m+1),Read D (evalOps (stage D (List.range N) start scr (5+m) (command m)) st)
        (wordAt D start t) (expressionValues D a b t))
    simp only [he]
    constructor
    · intro k hk
      have hh : (5+(m+1))*wordSize D=(5+m)*wordSize D+wordSize D := by ring
      rw [xorWord_out D st _ _ _ (by dsimp [wordAt]; omega)]
      exact hout k (by omega)
    · intro t ht
      by_cases hlt : t < 5+m
      · exact word_read_keep D st (n:=5+m) (t:=t) (by omega) _ _ (hin t hlt)
      · have ht' : t=5+m := by omega
        subst t
        apply word_read_xor D st
        intro k hk
        have hbound : wordAt D start (5+m)+k < scr+scratchSize D := by
          dsimp [wordAt] at *
          have heq : (5+m+1)*wordSize D=(5+m)*wordSize D+wordSize D := by ring
          omega
        rw [hout _ (.inr (by dsimp [wordAt]; omega)),hzero _ (by
          dsimp [wordAt]
          have := Nat.mul_le_mul_right (wordSize D) (by omega : 5 ≤ 5+m); omega) hbound]

lemma execPrefix_valid (D : FieldData) {W N start scr : ℕ} (hN : Ready D N)
    (hscr : start+21*wordSize D ≤ scr) (hW : scr+scratchSize D ≤ W) :
    ∀ op∈execPrefix D (List.range N) start scr 16,ValidOp W op := by
  intro op hop
  simp only [execPrefix,List.mem_flatMap,List.mem_range] at hop
  obtain ⟨j,hj,hop⟩ := hop
  apply stage_valid D (command j) hN _ hW (command_valid j hj) op hop
  have := Nat.mul_le_mul_right (wordSize D) (by omega : 5+j+1 ≤ 21)
  omega

lemma execPrefix_wires (D : FieldData) {P : ℕ→Prop} {N start scr : ℕ} (hN : Ready D N)
    (hc : ∀ k < 21*wordSize D,P (start+k)) (hs : ∀ k < scratchSize D,P (scr+k)) :
    ∀ op∈execPrefix D (List.range N) start scr 16,opAllWires P op := by
  intro op hop
  simp only [execPrefix,List.mem_flatMap,List.mem_range] at hop
  obtain ⟨j,hj,hop⟩ := hop
  apply stage_wires D (command j) hN (command_valid j hj) _ hs op hop
  intro t ht k hk
  dsimp [wordAt]
  rw [show start+t*wordSize D+k=start+(t*wordSize D+k) by omega]
  apply hc
  have h := Nat.mul_le_mul_right (wordSize D) (by omega : t+1 ≤ 21)
  simp only [Nat.add_mul,Nat.one_mul] at h
  omega

end BranchOutputArithmeticRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL

namespace BranchOutputRegistersRL

lemma fieldDigits_get (D : FieldData) (x : D.Fq) (j : ℕ) (hj : j < D.r) :
    (fieldDigits D x)[j]?.getD 0=D.digit x j := by
  have h : j < (fieldDigits D x).length := by simpa [fieldDigits] using hj
  rw [List.getElem?_eq_getElem h]
  simp [fieldDigits]

lemma writeWord_valid {W N r off L : ℕ} (vals : List ℕ) (hN : max r L ≤ N)
    (hW : off+r*L ≤ W) :
    ∀ op∈writeWord (List.range N) vals r off L,ValidOp W op := by
  intro op hop
  have hr : r ≤ N := by omega
  have hL : L ≤ N := by omega
  simp only [writeWord,rangeFuel_eq_range hr,List.mem_flatMap,List.mem_range] at hop
  obtain ⟨j,hj,hop⟩ := hop
  apply initConstOps_valid hL _ op hop
  have hh := Nat.mul_le_mul_right L hj
  simp only [Nat.succ_mul] at hh
  omega

lemma writeWord_wires {P : ℕ→Prop} {N r off L : ℕ} (vals : List ℕ) (hN : max r L ≤ N)
    (hP : ∀ k < r*L,P (off+k)) :
    ∀ op∈writeWord (List.range N) vals r off L,opAllWires P op := by
  intro op hop
  have hr : r ≤ N := by omega
  have hL : L ≤ N := by omega
  simp only [writeWord,rangeFuel_eq_range hr,List.mem_flatMap,List.mem_range] at hop
  obtain ⟨j,hj,hop⟩ := hop
  apply initConstOps_wires hL _ op hop
  intro i hi
  rw [show off+j*L+i=off+(j*L+i) by omega]
  apply hP
  have hh := Nat.mul_le_mul_right L hj
  simp only [Nat.succ_mul] at hh
  omega

lemma writeWord_eval (D : FieldData) {N off : ℕ} (vals : List ℕ)
    (hN : max D.r D.labW ≤ N) (x : D.Fq)
    (hv : ∀ j < D.r,vals[j]?.getD 0=D.digit x j) (s : ℕ→Bool) :
    evalOps (writeWord (List.range N) vals D.r off D.labW) s=XorWord D s off x := by
  have hr : D.r ≤ N := by omega
  have hL : D.labW ≤ N := by omega
  have hinv : ∀ m ≤ D.r,
      let st := evalOps ((List.range m).flatMap (fun j=>initConstOps (List.range N) (off+j*D.labW) (vals[j]?.getD 0) D.labW)) s
      (∀ k,k < off ∨ off+m*D.labW ≤ k → st k=s k) ∧
      (∀ j < m,∀ i < D.labW,st (off+j*D.labW+i)=xor (s (off+j*D.labW+i)) ((D.digit x j).testBit i)) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ _=>rfl,fun _ h=>by omega⟩
    | succ m ih =>
      obtain ⟨hout,hin⟩ := ih (by omega)
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,evalOps_append]
      have heq : (m+1)*D.labW=m*D.labW+D.labW := by ring
      constructor
      · intro k hk
        rw [initConstOps_eval hL,if_neg (by omega),hout k (by omega)]
      · intro j hj i hi
        rw [initConstOps_eval hL]
        by_cases hjm : j < m
        · have hb := Nat.mul_le_mul_right D.labW hjm
          simp only [Nat.succ_mul] at hb
          rw [if_neg (by omega),hin j hjm i hi]
        · have he : j=m := by omega
          subst j
          rw [if_pos (by omega),hout _ (.inr (by omega)),hv m (by omega),
            show off+m*D.labW+i-(off+m*D.labW)=i by omega]
  obtain ⟨hout,hin⟩ := hinv D.r le_rfl
  apply state_eq_xorWord D s _ off x
  · intro k hk
    simpa only [writeWord,rangeFuel_eq_range hr] using hout k (by dsimp [wordSize] at hk; omega)
  · simpa only [writeWord,rangeFuel_eq_range hr] using hin

-- The first five slots contain a,b,1 and the two quadratic coefficients.
lemma copy_read (D : FieldData) {N src dst : ℕ} (hN : wordSize D ≤ N)
    (hdis : src+wordSize D ≤ dst ∨ dst+wordSize D ≤ src)
    (s : ℕ→Bool) (x : D.Fq) (hr : Read D s src x)
    (hz : ∀ k < wordSize D,s (dst+k)=false) :
    Read D (evalOps (cnotCopyOps (List.range N) src dst (wordSize D)) s) dst x := by
  intro j hj i hi
  have hb := word_point_lt D hj hi
  rw [cnotCopyOps_eval hN hdis s,
    if_pos (by omega),show dst+j*D.labW+i=dst+(j*D.labW+i) by omega,hz _ hb,Bool.false_xor,
    show src+(dst+(j*D.labW+i)-dst)=src+j*D.labW+i by omega]
  exact hr j hj i hi


lemma copy_eval (D : FieldData) {N src dst : ℕ} (hN : wordSize D ≤ N)
    (hdis : src+wordSize D ≤ dst ∨ dst+wordSize D ≤ src)
    (s : ℕ→Bool) (x : D.Fq) (hr : Read D s src x) :
    evalOps (cnotCopyOps (List.range N) src dst (wordSize D)) s=XorWord D s dst x := by
  apply state_eq_xorWord D s
  · intro k hk
    rw [cnotCopyOps_eval hN hdis s,if_neg hk]
  · intro j hj i hi
    have hb := word_point_lt D hj hi
    rw [cnotCopyOps_eval hN hdis s,if_pos (by omega),
      show src+(dst+j*D.labW+i-dst)=src+j*D.labW+i by omega,hr j hj i hi]

def load (D : FieldData) (start : ℕ) (v : ℕ→D.Fq) (m : ℕ) (s : ℕ→Bool) :=
  (List.range m).foldl (fun st t=>XorWord D st (wordAt D start t) (v t)) s

lemma load_succ (D : FieldData) (start : ℕ) (v : ℕ→D.Fq) (m : ℕ) (s : ℕ→Bool) :
    load D start v (m+1) s=XorWord D (load D start v m s) (wordAt D start m) (v m) := by
  simp [load,List.range_succ]

lemma load_out (D : FieldData) (start : ℕ) (v : ℕ→D.Fq) (m : ℕ) (s : ℕ→Bool) :
    ∀ k,k < start ∨ start+m*wordSize D ≤ k → load D start v m s k=s k := by
  induction m with
  | zero => intro k _; rfl
  | succ m ih =>
    intro k hk
    rw [load_succ,xorWord_out D _ _ _ _ (by
      have he : (m+1)*wordSize D=m*wordSize D+wordSize D := by ring
      dsimp [wordAt]; omega)]
    apply ih
    have he : (m+1)*wordSize D=m*wordSize D+wordSize D := by ring
    omega

lemma load_read (D : FieldData) (start : ℕ) (v : ℕ→D.Fq) (m : ℕ) (s : ℕ→Bool)
    (hz : ∀ k < m*wordSize D,s (start+k)=false) :
    ∀ t < m,Read D (load D start v m s) (wordAt D start t) (v t) := by
  induction m with
  | zero => intro t ht; omega
  | succ m ih =>
    have he : (m+1)*wordSize D=m*wordSize D+wordSize D := by ring
    have hmz : ∀ k < m*wordSize D,s (start+k)=false := fun k hk=>hz k (by omega)
    intro t ht
    rw [load_succ]
    by_cases htm : t < m
    · exact word_read_keep D _ (n:=m) (by omega) _ _ (ih hmz t htm)
    · have hte : t=m := by omega
      subst t
      apply word_read_xor
      intro k hk
      rw [load_out D start v m s _ (.inr (by dsimp [wordAt]; omega)),
        show wordAt D start m+k=start+(m*wordSize D+k) by dsimp [wordAt]; omega,hz _ (by omega)]

lemma xor_read_before (D : FieldData) (s : ℕ→Bool) {src start t : ℕ}
    (h : src+wordSize D ≤ start) (x y : D.Fq) (hr : Read D s src y) :
    Read D (XorWord D s (wordAt D start t) x) src y := by
  intro j hj i hi
  have hb := word_point_lt D hj hi
  rw [xorWord_out D s _ _ _ (by dsimp [wordAt]; omega)]
  exact hr j hj i hi

lemma initOps_eval (D : FieldData) {N aIn bIn start : ℕ} (hN : Ready D N)
    (ha : aIn+wordSize D ≤ start) (hb : bIn+wordSize D ≤ start)
    (a b : D.Fq) (s : ℕ→Bool) (hra : Read D s aIn a) (hrb : Read D s bIn b) :
    evalOps (initOps D (List.range N) aIn bIn start) s=
      load D start (expressionValues D a b) 5 s := by
  have hR : wordSize D ≤ N := by dsimp [Ready] at hN; omega
  have ha0 : aIn+wordSize D ≤ wordAt D start 0 := by simpa [wordAt] using ha
  have hb1 : bIn+wordSize D ≤ wordAt D start 1 := by dsimp [wordAt]; omega
  simp only [initOps,evalOps_append]
  rw [copy_eval D hR (.inl ha0) s a hra]
  rw [copy_eval D hR (.inl hb1) _ b (xor_read_before D s hb a b hrb)]
  rw [writeWord_eval D _ (ready_small D hN) 1 (fieldDigits_get D 1),
    writeWord_eval D _ (ready_small D hN) (D.F.coeff 1) (fieldDigits_get D _),
    writeWord_eval D _ (ready_small D hN) (D.F.coeff 0) (fieldDigits_get D _)]
  rfl

lemma initOps_wires (D : FieldData) {P : ℕ→Prop} {N aIn bIn start : ℕ} (hN : Ready D N)
    (ha : ∀ k < wordSize D,P (aIn+k)) (hb : ∀ k < wordSize D,P (bIn+k))
    (hc : ∀ k < 5*wordSize D,P (start+k)) :
    ∀ op∈initOps D (List.range N) aIn bIn start,opAllWires P op := by
  have hR : wordSize D ≤ N := by dsimp [Ready] at hN; omega
  have hc' : ∀ t < 5,∀ k < wordSize D,P (wordAt D start t+k) := by
    intro t ht k hk
    rw [show wordAt D start t+k=start+(t*wordSize D+k) by dsimp [wordAt]; omega]
    apply hc
    have h := Nat.mul_le_mul_right (wordSize D) ht
    simp only [Nat.succ_mul] at h; omega
  intro op hop
  simp only [initOps,List.mem_append] at hop
  rcases hop with (((h|h)|h)|h)|h
  · exact cnotCopyOps_wires hR (fun k hk=>⟨ha k hk,hc' 0 (by decide) k hk⟩) op h
  · exact cnotCopyOps_wires hR (fun k hk=>⟨hb k hk,hc' 1 (by decide) k hk⟩) op h
  · exact writeWord_wires _ (ready_small D hN) (hc' 2 (by decide)) op h
  · exact writeWord_wires _ (ready_small D hN) (hc' 3 (by decide)) op h
  · exact writeWord_wires _ (ready_small D hN) (hc' 4 (by decide)) op h

lemma initOps_valid (D : FieldData) {W N aIn bIn start : ℕ} (hN : Ready D N)
    (ha : aIn+wordSize D ≤ start) (hb : bIn+wordSize D ≤ start)
    (hW : start+5*wordSize D ≤ W) :
    ∀ op∈initOps D (List.range N) aIn bIn start,ValidOp W op := by
  have hR : wordSize D ≤ N := by dsimp [Ready] at hN; omega
  have hc : ∀ t < 5,wordAt D start t+wordSize D ≤ W := by
    intro t ht
    have h := Nat.mul_le_mul_right (wordSize D) ht
    simp only [Nat.succ_mul] at h
    dsimp [wordAt]; omega
  intro op hop
  simp only [initOps,List.mem_append] at hop
  rcases hop with (((h|h)|h)|h)|h
  · exact cnotCopyOps_valid hR (by omega) (hc 0 (by decide)) (.inl (by simpa [wordAt] using ha)) op h
  · exact cnotCopyOps_valid hR (by omega) (hc 1 (by decide)) (.inl (by dsimp [wordAt]; omega)) op h
  · exact writeWord_valid _ (ready_small D hN) (hc 2 (by decide)) op h
  · exact writeWord_valid _ (ready_small D hN) (hc 3 (by decide)) op h
  · exact writeWord_valid _ (ready_small D hN) (hc 4 (by decide)) op h

end BranchOutputRegistersRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL BranchOutputRegistersRL
namespace BranchOutputFlagsRL

lemma wordWires_eq {N off R : ℕ} (hN : R ≤ N) :
    wordWires (List.range N) off R=(List.range R).map (off+·) := by
  simp [wordWires,rangeFuel_eq_range hN]

lemma pairWires_length {N a b R : ℕ} (hN : R ≤ N) :
    (pairWires (List.range N) a b R).length=2*R := by
  simp [pairWires,wordWires_eq hN]; omega

lemma pairWires_mem {N a b R k : ℕ} (hN : R ≤ N) :
    k∈pairWires (List.range N) a b R ↔ (a ≤ k ∧ k < a+R) ∨ (b ≤ k ∧ k < b+R) := by
  simp only [pairWires,wordWires_eq hN,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩) <;> omega
  · rintro (h|h)
    · exact .inl ⟨k-a,by omega,by omega⟩
    · exact .inr ⟨k-b,by omega,by omega⟩

lemma pairWires_nodup {N a b R : ℕ} (hN : R ≤ N) (hab : a+R ≤ b ∨ b+R ≤ a) :
    (pairWires (List.range N) a b R).Nodup := by
  simp only [pairWires,wordWires_eq hN,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · exact List.nodup_range.map (fun x y h=>Nat.add_left_cancel h)
  · exact List.nodup_range.map (fun x y h=>Nat.add_left_cancel h)
  · intro k hk l hl he
    simp only [List.mem_map,List.mem_range] at hk hl
    obtain ⟨i,hi,rfl⟩ := hk
    obtain ⟨j,hj,rfl⟩ := hl
    omega

lemma read_zero_iff (D : FieldData) (s : ℕ→Bool) (off : ℕ) (x : D.Fq)
    (hr : Read D s off x) :
    (∀ k < wordSize D,s (off+k)=false) ↔ x=0 := by
  have hpq : D.p ≤ D.q := by change D.p ≤ D.p^D.r; exact Nat.le_self_pow D.hr.ne' D.p
  have hq := D.one_lt_q
  constructor
  · intro h
    apply (fq_eq_zero_iff_digits_zero D x).mpr
    intro j hj
    apply eq_zero_of_testBit_lt (W:=D.labW)
    · exact lt_of_lt_of_le (digit_lt_p D x j) (le_trans (by nlinarith : D.p ≤ D.q^2) (Nat.le_pow_clog (by decide : 1<2) _))
    · intro i hi
      rw [←hr j hj i hi,show off+j*D.labW+i=off+(j*D.labW+i) by omega]
      exact h _ (word_point_lt D hj hi)
  · rintro rfl k hk
    have hw := labW_pos D
    have hj : k/D.labW < D.r := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [wordSize,Nat.mul_comm] using hk)
    have hi := Nat.mod_lt k hw
    have he : off+(k/D.labW)*D.labW+k%D.labW=off+k := by
      have := Nat.div_add_mod k D.labW
      rw [Nat.mul_comm] at this; omega
    rw [←he,hr _ hj _ hi,digit_zero,Nat.zero_testBit]

lemma pairWires_all (D : FieldData) {N a b : ℕ} (hN : wordSize D ≤ N)
    (s : ℕ→Bool) (x y : D.Fq) (hx : Read D s a x) (hy : Read D s b y) :
    ((pairWires (List.range N) a b (wordSize D)).all fun w=>!(s w))=decide (x=0 ∧ y=0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rw [←read_zero_iff D s a x hx,←read_zero_iff D s b y hy]
  constructor
  · intro h
    constructor <;> intro k hk
    · exact h _ ((pairWires_mem hN).mpr (.inl ⟨by omega,by omega⟩))
    · exact h _ ((pairWires_mem hN).mpr (.inr ⟨by omega,by omega⟩))
  · rintro ⟨ha,hb⟩ k hk
    rcases (pairWires_mem hN).mp hk with h|h
    · simpa only [Nat.add_sub_of_le h.1] using ha (k-a) (by omega)
    · simpa only [Nat.add_sub_of_le h.1] using hb (k-b) (by omega)

lemma selector_valid {W tag f : ℕ} (ht : tag < f) (hf : f+5 ≤ W) :
    ∀ op∈selectorOps tag f,ValidOp W op := by
  intro op hop
  simp only [selectorOps,List.mem_cons,List.not_mem_nil,or_false] at hop
  rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [ValidOp,opX,opCnot,opCcx] <;> omega

lemma selector_wires {P : ℕ→Prop} (tag f : ℕ) (ht : P tag) (hf : ∀ i < 5,P (f+i)) :
    ∀ op∈selectorOps tag f,opAllWires P op := by
  have h0 := hf 0 (by decide)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  intro op hop
  simp only [selectorOps,List.mem_cons,List.not_mem_nil,or_false] at hop
  rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [opAllWires,opX,opCnot,opCcx]

lemma selector_eval {tag f : ℕ} (ht : tag < f) (s : ℕ→Bool)
    (h2 : s (f+2)=false) (h3 : s (f+3)=false) (h4 : s (f+4)=false) :
    evalOps (selectorOps tag f) s = fun k=>
      if k=f+2 then s f || s (f+1) else
      if k=f+3 then !(s tag) && !(s f || s (f+1)) else
      if k=f+4 then s tag && !(s f || s (f+1)) else s k := by
  funext k
  have ht0 : tag≠f := by omega
  have ht1 : tag≠f+1 := by omega
  have ht2 : tag≠f+2 := by omega
  have ht3 : tag≠f+3 := by omega
  have ht4 : tag≠f+4 := by omega
  by_cases hk2 : k=f+2
  · subst k
    simp (disch:=omega) [selectorOps,evalOps_cons,evalOps_nil,evalOp,opX,opCnot,opCcx,
      Function.update_apply,h2,h3,h4,ht0,ht1,ht2,ht3,ht4]
    cases s f <;> cases s (f+1) <;> rfl
  · by_cases hk3 : k=f+3
    · subst k
      simp (disch:=omega) [selectorOps,evalOps_cons,evalOps_nil,evalOp,opX,opCnot,opCcx,
        Function.update_apply,h2,h3,h4,ht0,ht1,ht2,ht3,ht4]
      cases s tag <;> cases s f <;> cases s (f+1) <;> rfl
    · by_cases hk4 : k=f+4
      · subst k
        simp (disch:=omega) [selectorOps,evalOps_cons,evalOps_nil,evalOp,opX,opCnot,opCcx,
          Function.update_apply,h2,h3,h4,ht0,ht1,ht2,ht3,ht4]
        cases s tag <;> cases s f <;> cases s (f+1) <;> rfl
      · by_cases hkt : k=tag
        · subst k
          simp (disch:=omega) [selectorOps,evalOps_cons,evalOps_nil,evalOp,opX,opCnot,opCcx,
            Function.update_apply,h2,h3,h4,ht0,ht1,ht2,ht3,ht4]
        · simp (disch:=omega) [selectorOps,evalOps_cons,evalOps_nil,evalOp,opX,opCnot,opCcx,
            Function.update_apply,h2,h3,h4,hk2,hk3,hk4,hkt]


lemma testPair_valid {W N a b R scr flag : ℕ} (hN : R ≤ N)
    (ha : a+R ≤ flag) (hb : b+R ≤ flag) (hf : flag < scr) (hs : scr+2*R ≤ W) :
    ∀ op∈testPairOps (List.range N) a b R scr flag,ValidOp W op := by
  apply allZeroFlagOps_valid
  · intro w hw
    rcases (pairWires_mem hN).mp hw with h|h <;> omega
  · rw [pairWires_length hN]; exact hs
  · omega
  · intro w hw
    rcases (pairWires_mem hN).mp hw with h|h <;> omega
  · intro h
    rcases (pairWires_mem hN).mp h with h|h <;> omega
  · exact .inl hf

lemma testPair_wires {P : ℕ→Prop} {N a b R scr flag : ℕ} (hN : R ≤ N)
    (ha : ∀ i < R,P (a+i)) (hb : ∀ i < R,P (b+i))
    (hs : ∀ i < 2*R,P (scr+i)) (hf : P flag) :
    ∀ op∈testPairOps (List.range N) a b R scr flag,opAllWires P op := by
  apply allZeroFlagOps_wires
  · intro w hw
    rcases (pairWires_mem hN).mp hw with h|h
    · simpa only [Nat.add_sub_of_le h.1] using ha (w-a) (by omega)
    · simpa only [Nat.add_sub_of_le h.1] using hb (w-b) (by omega)
  · intro i hi; rw [pairWires_length hN] at hi; exact hs i hi
  · exact hf

lemma testPair_eval (D : FieldData) {W N a b scr flag : ℕ} (hN : wordSize D ≤ N)
    (hab : a+wordSize D ≤ b ∨ b+wordSize D ≤ a)
    (ha : a+wordSize D ≤ flag) (hb : b+wordSize D ≤ flag)
    (hf : flag < scr) (hs : scr+2*wordSize D ≤ W)
    (s : ℕ→Bool) (x y : D.Fq) (hx : Read D s a x) (hy : Read D s b y)
    (hz : ∀ i < 2*wordSize D,s (scr+i)=false) (hflag : s flag=false) :
    evalOps (testPairOps (List.range N) a b (wordSize D) scr flag) s =
      fun k=>if k=flag then decide (x=0 ∧ y=0) else s k := by
  have hw : ∀ w∈pairWires (List.range N) a b (wordSize D),w < W := by
    intro w hw; rcases (pairWires_mem hN).mp hw with h|h <;> omega
  have hdis : ∀ w∈pairWires (List.range N) a b (wordSize D),w < scr ∨ scr+(pairWires (List.range N) a b (wordSize D)).length ≤ w := by
    intro w hw; rcases (pairWires_mem hN).mp hw with h|h <;> omega
  have hfw : flag∉pairWires (List.range N) a b (wordSize D) := by
    intro h; rcases (pairWires_mem hN).mp h with h|h <;> omega
  obtain ⟨hout,hin⟩ := allZeroFlagOps_eval (pairWires (List.range N) a b (wordSize D))
    (pairWires_nodup hN hab) scr flag hw (by rw [pairWires_length hN]; exact hs) (by omega)
    hdis hfw (.inl hf) s (by simpa only [pairWires_length hN] using hz)
  rw [hflag,Bool.false_xor,pairWires_all D hN s x y hx hy] at hin
  funext k
  by_cases hk : k=flag
  · subst k; simpa [testPairOps] using hin
  · simpa only [if_neg hk,testPairOps] using hout k hk

lemma scratch_two_words (D : FieldData) : 2*wordSize D ≤ scratchSize D := by
  have h := scratch_pow D
  have hm : 2 ≤ 2*((D.q-2).bits.length+1) := by omega
  have hprod := Nat.mul_le_mul_right (wordSize D) hm
  dsimp [wordSize,fqPowScrW] at *; omega


def exceptional (D : FieldData) (a b : D.Fq) := (a=1 ∧ b=0) ∨ (a=-1 ∧ b=0)

lemma exceptional_bool (D : FieldData) (a b : D.Fq) :
    (decide (a-1=0 ∧ b=0) || decide (1+a=0 ∧ b=0))=decide (exceptional D a b) := by
  apply Bool.eq_iff_iff.mpr
  have ha : a-1=0 ↔ a=1 := sub_eq_zero
  have hm : 1+a=0 ↔ a=-1 := by rw [add_comm]; exact add_eq_zero_iff_eq_neg
  simp only [Bool.or_eq_true,decide_eq_true_eq,ha,hm,exceptional]
  by_cases h : (a=1 ∧ b=0) ∨ (a=-1 ∧ b=0) <;> simp [h]

lemma flags_eval (D : FieldData) {W N start scr f tag : ℕ} (hN : Ready D N)
    (hc : start+21*wordSize D ≤ f) (hf : f+5 ≤ scr) (ht : tag < f)
    (hW : scr+scratchSize D ≤ W) (a b : D.Fq) (s : ℕ→Bool)
    (hr : ∀ t < 21,Read D s (wordAt D start t) (expressionValues D a b t))
    (hz : ∀ i < scratchSize D,s (scr+i)=false) (hflags : ∀ i < 5,s (f+i)=false) :
    let st := evalOps (flagsOps D (List.range N) start scr f tag) s
    (∀ k,k < f ∨ f+5 ≤ k → st k=s k) ∧
    st (f+3)=(!(s tag) && !(decide (exceptional D a b))) ∧
    st (f+4)=(s tag && !(decide (exceptional D a b))) := by
  have hR : wordSize D ≤ N := by dsimp [Ready] at hN; omega
  have h2R := scratch_two_words D
  have hcb : ∀ t < 21,wordAt D start t+wordSize D ≤ f := by
    intro t ht
    have h := Nat.mul_le_mul_right (wordSize D) ht
    simp only [Nat.succ_mul] at h
    dsimp [wordAt]; omega
  have h20 := hcb 20 (by decide)
  have h5 := hcb 5 (by decide)
  have h1 := hcb 1 (by decide)
  let s1 := evalOps (testPairOps (List.range N) (wordAt D start 20) (wordAt D start 1) (wordSize D) scr f) s
  have hs1 : s1=fun k=>if k=f then decide (a-1=0 ∧ b=0) else s k := by
    apply testPair_eval D (W:=W) hR (word_disjoint D (by decide : (20:ℕ)≠1)) h20 h1 (by omega) (by omega)
    · simpa only [expressionValues,List.getD_cons_succ,List.getD_cons_zero] using hr 20 (by decide)
    · simpa only [expressionValues,List.getD_cons_succ,List.getD_cons_zero] using hr 1 (by decide)
    · exact fun i hi=>hz i (by omega)
    · simpa using hflags 0 (by decide)
  have hread : ∀ t < 21,Read D s1 (wordAt D start t) (expressionValues D a b t) := by
    intro t ht j hj i hi
    simp only [hs1,if_neg (by have hb := word_point_lt D hj hi; have h := hcb t ht; omega : wordAt D start t+j*D.labW+i≠f)]
    exact hr t ht j hj i hi
  let s2 := evalOps (testPairOps (List.range N) (wordAt D start 5) (wordAt D start 1) (wordSize D) scr (f+1)) s1
  have hs2 : s2=fun k=>if k=f+1 then decide (1+a=0 ∧ b=0) else s1 k := by
    apply testPair_eval D (W:=W) hR (word_disjoint D (by decide : (5:ℕ)≠1)) (by omega) (by omega) (by omega) (by omega)
    · simpa only [expressionValues,List.getD_cons_succ,List.getD_cons_zero] using hread 5 (by decide)
    · simpa only [expressionValues,List.getD_cons_succ,List.getD_cons_zero] using hread 1 (by decide)
    · intro i hi; simpa only [hs1,if_neg (by omega : scr+i≠f)] using hz i (by omega)
    · simpa only [hs1,if_neg (by omega : f+1≠f)] using hflags 1 (by decide)
  have hpt : s2 tag=s tag := by simp [hs2,hs1,show tag≠f+1 by omega,show tag≠f by omega]
  have hp0 : s2 f=decide (a-1=0 ∧ b=0) := by simp [hs2,hs1]
  have hp1 : s2 (f+1)=decide (1+a=0 ∧ b=0) := by simp [hs2]
  have hp : (s2 f || s2 (f+1))=decide (exceptional D a b) := by rw [hp0,hp1,exceptional_bool]
  have hzeros : ∀ i,2 ≤ i → i < 5 → s2 (f+i)=false := by
    intro i hi hi5
    simp only [hs2,if_neg (by omega : f+i≠f+1),hs1,if_neg (by omega : f+i≠f)]
    exact hflags i hi5
  have hsel := selector_eval ht s2 (hzeros 2 le_rfl (by decide))
    (hzeros 3 (by decide) (by decide)) (hzeros 4 (by decide) (by decide))
  change _ ∧ _
  simp only [flagsOps,evalOps_append]
  change (∀ k,k < f ∨ f+5 ≤ k → evalOps (selectorOps tag f) s2 k=s k) ∧
    evalOps (selectorOps tag f) s2 (f+3)=(!(s tag) && !(decide (exceptional D a b))) ∧
    evalOps (selectorOps tag f) s2 (f+4)=(s tag && !(decide (exceptional D a b)))
  simp only [hsel]
  constructor
  · intro k hk
    simp only [if_neg (by omega : k≠f+2),if_neg (by omega : k≠f+3),if_neg (by omega : k≠f+4)]
    simp only [hs2,if_neg (by omega : k≠f+1),hs1,if_neg (by omega : k≠f)]
  · simp [hp,hpt]

lemma flags_valid (D : FieldData) {W N start scr f tag : ℕ} (hN : Ready D N)
    (hc : start+21*wordSize D ≤ f) (hf : f+5 ≤ scr) (ht : tag < f)
    (hW : scr+scratchSize D ≤ W) :
    ∀ op∈flagsOps D (List.range N) start scr f tag,ValidOp W op := by
  have hR : wordSize D ≤ N := by dsimp [Ready] at hN; omega
  have h2R := scratch_two_words D
  have hcb : ∀ t < 21,wordAt D start t+wordSize D ≤ f := by
    intro t ht
    have h := Nat.mul_le_mul_right (wordSize D) ht
    simp only [Nat.succ_mul] at h
    dsimp [wordAt]; omega
  have h20 := hcb 20 (by decide)
  have h5 := hcb 5 (by decide)
  have h1 := hcb 1 (by decide)
  intro op hop
  simp only [flagsOps,List.mem_append] at hop
  rcases hop with (h|h)|h
  · exact testPair_valid hR h20 h1 (by omega) (by omega) op h
  · exact testPair_valid hR (by omega) (by omega) (by omega) (by omega) op h
  · exact selector_valid ht (by omega) op h

lemma flags_wires (D : FieldData) {P : ℕ→Prop} {N start scr f tag : ℕ} (hN : Ready D N)
    (hc : ∀ k < 21*wordSize D,P (start+k)) (hs : ∀ k < scratchSize D,P (scr+k))
    (hf : ∀ i < 5,P (f+i)) (ht : P tag) :
    ∀ op∈flagsOps D (List.range N) start scr f tag,opAllWires P op := by
  have hR : wordSize D ≤ N := by dsimp [Ready] at hN; omega
  have h2R := scratch_two_words D
  have hcb : ∀ t < 21,∀ k < wordSize D,P (wordAt D start t+k) := by
    intro t ht k hk
    rw [show wordAt D start t+k=start+(t*wordSize D+k) by dsimp [wordAt]; omega]
    apply hc
    have h := Nat.mul_le_mul_right (wordSize D) ht
    simp only [Nat.succ_mul] at h; omega
  intro op hop
  simp only [flagsOps,List.mem_append] at hop
  rcases hop with (h|h)|h
  · exact testPair_wires hR (hcb 20 (by decide)) (hcb 1 (by decide))
      (fun i hi=>hs i (by omega)) (by simpa using hf 0 (by decide)) op h
  · exact testPair_wires hR (hcb 5 (by decide)) (hcb 1 (by decide))
      (fun i hi=>hs i (by omega)) (hf 1 (by decide)) op h
  · exact selector_wires tag f ht hf op h

end BranchOutputFlagsRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL
open BranchOutputRegistersRL BranchOutputFlagsRL BranchOutputComputeRL
namespace BranchOutputCopyRL

def Store (s : ℕ→Bool) (off len : ℕ) (v : ℕ→Bool) : ℕ→Bool :=
  fun k=>if off ≤ k ∧ k < off+len then v (k-off) else s k

def fieldBits (D : FieldData) (x : D.Fq) (k : ℕ) :=
  (D.digit x (k/D.labW)).testBit (k%D.labW)

lemma read_fieldBits (D : FieldData) (s : ℕ→Bool) (off : ℕ) (x : D.Fq)
    (hr : Read D s off x) (k : ℕ) (hk : k < wordSize D) :
    s (off+k)=fieldBits D x k := by
  have hw := labW_pos D
  have hj : k/D.labW < D.r := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [wordSize,Nat.mul_comm] using hk)
  have hi := Nat.mod_lt k hw
  have he : off+(k/D.labW)*D.labW+k%D.labW=off+k := by
    have := Nat.div_add_mod k D.labW
    rw [Nat.mul_comm] at this; omega
  rw [←he,hr _ hj _ hi]
  rfl


end BranchOutputCopyRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL
open BranchOutputRegistersRL BranchOutputFlagsRL BranchOutputComputeRL BranchOutputCopyRL
open GL2QFT.Supplement.AGammaGates
namespace BranchOutputCodesRL

lemma stream_pad {m n : ℕ} (hmn : m ≤ n) (q : Qubits m) :
    toInf (padTo n q)=toInf q := by
  funext k
  by_cases hk : k < m
  · simp [toInf,padTo,hk,show k < n by omega]
  · by_cases hn : k < n <;> simp [toInf,padTo,hk,hn]

lemma stream_append {A B : Type} {m n : ℕ} (ca : A→Qubits m) (cb : B→Qubits n)
    (a : A) (b : B) (k : ℕ) :
    toInf (appendCode ca cb (a,b)) k=if k < m then toInf (ca a) k else toInf (cb b) (k-m) := by
  unfold toInf appendCode
  by_cases hk : k < m
  · simp only [dif_pos hk,dif_pos (show k < m+n by omega),if_pos hk]
    exact Fin.append_left _ _ ⟨k,hk⟩
  · by_cases hn : k < m+n
    · simp only [dif_neg hk,dif_pos hn,dif_pos (show k-m < n by omega),if_neg hk]
      have he : (⟨k,hn⟩ : Fin (m+n))=Fin.natAdd m ⟨k-m,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [he,Fin.append_right]
    · simp [hk,hn,show ¬k-m < n by omega]

lemma stream_bool {A : Type} {m : ℕ} (c : A→Qubits m) (b : Bool) (x : A) (k : ℕ) :
    toInf (boolAppCode c (b,x)) k=if k=0 then b else toInf (c x) (k-1) := by
  change toInf (appendCode (fun b : Bool=>fun _ : Fin 1=>b) c (b,x)) k=_
  rw [stream_append]
  by_cases hk : k=0
  · subst k; simp [toInf]
  · simp [show ¬k < 1 by omega,hk]

lemma stream_label (D : FieldData) (γ : D.Lab) (k : ℕ) :
    toInf (packNat 1 D.labW ![γ.val]) k=if k < D.labW then γ.val.testBit k else false := by
  have hw := labW_pos D
  by_cases hk : k < D.labW
  · simp [toInf,packNat,hk,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk]
  · simp [toInf,hk]

lemma stream_pair (D : FieldData) (a b : D.Fq) (k : ℕ) :
    toInf (fieldPairCode D (a,b)) k=
      if k < wordSize D then fieldBits D a k else
      if k < 2*wordSize D then fieldBits D b (k-wordSize D) else false := by
  have hw := labW_pos D
  have he : 2*D.r*D.labW=2*wordSize D := by dsimp [wordSize]; ring
  by_cases hk : k < 2*wordSize D
  · simp only [toInf,fieldPairCode,he,dif_pos hk,packNat]
    by_cases h0 : k < wordSize D
    · have hdiv : k/D.labW < D.r := (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [wordSize,Nat.mul_comm] using h0)
      simp [h0,hdiv,fieldBits]
    · have hdiv : ¬k/D.labW < D.r := by
        intro h; exact h0 (by simpa [wordSize,Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hw).mp h)
      have hsub : (k-wordSize D)/D.labW=k/D.labW-D.r := by
        dsimp [wordSize]; rw [Nat.mul_comm D.r D.labW,Nat.sub_mul_div]
      have hmod : (k-wordSize D)%D.labW=k%D.labW := by
        dsimp [wordSize]; rw [Nat.mul_comm D.r D.labW,Nat.sub_mul_mod (by simpa [wordSize,Nat.mul_comm] using not_lt.mp h0)]
      simp [h0,hk,hdiv,fieldBits,hsub,hmod]
  · simp [toInf,fieldPairCode,he,hk,show ¬k < wordSize D by omega]

lemma stream_tag_field (D : FieldData) (a : D.Fq) (k : ℕ) :
    toInf (D.tagCode (.inl a)) k=
      if D.labW ≤ k ∧ k < D.labW+wordSize D then fieldBits D a (k-D.labW) else false := by
  have hw := labW_pos D
  have he : (D.r+1)*D.labW=D.labW+wordSize D := by dsimp [wordSize]; ring
  by_cases hk : k < D.labW+wordSize D
  · simp only [toInf,FieldData.tagCode,he,dif_pos hk,packNat]
    by_cases h0 : k < D.labW
    · simp [Nat.div_eq_of_lt h0,h0,show ¬D.labW ≤ k by omega]
    · have hdiv : k/D.labW≠0 := by have := Nat.div_pos (by omega : D.labW ≤ k) hw; omega
      have hd : (k-D.labW)/D.labW=k/D.labW-1 := by
        simpa using Nat.sub_mul_div k D.labW 1
      have hm : (k-D.labW)%D.labW=k%D.labW := by
        simpa using Nat.sub_mul_mod (show D.labW*1 ≤ k by omega)
      simp [hdiv,h0,show D.labW ≤ k by omega,hk,fieldBits,hd,hm]
  · simp [toInf,FieldData.tagCode,he,hk]


end BranchOutputCodesRL
end


section
set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL
namespace RatioEraseAlgebraRL

def coeff (D : FieldData) (z : D.Fq2) (j : ℕ) :=
  ((AdjoinRoot.modByMonicHom D.F_monic) z).coeff j

lemma ext_coeff (D : FieldData) {z w : D.Fq2}
    (h0 : coeff D z 0=coeff D w 0) (h1 : coeff D z 1=coeff D w 1) : z=w := by
  apply (AdjoinRoot.powerBasisAux' D.F_monic).repr.injective
  ext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  have hi : i.val < 2 := D.F_deg ▸ i.isLt
  rcases (show i.val=0 ∨ i.val=1 by omega) with he|he
  · exact he ▸ h0
  · exact he ▸ h1

lemma quadraticEval_mk (D : FieldData) (a b : D.Fq) :
    quadraticEval D a b = AdjoinRoot.mk D.F (Polynomial.C a+Polynomial.C b*Polynomial.X) := by
  simp [quadraticEval,map_add,map_mul]

lemma quadraticEval_coeff (D : FieldData) (a b : D.Fq) :
    coeff D (quadraticEval D a b) 0=a ∧ coeff D (quadraticEval D a b) 1=b := by
  have hp : (Polynomial.C a+Polynomial.C b*Polynomial.X).natDegree≤1 := by
    apply le_trans (Polynomial.natDegree_add_le _ _)
    apply max_le
    · simp
    · apply le_trans Polynomial.natDegree_mul_le
      simp
  have hdeg : (Polynomial.C a+Polynomial.C b*Polynomial.X).degree < D.F.degree := by
    apply Polynomial.degree_lt_degree
    rw [D.F_deg]
    omega
  simp only [coeff,quadraticEval_mk,AdjoinRoot.modByMonicHom_mk]
  rw [(Polynomial.modByMonic_eq_self_iff D.F_monic).mpr hdeg]
  simp

lemma quadraticEval_coeffs (D : FieldData) (z : D.Fq2) :
    quadraticEval D (coeff D z 0) (coeff D z 1)=z :=
  ext_coeff D (quadraticEval_coeff D _ _).1 (quadraticEval_coeff D _ _).2

lemma quadraticEval_eq_zero (D : FieldData) (a b : D.Fq) :
    quadraticEval D a b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    have h0 := (quadraticEval_coeff D a b).1
    have h1 := (quadraticEval_coeff D a b).2
    rw [h] at h0 h1
    simpa [coeff] using And.intro h0.symm h1.symm
  · rintro ⟨rfl,rfl⟩
    simp [quadraticEval]

lemma root_relation (D : FieldData) :
    AdjoinRoot.root D.F ^ 2 + algebraMap D.Fq D.Fq2 (D.F.coeff 1)*AdjoinRoot.root D.F +
      algebraMap D.Fq D.Fq2 (D.F.coeff 0)=0 := by
  have h2 : D.F.coeff 2=1 := D.F_deg ▸ D.F_monic.coeff_natDegree
  have hf := Polynomial.as_sum_range' D.F 3 (by rw [D.F_deg]; decide)
  have hf' : D.F=Polynomial.C (D.F.coeff 0)+Polynomial.C (D.F.coeff 1)*Polynomial.X+Polynomial.X^2 := by
    simpa [Finset.sum_range_succ,h2,←Polynomial.C_mul_X_pow_eq_monomial] using hf
  have hr := congrArg (AdjoinRoot.mk D.F) hf'
  simp only [AdjoinRoot.mk_self,map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X] at hr
  change 0 = algebraMap D.Fq D.Fq2 (D.F.coeff 0)+algebraMap D.Fq D.Fq2 (D.F.coeff 1)*AdjoinRoot.root D.F+
    AdjoinRoot.root D.F^2 at hr
  linear_combination -hr

lemma quadratic_product (D : FieldData) (c b : D.Fq) :
    quadraticEval D c b * quadraticEval D (c-D.F.coeff 1*b) (-b)=
      algebraMap D.Fq D.Fq2 (denominator D c b) := by
  simp only [quadraticEval,denominator,map_add,map_sub,map_mul,map_neg]
  linear_combination -(algebraMap D.Fq D.Fq2 b)^2 * root_relation D

lemma denominator_nonzero (D : FieldData) (c b : D.Fq) (h : quadraticEval D c b≠0) :
    denominator D c b≠0 := by
  intro hd
  have hp := quadratic_product D c b
  rw [hd,map_zero] at hp
  have hz : quadraticEval D (c-D.F.coeff 1*b) (-b)=0 :=
    mul_left_cancel₀ h (hp.trans (mul_zero _).symm)
  obtain ⟨hc,hb⟩ := (quadraticEval_eq_zero D _ _).mp hz
  have hb' : b=0 := neg_eq_zero.mp hb
  have hc' : c=0 := by simpa [hb'] using hc
  exact h ((quadraticEval_eq_zero D _ _).mpr ⟨hc',hb'⟩)

lemma quadratic_inverse (D : FieldData) (c b : D.Fq) :
    (quadraticEval D c b)⁻¹ = quadraticEval D
      ((c-D.F.coeff 1*b)*(denominator D c b)⁻¹) (-b*(denominator D c b)⁻¹) := by
  by_cases hz : quadraticEval D c b=0
  · obtain ⟨rfl,rfl⟩ := (quadraticEval_eq_zero D _ _).mp hz
    simp [quadraticEval,denominator]
  · have hd := denominator_nonzero D c b hz
    have hm : quadraticEval D c b * quadraticEval D
        ((c-D.F.coeff 1*b)*(denominator D c b)⁻¹) (-b*(denominator D c b)⁻¹) = 1 := by
      calc _ = (quadraticEval D c b * quadraticEval D (c-D.F.coeff 1*b) (-b)) *
          algebraMap D.Fq D.Fq2 ((denominator D c b)⁻¹) := by
            simp only [quadraticEval,map_add,map_sub,map_mul,map_neg]
            ring
        _ = 1 := by rw [quadratic_product,←map_mul,mul_inv_cancel₀ hd,map_one]
    exact inv_eq_of_mul_eq_one_right hm


lemma fermat_inverse (D : FieldData) (hq : 2 < D.q) (x : D.Fq) : x^(D.q-2)=x⁻¹ := by
  by_cases hx : x=0
  · simp [hx,show D.q-2≠0 by omega]
  · exact fq_pow_q_sub_two_eq_inv D hx

def fraction (D : FieldData) (a b : D.Fq) : D.Fq :=
  let d := denominator D (1+a) b ^ (D.q-2)
  let A := (1+a-D.F.coeff 1*b)*d
  let B := b*d
  A*(1-A)+D.F.coeff 0*(B*B)

def recover (D : FieldData) (a b : D.Fq) : D.Fq :=
  if a=1 ∧ b=0 then 0 else fraction D a b

lemma inverse_fraction (D : FieldData) (hq : 2 < D.q) (z : D.Fq2) :
    coeff D ((1+z)⁻¹-((1+z)⁻¹)^2) 0 = fraction D (coeff D z 0) (coeff D z 1) := by
  let a := coeff D z 0
  let b := coeff D z 1
  let d := (denominator D (1+a) b)⁻¹
  let A := (1+a-D.F.coeff 1*b)*d
  let B := b*d
  have he : 1+z=quadraticEval D (1+a) b := by
    conv_lhs => rw [←quadraticEval_coeffs D z]
    simp only [quadraticEval,map_add,map_one]
    ring
  have hi : (1+z)⁻¹=quadraticEval D A (-B) := by
    rw [he,quadratic_inverse]
    simp only [A,B,d,neg_mul]
  have heq : (quadraticEval D A (-B))-(quadraticEval D A (-B))^2 =
      quadraticEval D (A*(1-A)+D.F.coeff 0*(B*B)) (-B+2*A*B+D.F.coeff 1*(B*B)) := by
    simp only [quadraticEval,map_add,map_sub,map_mul,map_neg,map_ofNat,map_one]
    linear_combination -(algebraMap D.Fq D.Fq2 B)^2 * root_relation D
  rw [hi,heq,(quadraticEval_coeff D _ _).1]
  simp only [fraction,fermat_inverse D hq]
  rfl

lemma recover_correct (D : FieldData) (hq : 2 < D.q) (p : RatioParam D) :
    recover D (coeff D p.val.1.2 0) (coeff D p.val.1.2 1)=p.val.2 := by
  let z := p.val.1.2
  let t := p.val.2
  have h1 : z=1 ↔ coeff D z 0=1 ∧ coeff D z 1=0 := by
    constructor
    · intro hz; rw [hz]; simpa [quadraticEval] using quadraticEval_coeff D 1 0
    · intro h; apply ext_coeff D
      · exact h.1.trans (by simpa [quadraticEval] using (quadraticEval_coeff D 1 0).1.symm)
      · exact h.2.trans (by simpa [quadraticEval] using (quadraticEval_coeff D 1 0).2.symm)
  rcases p.property with ⟨hz,ht⟩|⟨hz,ht⟩
  · change z=1 at hz
    change t=0 at ht
    change recover D (coeff D z 0) (coeff D z 1)=t
    rw [recover,if_pos (h1.mp hz)]
    exact ht.symm
  · change z≠1 at hz
    change algebraMap D.Fq D.Fq2 t*(1+z)^2=z at ht
    have hp : 1+z≠0 := by
      intro hp
      have hz0 : z=0 := by simpa [hp] using ht.symm
      simpa [hz0] using hp
    have he : algebraMap D.Fq D.Fq2 t=(1+z)⁻¹-((1+z)⁻¹)^2 := by
      have hs : (1+z)^2≠(0 : D.Fq2) := by simpa only [pow_two] using mul_ne_zero hp hp
      apply (mul_left_injective₀ hs)
      field_simp
      linear_combination ht
    have hc := congrArg (fun w=>coeff D w 0) he
    have htcoeff : coeff D (algebraMap D.Fq D.Fq2 t) 0=t := by
      simpa [quadraticEval] using (quadraticEval_coeff D t 0).1
    rw [htcoeff,inverse_fraction D hq] at hc
    change recover D (coeff D z 0) (coeff D z 1)=t
    rw [recover,if_neg (fun h=>hz (h1.mpr h))]
    exact hc.symm

end RatioEraseAlgebraRL
end


section
set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL
open BranchOutputRegistersRL BranchOutputFlagsRL
namespace RatioEraseCircuitRL

def values (D : FieldData) (a b : D.Fq) (n : ℕ) : D.Fq :=
  let u := D.F.coeff 1
  let v := D.F.coeff 0
  let c := 1+a
  let den := denominator D c b
  let d := den^(D.q-2)
  [a,b,1,u,v,c,c*b,u*(c*b),c*c,b*b,v*(b*b),c*c-u*(c*b),den,d,
    c^(D.q-2),u*b,c-u*b,(c-u*b)*d,1-(c-u*b)*d,b*d,a-1,
    ((c-u*b)*d)*(1-(c-u*b)*d),(b*d)*(b*d),v*((b*d)*(b*d)),
    ((c-u*b)*d)*(1-(c-u*b)*d)+v*((b*d)*(b*d))].getD n 0

def prog : List Instruction := program++[.mul 17 18,.mul 19 19,.mul 4 22,.add 21 23]
def cmd (j : ℕ) : Instruction := prog[j]?.getD (.power 0)
def exec (D : FieldData) (fuel : List ℕ) (start scr m : ℕ) :=
  (List.range m).flatMap (fun j=>stage D fuel start scr (5+j) (cmd j))

lemma cmd_valid (j : ℕ) (hj : j < 20) : validInstruction (5+j) (cmd j) := by
  interval_cases j <;> simp [cmd,prog,program,validInstruction]
lemma cmd_values (D : FieldData) (a b : D.Fq) (j : ℕ) (hj : j < 20) :
    interpret D (values D a b) (cmd j)=values D a b (5+j) := by
  interval_cases j <;> simp [interpret,cmd,prog,program,values,denominator,mul_assoc]

lemma exec_eval (D : FieldData) (hq : 2 < D.q) {N start scr : ℕ} (hN : Ready D N)
    (hscr : start+25*wordSize D ≤ scr) (a b : D.Fq) (s : ℕ→Bool)
    (hinit : ∀ t < 5,Read D s (wordAt D start t) (values D a b t))
    (hzero : ∀ k,start+5*wordSize D ≤ k → k < scr+scratchSize D → s k=false)
    (m : ℕ) (hm : m ≤ 20) :
    let st := evalOps (exec D (List.range N) start scr m) s
    (∀ k,k < start+5*wordSize D ∨ start+(5+m)*wordSize D ≤ k → st k=s k) ∧
    (∀ t < 5+m,Read D st (wordAt D start t) (values D a b t)) := by
  induction m with
  | zero =>
    constructor
    · intro k _; rfl
    · simpa only [Nat.add_zero,exec,List.range_zero,List.flatMap_nil,evalOps_nil] using hinit
  | succ m ih =>
    obtain ⟨hout,hin⟩ := ih (by omega)
    let st := evalOps (exec D (List.range N) start scr m) s
    change ∀ k,k < start+5*wordSize D ∨ start+(5+m)*wordSize D ≤ k → st k=s k at hout
    change ∀ t < 5+m,Read D st (wordAt D start t) (values D a b t) at hin
    have hbase := Nat.mul_le_mul_right (wordSize D) (by omega : 5≤5+m)
    have hm20 : m < 20 := by omega
    have hnext : start+(5+m+1)*wordSize D ≤ scr := by
      have := Nat.mul_le_mul_right (wordSize D) (by omega : 5+m+1 ≤ 25)
      omega
    have hs : ∀ k < scratchSize D,st (scr+k)=false := by
      intro k hk
      have hb : start+(5+m)*wordSize D ≤ scr := by
        have := Nat.mul_le_mul_right (wordSize D) (by omega : 5+m ≤ 25); omega
      have hb5 : start+5*wordSize D ≤ scr := by
        have := Nat.mul_le_mul_right (wordSize D) (by omega : 5 ≤ 25); omega
      rw [hout _ (.inr (by omega)),hzero _ (by omega) (by omega)]
    have he := stage_eval D hq (W:=scr+scratchSize D) (cmd m) hN hnext le_rfl
      (cmd_valid m hm20) (values D a b) st hin hs
    rw [cmd_values D a b m hm20] at he
    change _ ∧ _
    simp only [exec,List.range_succ,List.flatMap_append,List.flatMap_singleton,evalOps_append]
    change (∀ k,k < start+5*wordSize D ∨ start+(5+(m+1))*wordSize D ≤ k →
      evalOps (stage D (List.range N) start scr (5+m) (cmd m)) st k=s k) ∧
      (∀ t < 5+(m+1),Read D (evalOps (stage D (List.range N) start scr (5+m) (cmd m)) st)
        (wordAt D start t) (values D a b t))
    simp only [he]
    constructor
    · intro k hk
      have hh : (5+(m+1))*wordSize D=(5+m)*wordSize D+wordSize D := by ring
      rw [xorWord_out D st _ _ _ (by dsimp [wordAt]; omega)]
      exact hout k (by omega)
    · intro t ht
      by_cases hlt : t < 5+m
      · exact word_read_keep D st (n:=5+m) (t:=t) (by omega) _ _ (hin t hlt)
      · have ht' : t=5+m := by omega
        subst t
        apply word_read_xor D st
        intro k hk
        have hbound : wordAt D start (5+m)+k < scr+scratchSize D := by
          dsimp [wordAt] at *
          have heq : (5+m+1)*wordSize D=(5+m)*wordSize D+wordSize D := by ring
          omega
        rw [hout _ (.inr (by dsimp [wordAt]; omega)),hzero _ (by
          dsimp [wordAt]
          have := Nat.mul_le_mul_right (wordSize D) (by omega : 5 ≤ 5+m); omega) hbound]

lemma exec_valid (D : FieldData) {W N start scr : ℕ} (hN : Ready D N)
    (hscr : start+25*wordSize D ≤ scr) (hW : scr+scratchSize D ≤ W) :
    ∀ op∈exec D (List.range N) start scr 20,ValidOp W op := by
  intro op hop
  simp only [exec,List.mem_flatMap,List.mem_range] at hop
  obtain ⟨j,hj,hop⟩ := hop
  apply stage_valid D (cmd j) hN _ hW (cmd_valid j hj) op hop
  have := Nat.mul_le_mul_right (wordSize D) (by omega : 5+j+1 ≤ 25)
  omega

lemma exec_wires (D : FieldData) {P : ℕ→Prop} {N start scr : ℕ} (hN : Ready D N)
    (hc : ∀ k < 25*wordSize D,P (start+k)) (hs : ∀ k < scratchSize D,P (scr+k)) :
    ∀ op∈exec D (List.range N) start scr 20,opAllWires P op := by
  intro op hop
  simp only [exec,List.mem_flatMap,List.mem_range] at hop
  obtain ⟨j,hj,hop⟩ := hop
  apply stage_wires D (cmd j) hN (cmd_valid j hj) _ hs op hop
  intro t ht k hk
  dsimp [wordAt]
  rw [show start+t*wordSize D+k=start+(t*wordSize D+k) by omega]
  apply hc
  have h := Nat.mul_le_mul_right (wordSize D) (by omega : t+1 ≤ 25)
  simp only [Nat.add_mul,Nat.one_mul] at h
  omega


def inW (D : FieldData) := 1+2*wordSize D
def outW (D : FieldData) := inW D+(D.r+1)*D.labW
def cache (D : FieldData) := outW D
def flag (D : FieldData) := cache D+25*wordSize D
def scratch (D : FieldData) := flag D+1
def width (D : FieldData) := scratch D+scratchSize D

def compute (D : FieldData) (fuel : List ℕ) :=
  initOps D fuel 1 (1+wordSize D) (cache D)++exec D fuel (cache D) (scratch D) 20++
  testPairOps fuel (wordAt D (cache D) 20) (wordAt D (cache D) 1) (wordSize D) (scratch D) (flag D)
def copy (D : FieldData) (fuel : List ℕ) :=
  ctrlCopyInvOps fuel (flag D) (wordAt D (cache D) 24) (inW D+D.labW) (wordSize D)
def ops (D : FieldData) (fuel : List ℕ) := compute D fuel++copy D fuel++(compute D fuel).reverse
def circuit (D : FieldData) (N : ℕ) := compileOps (width D) (ops D (List.range N))

lemma width_in (D : FieldData) : ((1+2*D.r*D.labW)+(D.r+1)*D.labW) ≤ width D := by
  dsimp [width,scratch,flag,cache,outW,inW,wordSize]; simp only [Nat.mul_assoc]; omega
lemma width_out (D : FieldData) : 1+2*D.r*D.labW ≤ width D := by
  have := width_in D; omega
lemma compute_valid (D : FieldData) {N : ℕ} (hN : Ready D N) :
    ∀ op∈compute D (List.range N),ValidOp (width D) op := by
  have hw := labW_pos D
  have hr := D.hr
  intro op hop
  simp only [compute,List.mem_append] at hop
  rcases hop with (h|h)|h
  · apply initOps_valid D hN _ _ _ op h <;>
      dsimp [cache,outW,inW,width,scratch,flag] <;> omega
  · apply exec_valid D hN _ le_rfl op h
    dsimp [cache,scratch,flag]; omega
  · apply testPair_valid (ready_mul D hN |>.trans' (by exact Nat.le_max_left _ _)) _ _ _ _ op h
    all_goals dsimp [wordAt,flag,scratch,width]; have := scratch_two_words D; omega

lemma compute_wires (D : FieldData) {N : ℕ} (hN : Ready D N) :
    ∀ op∈compute D (List.range N),
      opAllWires (fun k=>¬(inW D ≤ k ∧ k < outW D)) op := by
  have hci : inW D ≤ cache D := by dsimp [cache,outW]; omega
  intro op hop
  simp only [compute,List.mem_append] at hop
  rcases hop with (h|h)|h
  · apply initOps_wires D hN _ _ _ op h
    all_goals intro k hk; dsimp [inW,cache] at *; omega
  · apply exec_wires D hN _ _ op h
    all_goals intro k hk; dsimp [cache,scratch,flag] at *; omega
  · apply testPair_wires (show wordSize D ≤ N by dsimp [Ready] at hN; omega) _ _ _ _ op h
    all_goals first | (intro k hk) | skip
    all_goals dsimp [wordAt,cache,scratch,flag] at *; omega

lemma compute_eval (D : FieldData) (hq : 2 < D.q) {N : ℕ} (hN : Ready D N)
    (a b : D.Fq) (s : ℕ→Bool) (ha : Read D s 1 a) (hb : Read D s (1+wordSize D) b)
    (hz : ∀ k,cache D ≤ k → s k=false) :
    let st := evalOps (compute D (List.range N)) s
    (∀ k,k < cache D ∨ flag D+1 ≤ k → st k=s k) ∧
    (∀ t < 25,Read D st (wordAt D (cache D) t) (values D a b t)) ∧
    st (flag D)=decide (a=1 ∧ b=0) := by
  have hci : inW D ≤ cache D := by dsimp [cache,outW]; omega
  let s1 := evalOps (initOps D (List.range N) 1 (1+wordSize D) (cache D)) s
  have hs1 : s1=load D (cache D) (values D a b) 5 s := by
    change s1=load D (cache D) (expressionValues D a b) 5 s
    exact initOps_eval D hN (by dsimp [cache,outW,inW]; omega)
      (by dsimp [cache,outW,inW]; omega) a b s ha hb
  have hs1out : ∀ k,k < cache D ∨ cache D+5*wordSize D ≤ k → s1 k=s k := by
    rw [hs1]; exact load_out D (cache D) (values D a b) 5 s
  have hs1in : ∀ t < 5,Read D s1 (wordAt D (cache D) t) (values D a b t) := by
    rw [hs1]
    exact load_read D _ _ _ _ (fun k _=>hz _ (by omega))
  have hs1zero : ∀ k,cache D+5*wordSize D ≤ k → k < scratch D+scratchSize D → s1 k=false := by
    intro k hk _
    rw [hs1out k (.inr hk),hz k (by omega)]
  let s2 := evalOps (exec D (List.range N) (cache D) (scratch D) 20) s1
  have hs2 := exec_eval D hq hN (by dsimp [scratch,flag]; omega) a b s1 hs1in hs1zero 20 le_rfl
  change (∀ k,k < cache D+5*wordSize D ∨ cache D+25*wordSize D ≤ k → s2 k=s1 k) ∧
    (∀ t < 25,Read D s2 (wordAt D (cache D) t) (values D a b t)) at hs2
  have hs2out : ∀ k,k < cache D ∨ flag D ≤ k → s2 k=s k := by
    intro k hk
    rw [hs2.1 k (by dsimp [flag] at hk; omega),hs1out k (by dsimp [flag] at hk; omega)]
  have hr20 : Read D s2 (wordAt D (cache D) 20) (a-1) := hs2.2 20 (by decide)
  have hr1 : Read D s2 (wordAt D (cache D) 1) b := hs2.2 1 (by decide)
  have hfs := testPair_eval D (W:=width D) (ready_mul D hN |>.trans' (Nat.le_max_left _ _))
    (a:=wordAt D (cache D) 20) (b:=wordAt D (cache D) 1) (scr:=scratch D) (flag:=flag D)
    (.inr (by dsimp [wordAt]; omega))
    (by dsimp [wordAt,flag]; omega) (by dsimp [wordAt,flag]; omega)
    (by dsimp [scratch]; omega) (by dsimp [width]; exact Nat.add_le_add_left (scratch_two_words D) _)
    s2 (a-1) b hr20 hr1
    (fun i _=>by rw [hs2out _ (.inr (by dsimp [scratch]; omega)),hz _ (by dsimp [scratch,flag]; omega)])
    (by rw [hs2out _ (.inr le_rfl),hz _ (by dsimp [flag]; omega)])
  simp only [compute,evalOps_append]
  change _ ∧ _
  rw [hfs]
  dsimp only
  have hcf : cache D ≤ flag D := by dsimp [flag]; omega
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [if_neg (by omega),hs2out k (by omega)]
  · intro t ht j hj i hi
    dsimp only
    have hbnd := Nat.mul_le_mul_right (wordSize D) ht
    have hp := word_point_lt D hj hi
    simp only [Nat.succ_mul] at hbnd
    rw [if_neg (by dsimp [wordAt,flag]; omega)]
    exact hs2.2 t ht j hj i hi
  · simp only [↓reduceIte,sub_eq_zero]

lemma copy_valid (D : FieldData) {N : ℕ} (hN : Ready D N) :
    ∀ op∈copy D (List.range N),ValidOp (width D) op := by
  apply ctrlCopyInvOps_valid (show wordSize D ≤ N by dsimp [Ready] at hN; omega)
  all_goals
    dsimp [wordAt,width,scratch,flag,cache,outW]
    have he : (D.r+1)*D.labW=wordSize D+D.labW := by dsimp [wordSize]; ring
    omega

lemma ops_valid (D : FieldData) {N : ℕ} (hN : Ready D N) :
    ∀ op∈ops D (List.range N),ValidOp (width D) op := by
  intro op hop
  simp only [ops,List.mem_append,List.mem_reverse] at hop
  rcases hop with (h|h)|h
  · exact compute_valid D hN op h
  · exact copy_valid D hN op h
  · exact compute_valid D hN op h

end RatioEraseCircuitRL
end


section
set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL
open BranchOutputRegistersRL BranchOutputFlagsRL BranchOutputCopyRL BranchOutputCodesRL
open RatioEraseAlgebraRL RatioEraseCircuitRL
namespace RatioEraseNativeRL

lemma row_stream (D : FieldData) (p : Bool×D.Fq2) (k : ℕ) :
    toInf (boolAppCode (fq2Code D) p) k =
      if k=0 then p.1 else
      if k < 1+wordSize D then fieldBits D (coeff D p.2 0) (k-1) else
      if k < inW D then fieldBits D (coeff D p.2 1) (k-(1+wordSize D)) else false := by
  have he : fq2Code D p.2=fieldPairCode D (coeff D p.2 0,coeff D p.2 1) := rfl
  rw [stream_bool,he,stream_pair]
  by_cases hk : k=0
  · simp [hk]
  · simp only [if_neg hk]
    have h1 : k-1 < wordSize D ↔ k < 1+wordSize D := by omega
    have h2 : k-1 < 2*wordSize D ↔ k < inW D := by dsimp [inW]; omega
    simp only [h1,h2,Nat.sub_sub]

lemma param_stream (D : FieldData) (p : (Bool×D.Fq2)×D.Fq) (k : ℕ) :
    toInf (ratioParamCode D p) k = if k < inW D then
      toInf (boolAppCode (fq2Code D) p.1) k else
      if inW D+D.labW ≤ k ∧ k < outW D then fieldBits D p.2 (k-(inW D+D.labW)) else false := by
  rw [ratioParamCode,stream_append,stream_tag_field]
  have he : 1+2*D.r*D.labW=inW D := by dsimp [inW,wordSize]; ring
  have ho : outW D=inW D+D.labW+wordSize D := by dsimp [outW,wordSize]; ring
  simp only [he]
  by_cases hk : k < inW D
  · simp [hk]
  · simp only [if_neg hk]
    have hcond : D.labW ≤ k-inW D ∧ k-inW D < D.labW+wordSize D ↔
        inW D+D.labW ≤ k ∧ k < outW D := by rw [ho]; omega
    simp only [hcond,Nat.sub_sub]

lemma param_read (D : FieldData) (p : RatioParam D) :
    Read D (toInf (ratioParamCode D p.val)) 1 (coeff D p.val.1.2 0) ∧
    Read D (toInf (ratioParamCode D p.val)) (1+wordSize D) (coeff D p.val.1.2 1) := by
  constructor <;> intro j hj i hi
  all_goals
    have hb := word_point_lt D hj hi
    have hd : (j*D.labW+i)/D.labW=j := by
      rw [add_comm,Nat.add_mul_div_right _ _ (labW_pos D),Nat.div_eq_of_lt hi]; omega
    have hm : (j*D.labW+i)%D.labW=i := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]
    rw [param_stream,if_pos (by dsimp [inW]; omega),row_stream]
  · simp only [if_neg (by omega : 1+j*D.labW+i≠0),if_pos (by omega : 1+j*D.labW+i < 1+wordSize D),
      fieldBits,show 1+j*D.labW+i-1=j*D.labW+i by omega,hd,hm]
  · simp only [if_neg (by omega : 1+wordSize D+j*D.labW+i≠0),
      if_neg (by omega : ¬1+wordSize D+j*D.labW+i < 1+wordSize D),
      if_pos (by dsimp [inW]; omega : 1+wordSize D+j*D.labW+i < inW D),
      fieldBits,show 1+wordSize D+j*D.labW+i-(1+wordSize D)=j*D.labW+i by omega,hd,hm]

lemma param_zero (D : FieldData) (p : RatioParam D) (k : ℕ) (hk : cache D ≤ k) :
    toInf (ratioParamCode D p.val) k=false := by
  rw [param_stream,if_neg (by dsimp [cache,outW] at hk; omega),if_neg (by dsimp [cache] at hk; omega)]

lemma copy_eval (D : FieldData) {N : ℕ} (hN : Ready D N) (a b : D.Fq) (s : ℕ→Bool)
    (hr : Read D s (wordAt D (cache D) 24) (values D a b 24))
    (hf : s (flag D)=decide (a=1 ∧ b=0)) (k : ℕ) :
    evalOps (copy D (List.range N)) s k =
      if inW D+D.labW ≤ k ∧ k < outW D then
        xor (s k) (fieldBits D (recover D a b) (k-(inW D+D.labW))) else s k := by
  have hR : wordSize D ≤ N := by dsimp [Ready] at hN; omega
  have ho : outW D=inW D+D.labW+wordSize D := by dsimp [outW,wordSize]; ring
  have hsrc : wordAt D (cache D) 24+wordSize D ≤ flag D := by dsimp [wordAt,flag]; omega
  have hdest : outW D ≤ wordAt D (cache D) 24 := by dsimp [wordAt,cache]; omega
  rw [copy,ctrlCopyInvOps_eval hR (.inr hsrc) (.inr (by omega)) (.inr (by omega)) s k,←ho]
  by_cases hk : inW D+D.labW ≤ k ∧ k < outW D
  · rw [if_pos hk,if_pos hk,read_fieldBits D s _ _ hr _ (by omega),hf]
    have hv : values D a b 24=fraction D a b := rfl
    rw [hv]
    by_cases he : a=1 ∧ b=0
    · simp [recover,he,fieldBits,digit_zero]
    · simp [recover,he]
  · rw [if_neg hk,if_neg hk]

lemma ops_eval (D : FieldData) (hq : 2 < D.q) {N : ℕ} (hN : Ready D N) (p : RatioParam D) :
    ofInf (evalOps (ops D (List.range N)) (toInf (padTo (width D) (ratioParamCode D p.val))))=
      padTo (width D) (boolAppCode (fq2Code D) p.val.1) := by
  let s := toInf (ratioParamCode D p.val)
  let st := evalOps (compute D (List.range N)) s
  obtain ⟨ha,hb⟩ := param_read D p
  have he := compute_eval D hq hN (coeff D p.val.1.2 0) (coeff D p.val.1.2 1) s ha hb (param_zero D p)
  change (∀ k,k < cache D ∨ flag D+1 ≤ k → st k=s k) ∧
    (∀ t < 25,Read D st (wordAt D (cache D) t) (values D (coeff D p.val.1.2 0) (coeff D p.val.1.2 1) t)) ∧
    st (flag D)=decide (coeff D p.val.1.2 0=1 ∧ coeff D p.val.1.2 1=0) at he
  have hc : ∀ k,evalOps (copy D (List.range N)) st k =
      if inW D+D.labW ≤ k ∧ k < outW D then xor (st k) (fieldBits D p.val.2 (k-(inW D+D.labW))) else st k := by
    intro k
    rw [copy_eval D hN _ _ st (he.2.1 24 (by decide)) he.2.2 k,recover_correct D hq p]
  have hbennett := evalOps_bennett_at (W:=width D) (fun k=>inW D ≤ k ∧ k < outW D)
    (compute D (List.range N)) (copy D (List.range N)) s (compute_valid D hN)
    (compute_wires D hN) (fun k hk=>by change evalOps (copy D (List.range N)) st k=st k; rw [hc,if_neg (by omega)])
  rw [stream_pad (width_in D)]
  funext i
  have htgt : padTo (width D) (boolAppCode (fq2Code D) p.val.1) i=
      toInf (boolAppCode (fq2Code D) p.val.1) i.val := by
    have hh := congrFun (stream_pad (width_out D) (boolAppCode (fq2Code D) p.val.1)) i.val
    simpa only [toInf,dif_pos i.isLt] using hh
  change evalOps (ops D (List.range N)) s i.val=_
  rw [htgt]
  have hrowzero : inW D ≤ i.val → toInf (boolAppCode (fq2Code D) p.val.1) i.val=false := by
    intro hi
    have hlen : 1+2*D.r*D.labW ≤ i.val := by simpa only [inW,wordSize,Nat.mul_assoc] using hi
    exact dif_neg (not_lt.mpr hlen)
  by_cases hk : inW D ≤ i.val ∧ i.val < outW D
  · change evalOps (compute D (List.range N)++copy D (List.range N)++(compute D (List.range N)).reverse) s i.val=_
    rw [hbennett.2 _ hk,hc,he.1 _ (.inl (by dsimp [cache]; omega)),hrowzero hk.1]
    change (if inW D+D.labW ≤ i.val ∧ i.val < outW D then _ else _)=false
    by_cases hdest : inW D+D.labW ≤ i.val ∧ i.val < outW D
    · rw [if_pos hdest]
      have hs : s i.val=fieldBits D p.val.2 (i.val-(inW D+D.labW)) := by
        rw [show s=toInf (ratioParamCode D p.val) by rfl,param_stream,if_neg (by omega),if_pos hdest]
      rw [hs,Bool.xor_self]
    · rw [if_neg hdest]
      rw [show s=toInf (ratioParamCode D p.val) by rfl,param_stream,if_neg (by omega),if_neg hdest]
  · change evalOps (compute D (List.range N)++copy D (List.range N)++(compute D (List.range N)).reverse) s i.val=_
    rw [hbennett.1 _ hk]
    change toInf (ratioParamCode D p.val) i.val=_
    rw [param_stream]
    by_cases hi : i.val < inW D
    · rw [if_pos hi]
    · rw [if_neg hi,if_neg (by omega),hrowzero (by omega)]

end RatioEraseNativeRL
end


section

-- Polynomial-time builders adapted from dmitry's accepted Apache-2.0
-- Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f.
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL
namespace BranchPrinterCoreRL
lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega


lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]


lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le


lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq


lemma digitW_eq_bits_length (D : FieldData) : D.digitW = (D.p - 1).bits.length := by
  have hp2 : 2 ≤ D.p := D.hp.two_le
  have hle : D.digitW ≤ (D.p - 1).bits.length := by
    unfold FieldData.digitW
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have hlt := natBits_length_le_iff.mp (le_refl (D.p - 1).bits.length)
    omega
  have hge : (D.p - 1).bits.length ≤ D.digitW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) D.p
    change D.p ≤ 2 ^ D.digitW at hp
    omega
  omega


lemma natBits_getElem?_getD (n i : ℕ) : n.bits[i]?.getD false = n.testBit i := by
  induction n using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    cases i with
    | zero =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp
    | succ i =>
      by_cases h : Nat.bit b n = 0
      · have hb : b = false := by
          cases b <;> [rfl; exact absurd h (by simp [Nat.bit])]
        subst hb; simp at h; subst h; simp
      · rw [Nat.bits_append_bit _ _ (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
        simp [ih i, Nat.testBit_bit_succ]


lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring


section PolyTimeBuilders
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x ++ b x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair ha hb)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    {a : α → β} {b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x :: b x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair ha hb)

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_listReverse_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => (l x).reverse) := by
  rcases hl with ⟨Pl⟩
  exact ⟨(Pl.comp (PolyProgram.listReverse Automatic.enc default)).congr _ (fun _ => rfl)⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

lemma poly_comp_fst {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    {f : α → γ} (hf : Automatic.Poly f) : Automatic.Poly (fun x : α × β => f x.1) :=
  Automatic.Poly.comp hf Automatic.Poly.fst

lemma decodeBits_eq_foldl (bs : List Bool) :
    decodeBits bs = bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> ring

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr decodeBits (fun bs => (decodeBits_eq_foldl bs).symm)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def tokenEnds (xs : List Bool) : List ℕ :=
  (List.range xs.length).filter (fun i => !Nat.bodd i && !xs[i]?.getD true)

def tokenStarts (xs : List Bool) : List ℕ :=
  0 :: (tokenEnds xs).map (· + 2)

lemma poly_tokenStarts : Automatic.Poly tokenStarts := by
  unfold tokenStarts tokenEnds
  have hidx := poly_list_indices_comp (Automatic.Poly.identity : Automatic.Poly fun xs : List Bool => xs)
  have hpred : Automatic.Poly (fun x : List Bool × ℕ => !Nat.bodd x.2 && !x.1[x.2]?.getD true) :=
    poly_boolAnd_comp
      (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd))
      (poly_boolNot_comp (Automatic.Poly.list_getD_comp true Automatic.Poly.fst Automatic.Poly.snd))
  exact poly_cons_comp (Automatic.Poly.const 0)
    (Automatic.Poly.list_map
      (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 2))
      (Automatic.Poly.list_filter hpred hidx))

def encBinList (ms : List ℕ) : List Bool := ms.flatMap encBin

lemma encBinList_length_even (ms : List ℕ) : ∃ s, (encBinList ms).length = 2 * s := by
  induction ms with
  | nil => exact ⟨0, rfl⟩
  | cons m ms ih =>
    rcases ih with ⟨s, hs⟩
    dsimp only [encBinList] at hs
    refine ⟨m.bits.length + 1 + s, ?_⟩
    simp only [encBinList, List.flatMap_cons, List.length_append, encBin_length, hs]
    ring

lemma tokenEnds_encBin_append (m : ℕ) (rest : List Bool) :
    tokenEnds (encBin m ++ rest) = 2 * m.bits.length :: (tokenEnds rest).map (· + (encBin m).length) := by
  unfold tokenEnds
  have hlen : (encBin m ++ rest).length = 2 * m.bits.length + 2 + rest.length := by
    simp only [List.length_append, encBin_length]
  rw [hlen, List.range_add (n := 2 * m.bits.length + 2) (m := rest.length),
    List.range_add (n := 2 * m.bits.length) (m := 2), List.filter_append, List.filter_append]
  have hpre : (List.range (2 * m.bits.length)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i hi => ?_
    rw [List.mem_range] at hi
    by_cases hbi : Nat.bodd i = true
    · simp [hbi]
    · have hb_false : Nat.bodd i = false := Bool.eq_false_iff.mpr hbi
      have hdiv := Nat.bodd_add_div2 i
      rw [Nat.div2_val, hb_false] at hdiv
      have heq : i = 2 * (i / 2) := by simp at hdiv; exact hdiv.symm
      have hget : (encBin m ++ rest)[i]? = some true := by
        rw [List.getElem?_append_left (by rw [encBin_length]; omega), heq]
        exact encBin_getElem?_even (by omega)
      simp [hb_false, hget]
  have hmid : ((List.range 2).map (2 * m.bits.length + ·)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) = [2 * m.bits.length] := by
    have h0 : Nat.bodd (2 * m.bits.length) = false := by simp [Nat.bodd_mul]
    have h1 : Nat.bodd (2 * m.bits.length + 1) = true := by simp [Nat.bodd_add, Nat.bodd_mul]
    have hg0 : (encBin m ++ rest)[2 * m.bits.length]? = some false := by
      rw [List.getElem?_append_left (by rw [encBin_length]; omega)]
      exact encBin_getElem?_end m
    simp [List.range_succ, h0, h1, hg0]
  have hrst : ((List.range rest.length).map (2 * m.bits.length + 2 + ·)).filter
      (fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) =
      ((List.range rest.length).filter (fun i => !Nat.bodd i && !rest[i]?.getD true)).map (· + (encBin m).length) := by
    rw [List.filter_map]
    have hfilt_eq : (List.range rest.length).filter
        ((fun i => !Nat.bodd i && !(encBin m ++ rest)[i]?.getD true) ∘ fun x => 2 * m.bits.length + 2 + x) =
        (List.range rest.length).filter (fun i => !Nat.bodd i && !rest[i]?.getD true) := by
      apply List.filter_congr; intro j hj
      have hbe : Nat.bodd (2 * m.bits.length + 2 + j) = Nat.bodd j := by
        rw [show 2 * m.bits.length + 2 + j = 2 * (m.bits.length + 1) + j by omega,
          Nat.bodd_add, Nat.bodd_mul]; simp
      have hget : (encBin m ++ rest)[2 * m.bits.length + 2 + j]? = rest[j]? := by
        rw [List.getElem?_append_right (by rw [encBin_length]; omega), encBin_length,
          show 2 * m.bits.length + 2 + j - (2 * m.bits.length + 2) = j by omega]
      simp [Function.comp, hbe, hget]
    rw [hfilt_eq]
    refine List.map_congr_left fun k _ => ?_
    rw [encBin_length]; omega
  rw [hpre, hmid, hrst, List.nil_append, List.singleton_append]

lemma tokenStarts_encBin_append_getElem? (m : ℕ) (rest : List Bool) (j : ℕ) :
    (tokenStarts (encBin m ++ rest))[j + 1]? = ((tokenStarts rest)[j]?).map (· + (encBin m).length) := by
  unfold tokenStarts
  rw [tokenEnds_encBin_append, List.map_cons, List.map_map]
  cases j with
  | zero => simp [encBin_length]
  | succ j =>
    simp only [List.getElem?_cons_succ, List.getElem?_map]
    cases (tokenEnds rest)[j]? with
    | none => simp
    | some v => simp [Function.comp, Nat.add_assoc, Nat.add_comm 2 (encBin m).length]

lemma tokenStarts_encBinList (ms : List ℕ) (suf : List Bool) (j : ℕ) (hj : j < ms.length) :
    (tokenStarts (encBinList ms ++ suf))[j]?.getD 0 = (encBinList (ms.take j)).length := by
  induction ms generalizing j with
  | nil => simp at hj
  | cons m ms ih =>
    cases j with
    | zero => simp [tokenStarts, encBinList]
    | succ j =>
      simp only [encBinList, List.flatMap_cons, List.append_assoc, List.take_succ_cons, List.length_append]
      rw [tokenStarts_encBin_append_getElem?]
      have hj' : j < ms.length := by simpa using hj
      have ihj := ih j hj'
      cases hg : (tokenStarts (encBinList ms ++ suf))[j]? with
      | none =>
        exfalso
        have hlen : j < (tokenStarts (encBinList ms ++ suf)).length := by
          clear hj ih ihj hg
          induction ms generalizing j with
          | nil => simp at hj'
          | cons m' ms' ih2 =>
            cases j with
            | zero => simp [tokenStarts]
            | succ j' =>
              have hj'' : j' < ms'.length := by simp at hj'; exact hj'
              have hlt' := ih2 j' hj''
              simp only [encBinList, List.flatMap_cons, List.append_assoc, tokenStarts,
                tokenEnds_encBin_append, List.map_cons, List.map_map, List.length_cons, List.length_map] at hlt' ⊢
              exact Nat.succ_lt_succ hlt'
        exact absurd hg (ne_of_eq_of_ne (List.getElem?_eq_getElem hlen) (Option.some_ne_none _))
      | some v =>
        dsimp only [encBinList] at hg ihj ⊢
        rw [hg, Option.getD_some] at ihj
        rw [hg]
        simp only [Option.map_some, Option.getD_some, ihj, Nat.add_comm]

lemma parseBinFrom_tokenStarts (ms : List ℕ) (suf : List Bool) (j : ℕ) (hj : j < ms.length) :
    parseBinFrom (encBinList ms ++ suf) ((tokenStarts (encBinList ms ++ suf))[j]?.getD 0) = ms[j] := by
  rw [tokenStarts_encBinList ms suf j hj]
  have hsplit : ms = ms.take j ++ [ms[j]] ++ ms.drop (j + 1) := by
    have h1 := List.take_append_drop j ms
    have h2 : ms.drop j = [ms[j]] ++ ms.drop (j + 1) := by simpa using List.drop_eq_getElem_cons hj
    exact h1.symm.trans (congrArg (ms.take j ++ ·) h2) |>.trans (List.append_assoc _ _ _).symm
  have hstr : encBinList ms ++ suf = encBinList (ms.take j) ++ encBin ms[j] ++ (encBinList (ms.drop (j + 1)) ++ suf) := by
    conv_lhs => rw [hsplit]
    simp only [encBinList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [hstr]
  exact parseBinFrom_eq _ _ _ (encBinList_length_even _)

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0

def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0

def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)

def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

def dWRaw (xs : List Bool) : ℕ := (pRaw xs - 1).bits.length

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

def expBitsRaw (xs : List Bool) : List Bool := (qRaw xs - 2).bits

def negFRaw (xs : List Bool) : List ℕ :=
  ((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map fun j =>
    if parseBinFrom xs ((tokenStarts xs)[2 + j]?.getD 0) = 0 then 0
    else pRaw xs - parseBinFrom xs ((tokenStarts xs)[2 + j]?.getD 0)

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))

lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)

lemma poly_dWRaw : Automatic.Poly dWRaw := by
  unfold dWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp poly_pRaw (Automatic.Poly.const 1)))

lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))

lemma poly_expBitsRaw : Automatic.Poly expBitsRaw := by
  unfold expBitsRaw
  exact poly_natBits_comp (poly_natSub_comp poly_qRaw (Automatic.Poly.const 2))

lemma poly_negFRaw : Automatic.Poly negFRaw := by
  unfold negFRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  have hxs : Automatic.Poly (fun x : List Bool × ℕ => x.1) := Automatic.Poly.fst
  have hj : Automatic.Poly (fun x : List Bool × ℕ => x.2) := Automatic.Poly.snd
  have htok : Automatic.Poly (fun x : List Bool × ℕ => (tokenStarts x.1)[2 + x.2]?.getD 0) :=
    Automatic.Poly.list_getD_comp 0 (Automatic.Poly.comp poly_tokenStarts hxs)
      (poly_natAdd_comp (Automatic.Poly.const 2) hj)
  have hc : Automatic.Poly (fun x : List Bool × ℕ => parseBinFrom x.1 ((tokenStarts x.1)[2 + x.2]?.getD 0)) :=
    poly_parseBinFrom_comp hxs htok
  exact Automatic.Poly.list_map
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hc (Automatic.Poly.const 0))
      (Automatic.Poly.const 0)
      (poly_natSub_comp (Automatic.Poly.comp poly_pRaw hxs) hc))
    hfilt

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_eq_encBinList (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBinList ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++ suf := by
  unfold FieldData.encData encBinList
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, List.append_assoc]
  exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma encData_length_ge_p_bits (D : FieldData) : D.p.bits.length ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  rw [hsuf, List.length_append, List.length_append, encBin_length]; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma dWRaw_encData (D : FieldData) (k : ℕ) : dWRaw (D.encData ++ encNat k) = D.digitW := by
  unfold dWRaw; rw [pRaw_encData]; exact (digitW_eq_bits_length D).symm

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp; omega
  omega

lemma expBitsRaw_encData (D : FieldData) (k : ℕ) : expBitsRaw (D.encData ++ encNat k) = (D.q - 2).bits := by
  unfold expBitsRaw; rw [qRaw_encData]

lemma negFRaw_encData (D : FieldData) (k : ℕ) : negFRaw (D.encData ++ encNat k) = negFList D := by
  unfold negFRaw negFList
  rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  obtain ⟨suf, hsuf⟩ := encData_eq_encBinList D
  have hstr : D.encData ++ encNat k =
      encBinList ([D.p, D.r] ++ (List.range (D.r + 1)).map fun j => (D.f.coeff j).val) ++ (suf ++ encNat k) := by
    rw [hsuf, List.append_assoc]
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_map, List.length_range] at hj1
    simp only [List.getElem_map, List.getElem_range]
    rw [hstr]
    have hj_lt : 2 + j < ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val).length := by
      simp; omega
    have hget := parseBinFrom_tokenStarts ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val)
      (suf ++ encNat k) (2 + j) hj_lt
    have hms : ([D.p, D.r] ++ (List.range (D.r + 1)).map fun i => (D.f.coeff i).val)[2 + j] = (D.f.coeff j).val := by
      rw [List.getElem_append_right (by simp)]
      simp [show j < D.r + 1 by omega]
    rw [hms] at hget
    rw [hget]
    have hc_lt : (D.f.coeff j).val < D.p := ZMod.val_lt _
    by_cases hc0 : (D.f.coeff j).val = 0
    · simp [hc0]
    · rw [if_neg hc0, Nat.mod_eq_of_lt (by omega)]

def fuelVec (xs : List Bool) : List ℕ :=
  let a := true :: true :: xs
  let b := a.flatMap fun _ => a
  let c := b.flatMap fun _ => b
  let d := c.flatMap fun _ => c
  d.flatMap fun _ => (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64

def fuelIdx (xs : List Bool) : List ℕ := List.range (fuelVec xs).length

def fuelTake (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((fuelTake fuel n).map (fun _ => true)) ++ [false]

def pow2Fuel (fuel : List ℕ) (n : ℕ) : ℕ := ((fuelTake fuel n).map (fun _ => false)).foldl (fun acc _ => 2 * acc) 1

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

lemma flatMap_const_length {α β : Type} (xs : List α) (c : List β) :
    (xs.flatMap (fun _ => c)).length = xs.length * c.length := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma fuelVec_length (xs : List Bool) :
    (fuelVec xs).length = 262144 * (xs.length + 2) ^ 8 := by
  unfold fuelVec
  simp only [flatMap_const_length, List.length_range, List.length_cons]
  ring

lemma poly_fuelIdx : Automatic.Poly fuelIdx := by
  unfold fuelIdx fuelVec
  have hxs : Automatic.Poly (fun xs : List Bool => true :: true :: xs) :=
    poly_cons_comp (Automatic.Poly.const true) (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity)
  have ha : Automatic.Poly (fun xs : List Bool => (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hxs) hxs
  have hb : Automatic.Poly (fun xs : List Bool =>
      ((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst ha) ha
  have hc : Automatic.Poly (fun xs : List Bool =>
      (((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        (true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
        ((true :: true :: xs).flatMap fun _ => true :: true :: xs).flatMap fun _ =>
          (true :: true :: xs).flatMap fun _ => true :: true :: xs) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hb) hb
  have h64 : Automatic.Poly (fun _ : List Bool => List.range 64) := Automatic.Poly.const (List.range 64)
  have hc2 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap fun _ => List.range 64) :=
    Automatic.Poly.list_flatMap (poly_comp_fst h64) h64
  have hc3 : Automatic.Poly (fun _ : List Bool => (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64) :=
    Automatic.Poly.list_flatMap (poly_comp_fst hc2) h64
  exact poly_list_indices_comp (Automatic.Poly.list_flatMap (poly_comp_fst hc3) hc)

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel
  exact poly_append_comp (Automatic.Poly.list_map (Automatic.Poly.const true) poly_fuelTake) (Automatic.Poly.const [false])

lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel : Automatic.Poly (fun p : List ℕ × ℕ => pow2Fuel p.1 p.2) := by
  have hop : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1) :=
    poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst
  have hfold : Automatic.Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
    rcases hop with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop false 1 fun acc a => ?_⟩
    have hle : (2 * acc).bits.length ≤ acc.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have h := natBits_length_le_iff.mp (le_refl acc.bits.length); omega
    exact hle.trans (by change _ ≤ acc.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  have hf1 : Automatic.Poly (fun p : List ℕ × ℕ => (fuelTake p.1 p.2).map (fun _ => false)) :=
    Automatic.Poly.list_map (Automatic.Poly.const false) poly_fuelTake
  have h1 : Automatic.Poly (fun _ : List ℕ × ℕ => (1 : ℕ)) := Automatic.Poly.const 1
  rcases hf1 with ⟨Pf⟩; rcases h1 with ⟨P1⟩; rcases hfold with ⟨Pfold⟩
  exact ⟨((Pf.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_pow2Fuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => pow2Fuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_pow2Fuel with ⟨Pp⟩
  exact ⟨((Pf.fanout Pn).comp Pp).congr _ (fun _ => rfl)⟩

lemma poly_encRawInstrFuel : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel
  have hF : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hg1 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h12 := poly_append_comp (poly_encNatFuel_comp hF hg1) (poly_encNatFuel_comp hF hg21)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (poly_append_comp h12 (poly_encNatFuel_comp hF hg22)) h12

lemma poly_encRawLayerFuel : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel
  have hF : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hgs : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2) := Automatic.Poly.snd
  have hlen : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.length) :=
    Automatic.Poly.comp Automatic.Poly.list_length hgs
  have hmap : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.flatMap (encRawInstrFuel p.1)) :=
    Automatic.Poly.list_flatMap
      (Automatic.Poly.comp poly_encRawInstrFuel
        (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
      hgs
  exact poly_append_comp (poly_encNatFuel_comp hF hlen) hmap

lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ}
    {gs : α → List (ℕ × ℕ × ℕ)} (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hgs with ⟨Pgs⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pgs).comp Pe).congr _ (fun _ => rfl)⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) : encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel fuelTake encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by apply List.ext_getElem <;> simp
  rw [hrep]

lemma pow2Fuel_eq {F n : ℕ} (hn : n ≤ F) : pow2Fuel (List.range F) n = 2 ^ n := by
  unfold pow2Fuel fuelTake
  rw [filter_range_lt_eq hn]
  have h : ∀ acc, ((List.range n).map (fun _ => false)).foldl (fun a _ => 2 * a) acc = acc * 2 ^ n := by
    intro acc; induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), pow_succ]; ring
  simpa using h 1

def toRawInstr {n : ℕ} : Instr n → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4, encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]; rw [encNatFuel_eq hc, List.flatMap_map]; congr 1
  induction c with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g, ih (by simp at hc; omega)]

def rawCcx3 : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0), (2, 2, 0),
   (4, 0, 2), (2, 2, 0), (4, 1, 2), (1, 2, 0), (1, 2, 0), (1, 2, 0),
   (2, 2, 0), (4, 0, 2), (2, 2, 0), (0, 2, 0), (2, 1, 0), (4, 0, 1),
   (2, 0, 0), (1, 1, 0), (1, 1, 0), (1, 1, 0), (2, 1, 0), (4, 0, 1)]

def rawCcx (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  rawCcx3.map (fun g =>
    (g.1, if g.2.1 = 0 then a else if g.2.1 = 1 then b else c,
     if g.1 = 4 then (if g.2.2 = 0 then a else if g.2.2 = 1 then b else c) else 0))

lemma poly_rawCcx_pair : Automatic.Poly (fun p : ℕ × ℕ × ℕ => rawCcx p.1 p.2.1 p.2.2) := by
  unfold rawCcx
  have ha : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst
  have hb : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hc : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.1.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst)
  have hg1 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hs1 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 0)) ha
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg21 (Automatic.Poly.const 1)) hb hc)
  have hs2 := Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 0)) ha
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg22 (Automatic.Poly.const 1)) hb hc))
    (Automatic.Poly.const 0)
  exact Automatic.Poly.list_map (Automatic.Poly.pair hg1 (Automatic.Poly.pair hs1 hs2)) (Automatic.Poly.const rawCcx3)

lemma poly_rawCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => rawCcx (a x) (b x) (c x)) := by
  rcases ha with ⟨Pa⟩; rcases hb with ⟨Pb⟩; rcases hc with ⟨Pc⟩; rcases poly_rawCcx_pair with ⟨Pr⟩
  exact ⟨((Pa.fanout (Pb.fanout Pc)).comp Pr).congr _ (fun _ => rfl)⟩

def rawExpandOp (op : Op) : List (ℕ × ℕ × ℕ) :=
  if op.1 = 0 then [(3, op.2.1, 0)]
  else if op.1 = 1 then [(4, op.2.1, op.2.2.1)]
  else if op.1 = 2 then rawCcx op.2.1 op.2.2.1 op.2.2.2
  else []

def rawCompileOps (ops : List Op) : List (ℕ × ℕ × ℕ) := ops.flatMap rawExpandOp

lemma poly_rawExpandOp : Automatic.Poly rawExpandOp := by
  unfold rawExpandOp
  have h0 : Automatic.Poly (fun op : Op => op.1) := Automatic.Poly.fst
  have h1 : Automatic.Poly (fun op : Op => op.2.1) := Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have h2 : Automatic.Poly (fun op : Op => op.2.2.1) := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h3 : Automatic.Poly (fun op : Op => op.2.2.2) := Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 0))
    (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 3) (Automatic.Poly.pair h1 (Automatic.Poly.const 0))) (Automatic.Poly.const []))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 1))
      (poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 4) (Automatic.Poly.pair h1 h2)) (Automatic.Poly.const []))
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp h0 (Automatic.Poly.const 2))
        (poly_rawCcx_comp h1 h2 h3) (Automatic.Poly.const [])))

lemma poly_rawCompileOps_comp {α : Type} [Automatic.Coding α] {ops : α → List Op} (hops : Automatic.Poly ops) :
    Automatic.Poly (fun x => rawCompileOps (ops x)) := by
  have hraw : Automatic.Poly rawCompileOps :=
    Automatic.Poly.list_flatMap (Automatic.Poly.comp poly_rawExpandOp Automatic.Poly.snd) Automatic.Poly.identity
  rcases hops with ⟨Po⟩; rcases hraw with ⟨Pc⟩
  exact ⟨(Po.comp Pc).congr _ (fun _ => rfl)⟩

lemma expandOp_toRawInstr {W : ℕ} (op : Op) (hv : ValidOp W op) :
    (expandOp W op).map toRawInstr = rawExpandOp op := by
  by_cases h0 : op.1 = 0
  · have hlt : op.2.1 < W := by simpa [ValidOp, h0] using hv
    simp [expandOp, rawExpandOp, h0, hlt, toRawInstr]
  · by_cases h1 : op.1 = 1
    · rcases hv with ⟨h0', _⟩ | ⟨_, ha, hb, hne⟩ | ⟨h2', _⟩
      · exact absurd h0' h0
      · simp [expandOp, rawExpandOp, h0, h1, ha, hb, hne, toRawInstr]
      · omega
    · rcases hv with ⟨h0', _⟩ | ⟨h1', _⟩ | ⟨h2, ha, hb, hc, h12, h13, h23⟩
      · exact absurd h0' h0
      · exact absurd h1' h1
      · simp [expandOp, rawExpandOp, h0, h1, h2, ha, hb, hc, h12, h13, h23,
          mapCirc, ccx3, ccx3Mid, tdg, rawCcx, rawCcx3, wire3, toRawInstr, mapInstr]
        repeat (first | exact rfl | constructor)

lemma compileOps_toRawInstr {W : ℕ} (ops : List Op) (hv : ∀ op ∈ ops, ValidOp W op) :
    (compileOps W ops).map toRawInstr = rawCompileOps ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [compileOps, rawCompileOps, List.flatMap_cons, List.map_append]
    dsimp only [compileOps] at ih
    rw [expandOp_toRawInstr op (hv op List.mem_cons_self),
      ih (fun g hg => hv g (List.mem_cons_of_mem op hg))]
    rfl

-- Poly combinators directly on Op builders

lemma poly_rangeFuel_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => rangeFuel (fuel x) (n x)) :=
  Automatic.Poly.list_filter (f := fun x i => decide (i < n x))
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (poly_comp_fst hn)) hf

lemma poly_opX_comp {α : Type} [Automatic.Coding α] {i : α → ℕ} (hi : Automatic.Poly i) :
    Automatic.Poly (fun x => opX (i x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 0)
    (Automatic.Poly.pair hi (Automatic.Poly.pair (Automatic.Poly.const 0) (Automatic.Poly.const 0)))

lemma poly_opCnot_comp {α : Type} [Automatic.Coding α] {c t : α → ℕ} (hc : Automatic.Poly c) (ht : Automatic.Poly t) :
    Automatic.Poly (fun x => opCnot (c x) (t x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 1)
    (Automatic.Poly.pair hc (Automatic.Poly.pair ht (Automatic.Poly.const 0)))

lemma poly_opCcx_comp {α : Type} [Automatic.Coding α] {a b c : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hc : Automatic.Poly c) :
    Automatic.Poly (fun x => opCcx (a x) (b x) (c x)) :=
  Automatic.Poly.pair (Automatic.Poly.const 2) (Automatic.Poly.pair ha (Automatic.Poly.pair hb hc))

lemma poly_cnotCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => cnotCopyOps (fuel x) (src x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opCnot_comp (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opCcx_comp (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hs) Automatic.Poly.snd)
      (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_ctrlCopyInvOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl src dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (hs : Automatic.Poly src) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => ctrlCopyInvOps (fuel x) (ctrl x) (src x) (dst x) (len x)) :=
  poly_append_comp (poly_cons_comp (poly_opX_comp hc) (poly_ctrlCopyOps_comp hf hc hs hd hl))
    (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const []))

lemma poly_swapRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => swapRangeOps (fuel x) (a x) (b x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hbi)
      (poly_cons_comp (poly_opCnot_comp hbi hai)
        (poly_cons_comp (poly_opCnot_comp hai hbi) (Automatic.Poly.const []))))
    (poly_rangeFuel_comp hf hl)

lemma poly_initConstOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {dst val len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hv : Automatic.Poly val) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => initConstOps (fuel x) (dst x) (val x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (Automatic.Poly.list_filter (f := fun x i => (val x).bits[i]?.getD false)
      (Automatic.Poly.list_getD_comp false (poly_natBits_comp (poly_comp_fst hv)) Automatic.Poly.snd)
      (poly_rangeFuel_comp hf hl))

lemma poly_flipRangeOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => flipRangeOps (fuel x) (dst x) (len x)) :=
  Automatic.Poly.list_map
    (poly_opX_comp (poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd))
    (poly_rangeFuel_comp hf hl)

lemma poly_rippleAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {a b d c len : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly a) (hb : Automatic.Poly b)
    (hd : Automatic.Poly d) (hc : Automatic.Poly c) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => rippleAddOps (fuel x) (a x) (b x) (d x) (c x) (len x)) := by
  have hai : Automatic.Poly (fun p : α × ℕ => a p.1 + p.2) := poly_natAdd_comp (poly_comp_fst ha) Automatic.Poly.snd
  have hbi : Automatic.Poly (fun p : α × ℕ => b p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hb) Automatic.Poly.snd
  have hdi : Automatic.Poly (fun p : α × ℕ => d p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hd) Automatic.Poly.snd
  have hci : Automatic.Poly (fun p : α × ℕ => c p.1 + p.2) := poly_natAdd_comp (poly_comp_fst hc) Automatic.Poly.snd
  have hci1 : Automatic.Poly (fun p : α × ℕ => c p.1 + p.2 + 1) := poly_natAdd_comp hci (Automatic.Poly.const 1)
  exact Automatic.Poly.list_flatMap
    (poly_cons_comp (poly_opCnot_comp hai hdi)
      (poly_cons_comp (poly_opCnot_comp hbi hdi)
        (poly_cons_comp (poly_opCcx_comp hai hbi hci1)
          (poly_cons_comp (poly_opCcx_comp hdi hci hci1)
            (poly_cons_comp (poly_opCnot_comp hci hdi) (Automatic.Poly.const []))))))
    (poly_rangeFuel_comp hf hl)

lemma poly_modReduceOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {xDst sOff scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hx : Automatic.Poly xDst) (hs : Automatic.Poly sOff)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modReduceOps (fuel x) (xDst x) (sOff x) (scr x) (K x) (L x)) := by
  have hcomp : Automatic.Poly (fun x => modReduceComp (fuel x) (sOff x) (scr x) (K x) (L x)) :=
    poly_append_comp (poly_initConstOps_comp hf hscr hK hL)
      (poly_rippleAddOps_comp hf hs hscr (poly_natAdd_comp hscr hL) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hL)
  have hcopy : Automatic.Poly (fun x => modReduceCopy (fuel x) (xDst x) (sOff x) (scr x) (L x)) :=
    poly_append_comp
      (poly_ctrlCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (poly_natAdd_comp hscr hL) hx hL)
      (poly_ctrlCopyInvOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) hs hx hL)
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma poly_modAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modAddOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hcomp := poly_rippleAddOps_comp hf ha hb hscr (poly_natAdd_comp hscr hL) hL
  have hcopy := poly_modReduceOps_comp hf hd hscr
    (poly_natAdd_comp hscr (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) hL) (Automatic.Poly.const 1))) hK hL
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma poly_modSubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modSubOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) := by
  have hs31 : Automatic.Poly (fun x => scr x + 3 * L x + 1) :=
    poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hL)) (Automatic.Poly.const 1)
  have hs51 : Automatic.Poly (fun x => scr x + 5 * L x + 1) :=
    poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 5) hL)) (Automatic.Poly.const 1)
  have hcomp := poly_append_comp
    (poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_initConstOps_comp hf hscr hM hL)
            (poly_rippleAddOps_comp hf hscr ha (poly_natAdd_comp hscr hL) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hL)) hL))
          (poly_cnotCopyOps_comp hf hb hs31 hL))
        (poly_flipRangeOps_comp hf hs31 hL))
      (poly_cons_comp (poly_opX_comp hs51) (Automatic.Poly.const [])))
    (poly_rippleAddOps_comp hf (poly_natAdd_comp hscr hL) hs31
      (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1)) hs51 hL)
  have hred := poly_modReduceOps_comp hf hd
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 4) hL)) (Automatic.Poly.const 1))
    (poly_natAdd_comp (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 6) hL)) (Automatic.Poly.const 2)) hK hL
  exact poly_append_comp (poly_append_comp hcomp hred) (poly_listReverse_comp hcomp)

def allZeroInnerRaw (ws : List ℕ) (accStart : ℕ) : List Op :=
  if ws.length = 0 then []
  else
    ws.map opX ++ [opCnot (ws.head?.getD 0) accStart] ++
    ((List.range ws.length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart + (i - 1)) (ws[i]?.getD 0) (accStart + i))

def allZeroFlagOpsRaw (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  if ws.length = 0 then [opX flag]
  else
    let comp := allZeroInnerRaw ws accStart
    comp ++ [opCnot (accStart + (ws.length - 1)) flag] ++ comp.reverse

lemma allZeroLoop_eq_range (accStart idx : ℕ) (rest : List ℕ) :
    allZeroLoop accStart idx rest =
      (List.range rest.length).map (fun j => opCcx (accStart + idx + j) (rest[j]?.getD 0) (accStart + idx + j + 1)) := by
  induction rest generalizing idx with
  | nil => rfl
  | cons w ws ih =>
    simp only [allZeroLoop, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    rw [ih (idx + 1)]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def, Nat.succ_eq_add_one, List.getElem?_cons_succ, show accStart + (idx + 1) + j = accStart + idx + (j + 1) by omega]

lemma allZeroFlagOpsRaw_eq (ws : List ℕ) (accStart flag : ℕ) :
    allZeroFlagOpsRaw ws accStart flag = allZeroFlagOps ws accStart flag := by
  cases ws with
  | nil => simp [allZeroFlagOpsRaw, allZeroFlagOps]
  | cons w rest =>
    have hcomp : allZeroInnerRaw (w :: rest) accStart = allZeroInner (w :: rest) accStart := by
      unfold allZeroInnerRaw allZeroInner
      rw [if_neg (by simp)]
      congr 1
      have hr : (List.range (rest.length + 1)).filter (fun i => decide (1 ≤ i)) =
          (List.range rest.length).map (· + 1) := by
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [decide_eq_false (by omega : ¬ 1 ≤ 0), Bool.false_eq_true, ↓reduceIte, List.filter_map,
          Function.comp_def]
        have htr : (List.range rest.length).filter (fun i => decide (1 ≤ i + 1)) = List.range rest.length := by
          rw [List.filter_eq_self]; intro i _; simp
        rw [htr]
      rw [List.length_cons, hr, List.map_map, allZeroLoop_eq_range accStart 0 rest]
      refine List.map_congr_left fun j _ => ?_
      simp [Function.comp, Nat.add_assoc]
    simp only [allZeroFlagOpsRaw, allZeroFlagOps, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, hcomp]
    simp

lemma poly_allZeroFlagOpsRaw_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOpsRaw (ws x) (accStart x) (flag x)) := by
  have hlen : Automatic.Poly (fun x => (ws x).length) := Automatic.Poly.comp Automatic.Poly.list_length hws
  have hmapX : Automatic.Poly (fun x => (ws x).map opX) :=
    Automatic.Poly.list_map (poly_opX_comp Automatic.Poly.snd) hws
  have hhead : Automatic.Poly (fun x => (ws x).head?.getD 0) :=
    Automatic.Poly.list_head_comp 0 hws
  have hloop : Automatic.Poly (fun x => ((List.range (ws x).length).filter (fun i => decide (1 ≤ i))).map
      (fun i => opCcx (accStart x + (i - 1)) ((ws x)[i]?.getD 0) (accStart x + i))) :=
    Automatic.Poly.list_map
      (poly_opCcx_comp
        (poly_natAdd_comp (poly_comp_fst hacc) (poly_natSub_comp Automatic.Poly.snd (Automatic.Poly.const 1)))
        (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hws) Automatic.Poly.snd)
        (poly_natAdd_comp (poly_comp_fst hacc) Automatic.Poly.snd))
      (Automatic.Poly.list_filter (f := fun _ i => decide (1 ≤ i))
        (Automatic.Poly.nat_le_comp (Automatic.Poly.const 1) Automatic.Poly.snd)
        (poly_list_indices_comp hws))
  have hinner : Automatic.Poly (fun x => allZeroInnerRaw (ws x) (accStart x)) :=
    Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
      (Automatic.Poly.const [])
      (poly_append_comp (poly_append_comp hmapX (poly_cons_comp (poly_opCnot_comp hhead hacc) (Automatic.Poly.const []))) hloop)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hlen (Automatic.Poly.const 0))
    (poly_cons_comp (poly_opX_comp hflag) (Automatic.Poly.const []))
    (poly_append_comp
      (poly_append_comp hinner
        (poly_cons_comp
          (poly_opCnot_comp (poly_natAdd_comp hacc (poly_natSub_comp hlen (Automatic.Poly.const 1))) hflag)
          (Automatic.Poly.const [])))
      (poly_listReverse_comp hinner))

lemma poly_allZeroFlagOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {ws : α → List ℕ} {accStart flag : α → ℕ}
    (hws : Automatic.Poly ws) (hacc : Automatic.Poly accStart) (hflag : Automatic.Poly flag) :
    Automatic.Poly (fun x => allZeroFlagOps (ws x) (accStart x) (flag x)) := by
  rcases poly_allZeroFlagOpsRaw_comp hws hacc hflag with ⟨P⟩
  exact ⟨P.congr _ fun x => allZeroFlagOpsRaw_eq (ws x) (accStart x) (flag x)⟩

lemma poly_muxCopyOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {ctrl aOff bOff dst len : α → ℕ}
    (hf : Automatic.Poly fuel) (hc : Automatic.Poly ctrl) (ha : Automatic.Poly aOff)
    (hb : Automatic.Poly bOff) (hd : Automatic.Poly dst) (hl : Automatic.Poly len) :
    Automatic.Poly (fun x => muxCopyOps (fuel x) (ctrl x) (aOff x) (bOff x) (dst x) (len x)) :=
  poly_append_comp
    (poly_append_comp
      (poly_append_comp (poly_ctrlCopyOps_comp hf hc ha hd hl) (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const [])))
      (poly_ctrlCopyOps_comp hf hc hb hd hl))
    (poly_cons_comp (poly_opX_comp hc) (Automatic.Poly.const []))

lemma poly_modMulPOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => modMulPOps (fuel x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hf' : Automatic.Poly (fun p : α × ℕ => fuel p.1) := poly_comp_fst hf
  have ha' : Automatic.Poly (fun p : α × ℕ => aOff p.1) := poly_comp_fst ha
  have hs' : Automatic.Poly (fun p : α × ℕ => scr p.1) := poly_comp_fst hscr
  have hK' : Automatic.Poly (fun p : α × ℕ => K p.1) := poly_comp_fst hK
  have hL' : Automatic.Poly (fun p : α × ℕ => L p.1) := poly_comp_fst hL
  have hj : Automatic.Poly (fun p : α × ℕ => p.2) := Automatic.Poly.snd
  have hjL := poly_natMul_comp hj hL'
  have hj1L := poly_natMul_comp (poly_natAdd_comp hj (Automatic.Poly.const 1)) hL'
  have hacc := poly_natAdd_comp hs' hjL
  have hacc1 := poly_natAdd_comp hs' hj1L
  have hdblBase := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hL' (Automatic.Poly.const 1)) hL')
  have hdbl := poly_natAdd_comp hdblBase hjL
  have hdbl1 := poly_natAdd_comp hdblBase hj1L
  have hsum := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hL' (Automatic.Poly.const 1))) hL')) hjL
  have htmp := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hL') (Automatic.Poly.const 2)) hL')
  have hmScr := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) hL') (Automatic.Poly.const 3)) hL')
  have hstep : Automatic.Poly (fun p : α × ℕ => modMulStepOps (fuel p.1) (aOff p.1) (scr p.1) (K p.1) (L p.1) p.2) :=
    poly_append_comp
      (poly_append_comp
        (poly_append_comp
          (poly_append_comp (poly_modAddOps_comp hf' hacc hdbl hsum hmScr hK' hL')
            (poly_muxCopyOps_comp hf' (poly_natAdd_comp ha' hj) hsum hacc hacc1 hL'))
          (poly_cnotCopyOps_comp hf' hdbl htmp hL'))
        (poly_modAddOps_comp hf' hdbl htmp hdbl1 hmScr hK' hL'))
      (poly_cnotCopyOps_comp hf' hdbl htmp hL')
  have hcomp : Automatic.Poly (fun x => modMulPComp (fuel x) (aOff x) (bOff x) (scr x) (K x) (L x)) :=
    poly_append_comp
      (poly_cnotCopyOps_comp hf hb (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp hL (Automatic.Poly.const 1)) hL)) hL)
      (Automatic.Poly.list_flatMap hstep (poly_rangeFuel_comp hf hL))
  exact poly_append_comp
    (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp hL hL)) hd hL))
    (poly_listReverse_comp hcomp)

lemma poly_fqAddOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqAddOps (fuel x) (r x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modAddOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ha) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqSubOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r aOff bOff dst scr M K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hM : Automatic.Poly M) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqSubOps (fuel x) (r x) (aOff x) (bOff x) (dst x) (scr x) (M x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modSubOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ha) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hM) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqScalarMulOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {r cOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hr : Automatic.Poly r) (hc : Automatic.Poly cOff) (hb : Automatic.Poly bOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqScalarMulOps (fuel x) (r x) (cOff x) (bOff x) (dst x) (scr x) (K x) (L x)) :=
  Automatic.Poly.list_flatMap
    (poly_modMulPOps_comp (poly_comp_fst hf) (poly_comp_fst hc)
      (poly_natAdd_comp (poly_comp_fst hb) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hd) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_comp_fst hscr) (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_fqMulXOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {r xOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hr : Automatic.Poly r) (hx : Automatic.Poly xOff)
    (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqMulXOps (fuel x) (negF x) (r x) (xOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hp1 := Automatic.Poly.list_flatMap
    (f := fun x j => initConstOps (fuel x) (scr x + j * L x) ((negF x)[j]?.getD 0) (L x))
    (poly_initConstOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hnf) Automatic.Poly.snd)
      (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)
  have hp2 := poly_fqScalarMulOps_comp hf hr
    (poly_natAdd_comp hx (poly_natMul_comp (poly_natSub_comp hr (Automatic.Poly.const 1)) hL))
    hscr (poly_natAdd_comp hscr hR) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 3) hR)) hK hL
  have hp3 := poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr hR) (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hR)) hL
  have hp4 := Automatic.Poly.list_flatMap
    (f := fun x j => modAddOps (fuel x) (xOff x + j * L x) (scr x + (r x * L x) + (j + 1) * L x)
      (scr x + 2 * (r x * L x) + (j + 1) * L x) (scr x + 3 * (r x * L x)) (K x) (L x))
    (poly_modAddOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst hx) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst hscr) (poly_comp_fst hR))
        (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp (Automatic.Poly.const 2) (poly_comp_fst hR)))
        (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) (poly_comp_fst hL)))
      (poly_natAdd_comp (poly_comp_fst hscr) (poly_natMul_comp (Automatic.Poly.const 3) (poly_comp_fst hR)))
      (poly_comp_fst hK) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf (poly_natSub_comp hr (Automatic.Poly.const 1)))
  have hcomp := poly_append_comp (poly_append_comp (poly_append_comp hp1 hp2) hp3) hp4
  exact poly_append_comp
    (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (Automatic.Poly.const 2) hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_fqMulOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {r aOff bOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (hr : Automatic.Poly r) (ha : Automatic.Poly aOff)
    (hb : Automatic.Poly bOff) (hd : Automatic.Poly dst) (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqMulOps (fuel x) (negF x) (r x) (aOff x) (bOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hR' := poly_comp_fst (β := ℕ) hR
  have hs' := poly_comp_fst (β := ℕ) hscr
  have hacc := poly_natAdd_comp hs' (poly_natMul_comp Automatic.Poly.snd hR')
  have hacc1 := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hshift := poly_natAdd_comp
    (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_comp_fst hr) (Automatic.Poly.const 1)) hR'))
    (poly_natMul_comp Automatic.Poly.snd hR')
  have hterm := poly_natAdd_comp
    (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_comp_fst hr)) (Automatic.Poly.const 1)) hR'))
    (poly_natMul_comp Automatic.Poly.snd hR')
  have hsub := poly_natAdd_comp hs'
    (poly_natMul_comp (poly_natAdd_comp (poly_natMul_comp (Automatic.Poly.const 3) (poly_comp_fst hr)) (Automatic.Poly.const 1)) hR')
  have hstep := poly_append_comp
    (poly_append_comp
      (poly_fqMulXOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hacc hshift hsub (poly_comp_fst hK) (poly_comp_fst hL))
      (poly_fqScalarMulOps_comp (poly_comp_fst hf) (poly_comp_fst hr)
        (poly_natAdd_comp (poly_comp_fst ha)
          (poly_natMul_comp (poly_natSub_comp (poly_natSub_comp (poly_comp_fst hr) (Automatic.Poly.const 1)) Automatic.Poly.snd) (poly_comp_fst hL)))
        (poly_comp_fst hb) hterm hsub (poly_comp_fst hK) (poly_comp_fst hL)))
    (poly_fqAddOps_comp (poly_comp_fst hf) (poly_comp_fst hr) hshift hterm hacc1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
  have hcomp := Automatic.Poly.list_flatMap
    (f := fun x k =>
      fqMulXOps (fuel x) (negF x) (r x) (scr x + k * (r x * L x)) (scr x + (r x + 1) * (r x * L x) + k * (r x * L x))
        (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x) ++
      fqScalarMulOps (fuel x) (r x) (aOff x + (r x - 1 - k) * L x) (bOff x)
        (scr x + (2 * r x + 1) * (r x * L x) + k * (r x * L x)) (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x) ++
      fqAddOps (fuel x) (r x) (scr x + (r x + 1) * (r x * L x) + k * (r x * L x))
        (scr x + (2 * r x + 1) * (r x * L x) + k * (r x * L x)) (scr x + (k + 1) * (r x * L x))
        (scr x + (3 * r x + 1) * (r x * L x)) (K x) (L x))
    hstep (poly_rangeFuel_comp hf hr)
  exact poly_append_comp (poly_append_comp hcomp (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp hr hR)) hd hR))
    (poly_listReverse_comp hcomp)

lemma poly_fqPowOps_comp {α : Type} [Automatic.Coding α] [Inhabited α] {fuel : α → List ℕ} {negF : α → List ℕ}
    {expBits : α → List Bool} {r xOff dst scr K L : α → ℕ}
    (hf : Automatic.Poly fuel) (hnf : Automatic.Poly negF) (he : Automatic.Poly expBits)
    (hr : Automatic.Poly r) (hx : Automatic.Poly xOff) (hd : Automatic.Poly dst)
    (hscr : Automatic.Poly scr) (hK : Automatic.Poly K) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x => fqPowOps (fuel x) (negF x) (expBits x) (r x) (xOff x) (dst x) (scr x) (K x) (L x)) := by
  have hR := poly_natMul_comp hr hL
  have hE : Automatic.Poly (fun x => (expBits x).length) := Automatic.Poly.comp Automatic.Poly.list_length he
  have hR' := poly_comp_fst (β := ℕ) hR
  have hE' := poly_comp_fst (β := ℕ) hE
  have hs' := poly_comp_fst (β := ℕ) hscr
  have hsq := poly_natAdd_comp hs' (poly_natMul_comp Automatic.Poly.snd hR')
  have hsq1 := poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hres := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hE' (Automatic.Poly.const 1)) hR')) (poly_natMul_comp Automatic.Poly.snd hR')
  have hres1 := poly_natAdd_comp (poly_natAdd_comp hs' (poly_natMul_comp (poly_natAdd_comp hE' (Automatic.Poly.const 1)) hR')) (poly_natMul_comp (poly_natAdd_comp Automatic.Poly.snd (Automatic.Poly.const 1)) hR')
  have hsub := poly_natAdd_comp hs' (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) (poly_natAdd_comp hE' (Automatic.Poly.const 1))) hR')
  have hbit := Automatic.Poly.list_getD_comp false (poly_comp_fst he) Automatic.Poly.snd
  have hstep := poly_append_comp
    (poly_fqMulOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hsq hsq hsq1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
    (Automatic.Poly.ite hbit
      (poly_fqMulOps_comp (poly_comp_fst hf) (poly_comp_fst hnf) (poly_comp_fst hr) hres hsq hres1 hsub (poly_comp_fst hK) (poly_comp_fst hL))
      (poly_cnotCopyOps_comp (poly_comp_fst hf) hres hres1 hR'))
  have hcomp : Automatic.Poly (fun x => fqPowComp (fuel x) (negF x) (expBits x) (r x) (xOff x) (scr x) (K x) (L x)) := poly_append_comp
    (poly_append_comp (poly_cnotCopyOps_comp hf hx hscr hR)
      (poly_cons_comp (poly_opX_comp (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp hE (Automatic.Poly.const 1)) hR))) (Automatic.Poly.const [])))
    (Automatic.Poly.list_flatMap
      (f := fun x t =>
        fqMulOps (fuel x) (negF x) (r x) (scr x + t * (r x * L x)) (scr x + t * (r x * L x)) (scr x + (t + 1) * (r x * L x)) (scr x + 2 * ((expBits x).length + 1) * (r x * L x)) (K x) (L x) ++
        (if (expBits x)[t]?.getD false then
          fqMulOps (fuel x) (negF x) (r x) (scr x + ((expBits x).length + 1) * (r x * L x) + t * (r x * L x)) (scr x + t * (r x * L x)) (scr x + ((expBits x).length + 1) * (r x * L x) + (t + 1) * (r x * L x)) (scr x + 2 * ((expBits x).length + 1) * (r x * L x)) (K x) (L x)
         else cnotCopyOps (fuel x) (scr x + ((expBits x).length + 1) * (r x * L x) + t * (r x * L x)) (scr x + ((expBits x).length + 1) * (r x * L x) + (t + 1) * (r x * L x)) (r x * L x)))
      hstep (poly_rangeFuel_comp hf hE))
  exact poly_append_comp
    (poly_append_comp hcomp
      (poly_cnotCopyOps_comp hf (poly_natAdd_comp hscr (poly_natMul_comp (poly_natAdd_comp (poly_natAdd_comp hE (Automatic.Poly.const 1)) hE) hR)) hd hR))
    (poly_listReverse_comp hcomp)



end PolyTimeBuilders
end BranchPrinterCoreRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchOutputRegistersRL BranchPrinterCoreRL
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary Automatic
namespace BranchPrinterDataRL

-- The degree is clipped by input length on malformed descriptions.
def rVec (xs : Str) := (List.range xs.length).filter (fun i=>decide (i < rRaw xs))
def rClip (xs : Str) := (rVec xs).length

def coeffRaw (j : ℕ) (xs : Str) : List ℕ :=
  (rVec xs).map (fun i=>parseBinFrom xs ((tokenStarts xs)[rClip xs+3+j*rClip xs+i]?.getD 0))

lemma poly_rVec : Automatic.Poly rVec := by
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (poly_comp_fst poly_rRaw))
    (poly_list_indices_comp Automatic.Poly.identity)

lemma poly_rClip : Automatic.Poly rClip := by
  unfold rClip
  exact Automatic.Poly.comp Automatic.Poly.list_length poly_rVec

lemma poly_coeffRaw (j : ℕ) : Automatic.Poly (coeffRaw j) := by
  have hxs : Automatic.Poly (fun x : Str×ℕ=>x.1) := Automatic.Poly.fst
  have hi : Automatic.Poly (fun x : Str×ℕ=>x.2) := Automatic.Poly.snd
  have hr := poly_comp_fst (β:=ℕ) poly_rClip
  have hidx := poly_natAdd_comp (poly_natAdd_comp (poly_natAdd_comp hr (Automatic.Poly.const 3))
    (poly_natMul_comp (Automatic.Poly.const j) hr)) hi
  have htok := Automatic.Poly.list_getD_comp 0 (poly_comp_fst (β:=ℕ) poly_tokenStarts) hidx
  exact Automatic.Poly.list_map (poly_parseBinFrom_comp hxs htok) poly_rVec

lemma rVec_encData (D : FieldData) (k : ℕ) : rVec (D.encData++encNat k)=List.range D.r := by
  unfold rVec
  rw [rRaw_encData,BranchPrinterCoreRL.filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]

lemma rClip_encData (D : FieldData) (k : ℕ) : rClip (D.encData++encNat k)=D.r := by
  simp [rClip,rVec_encData]

def prefixTokens (D : FieldData) :=
  ([D.p,D.r]++(List.range (D.r+1)).map (fun i=>(D.f.coeff i).val)) ++
    (fieldDigits D (D.F.coeff 0)++(fieldDigits D (D.F.coeff 1)++fieldDigits D (D.F.coeff 2)))

lemma encData_prefix (D : FieldData) : ∃ suf,D.encData=encBinList (prefixTokens D)++suf := by
  unfold FieldData.encData encBinList prefixTokens fieldDigits
  have h3 : List.range 3=[0,1,2] := rfl
  simp only [h3,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.flatMap_map,List.append_assoc]
  exact ⟨_,rfl⟩

lemma prefix_get (D : FieldData) (j : ℕ) (hj : j < 3) (i : ℕ) (hi : i < D.r) :
    (prefixTokens D)[D.r+3+j*D.r+i]?=some (D.digit (D.F.coeff j) i) := by
  unfold prefixTokens
  rw [List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]
  rw [show D.r+3+j*D.r+i-(0+1+1+(D.r+1))=j*D.r+i by omega]
  interval_cases j
  · simp only [Nat.zero_mul,Nat.zero_add]
    rw [List.getElem?_append_left (by simp [fieldDigits] <;> omega)]
    simp [fieldDigits,List.getElem?_range hi]
  · simp only [Nat.one_mul]
    rw [List.getElem?_append_right (by simp [fieldDigits] <;> omega)]
    simp only [fieldDigits,List.length_map,List.length_range,show D.r+i-D.r=i by omega]
    rw [List.getElem?_append_left (by simp <;> omega)]
    simp [List.getElem?_range hi]
  · rw [List.getElem?_append_right (by simp [fieldDigits] <;> omega)]
    simp only [fieldDigits,List.length_map,List.length_range]
    rw [List.getElem?_append_right (by simp <;> omega)]
    simp [show 2*D.r+i-D.r-D.r=i by omega,List.getElem?_range hi]

lemma coeffRaw_encData (D : FieldData) (k j : ℕ) (hj : j < 3) :
    coeffRaw j (D.encData++encNat k)=fieldDigits D (D.F.coeff j) := by
  unfold coeffRaw
  rw [rVec_encData,rClip_encData]
  obtain ⟨suf,hsuf⟩ := encData_prefix D
  have hstr : D.encData++encNat k=encBinList (prefixTokens D)++(suf++encNat k) := by
    rw [hsuf,List.append_assoc]
  apply List.ext_getElem
  · simp [fieldDigits]
  · intro i hi hi'
    simp only [List.length_map,List.length_range] at hi
    simp only [fieldDigits,List.getElem_map,List.getElem_range]
    have hlen : D.r+3+j*D.r+i < (prefixTokens D).length := by
      simp [prefixTokens,fieldDigits]; nlinarith
    rw [hstr,parseBinFrom_tokenStarts _ _ _ hlen]
    have he := prefix_get D j hj i hi
    simpa only [List.getElem?_eq_getElem hlen,Option.some.injEq] using he

lemma coeff_two (D : FieldData) : D.F.coeff 2=1 := by
  rw [←D.F_deg]
  exact D.F_monic.coeff_natDegree

end BranchPrinterDataRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchOutputArithmeticRL BranchOutputComputeRL
open BranchPrinterCoreRL BranchPrinterDataRL
open OAI.MetricKMedian.Binary Automatic
namespace BranchPrinterFuelRL

def tensor (a b : List ℕ) := a.flatMap (fun _=>b)
def copies (c : ℕ) (a : List ℕ) := tensor (List.range c) a
def longer (a b : List ℕ) := if a.length ≤ b.length then b else a

lemma tensor_length (a b : List ℕ) : (tensor a b).length=a.length*b.length := flatMap_const_length a b
lemma copies_length (c : ℕ) (a : List ℕ) : (copies c a).length=c*a.length := by simp [copies,tensor_length]
lemma longer_length (a b : List ℕ) : (longer a b).length=max a.length b.length := by
  unfold longer
  split <;> simp_all [Nat.max_def]

lemma poly_tensor_comp {α : Type} [Automatic.Coding α] {a b : α→List ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x=>tensor (a x) (b x)) :=
  Automatic.Poly.list_flatMap (poly_comp_fst hb) ha

lemma poly_copies_comp {α : Type} [Automatic.Coding α] (c : ℕ) {a : α→List ℕ}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x=>copies c (a x)) :=
  poly_tensor_comp (Automatic.Poly.const (List.range c)) ha

lemma poly_longer_comp {α : Type} [Automatic.Coding α] {a b : α→List ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x=>longer (a x) (b x)) := by
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_le_comp
    (Automatic.Poly.comp Automatic.Poly.list_length ha) (Automatic.Poly.comp Automatic.Poly.list_length hb)) hb ha

def lVec (xs : Str) := ((qRaw xs*qRaw xs-1).bits).map (fun _=>0)
def eVec (xs : Str) := (expBitsRaw xs).map (fun _=>0)
def wordVec (xs : Str) := tensor (rVec xs) (lVec xs)
def loopVec (xs : Str) := rVec xs++lVec xs++wordVec xs++eVec xs
def loopFuel (xs : Str) := List.range (loopVec xs).length

lemma poly_lVec : Automatic.Poly lVec := by
  unfold lVec
  exact Automatic.Poly.list_map (Automatic.Poly.const 0)
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))
lemma poly_eVec : Automatic.Poly eVec := by
  unfold eVec
  exact Automatic.Poly.list_map (Automatic.Poly.const 0) poly_expBitsRaw
lemma poly_wordVec : Automatic.Poly wordVec := by
  unfold wordVec; exact poly_tensor_comp poly_rVec poly_lVec
lemma poly_loopVec : Automatic.Poly loopVec := by
  unfold loopVec
  exact poly_append_comp (poly_append_comp (poly_append_comp poly_rVec poly_lVec) poly_wordVec) poly_eVec
lemma poly_loopFuel : Automatic.Poly loopFuel := by
  unfold loopFuel; exact poly_list_indices_comp poly_loopVec

lemma lVec_length (xs : Str) : (lVec xs).length=labWRaw xs := by simp [lVec,labWRaw]
lemma eVec_length (xs : Str) : (eVec xs).length=(expBitsRaw xs).length := by simp [eVec]

lemma loop_ready (D : FieldData) (k : ℕ) : Ready D (loopVec (D.encData++encNat k)).length := by
  simp only [Ready,wordSize,loopVec,List.length_append,wordVec,tensor_length,rVec_encData,List.length_range,
    lVec_length,eVec_length,labWRaw_encData,expBitsRaw_encData]
  omega

-- A unary representation of the exact native workspace size.
def workspaceVec (rv lv ev : List ℕ) : List ℕ :=
  let R := tensor rv lv
  let modScr := copies 3 (tensor lv lv)++copies 8 lv++[0,0]
  let mulXScr := copies 3 R++modScr
  let mulScr := tensor (copies 3 rv++[0]) R++mulXScr
  let powScr := tensor (copies 2 (ev++[0])) R++mulScr
  let fieldScr := longer (copies 9 lv++[0,0,0]) powScr
  (lv++[0]++copies 2 R++copies 3 lv++copies 3 R++copies 21 R++[0,0,0,0,0])++fieldScr

def natWidth (r L E : ℕ) :=
  (L+1+2*(r*L)+3*L+3*(r*L)+21*(r*L)+5)+max (9*L+3) (fqPowScrW E r L)

def widthVec (xs : Str) := workspaceVec (rVec xs) (lVec xs) (eVec xs)
def widthRaw (xs : Str) := (widthVec xs).length

lemma workspace_length (rv lv ev : List ℕ) :
    (workspaceVec rv lv ev).length=natWidth rv.length lv.length ev.length := by
  simp only [workspaceVec,natWidth,tensor_length,copies_length,longer_length,List.length_append,
    List.length_cons,List.length_nil,fqPowScrW,fqMulScrW,fqMulXScrW,modMulScrW]
  congr 1 <;> congr 1 <;> ring

lemma poly_workspace_comp {α : Type} [Automatic.Coding α] {rv lv ev : α→List ℕ}
    (hr : Automatic.Poly rv) (hl : Automatic.Poly lv) (he : Automatic.Poly ev) :
    Automatic.Poly (fun x=>workspaceVec (rv x) (lv x) (ev x)) := by
  have hR := poly_tensor_comp hr hl
  have hm := poly_append_comp (poly_append_comp (poly_copies_comp 3 (poly_tensor_comp hl hl))
    (poly_copies_comp 8 hl)) (Automatic.Poly.const [0,0])
  have hmx := poly_append_comp (poly_copies_comp 3 hR) hm
  have hmul := poly_append_comp (poly_tensor_comp (poly_append_comp (poly_copies_comp 3 hr)
    (Automatic.Poly.const [0])) hR) hmx
  have hp := poly_append_comp (poly_tensor_comp (poly_copies_comp 2
    (poly_append_comp he (Automatic.Poly.const [0]))) hR) hmul
  have hfs := poly_longer_comp (poly_append_comp (poly_copies_comp 9 hl) (Automatic.Poly.const [0,0,0])) hp
  have ho := poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    (poly_append_comp (poly_append_comp hl (Automatic.Poly.const [0])) (poly_copies_comp 2 hR))
      (poly_copies_comp 3 hl)) (poly_copies_comp 3 hR)) (poly_copies_comp 21 hR))
      (Automatic.Poly.const [0,0,0,0,0])
  exact poly_append_comp ho hfs

lemma poly_widthVec : Automatic.Poly widthVec := by
  unfold widthVec; exact poly_workspace_comp poly_rVec poly_lVec poly_eVec
lemma poly_widthRaw : Automatic.Poly widthRaw := by
  unfold widthRaw; exact Automatic.Poly.comp Automatic.Poly.list_length poly_widthVec

lemma widthRaw_encData (D : FieldData) (k : ℕ) : widthRaw (D.encData++encNat k)=width D := by
  simp only [widthRaw,widthVec,workspace_length,rVec_encData,List.length_range,lVec_length,
    eVec_length,labWRaw_encData,expBitsRaw_encData]
  rfl

end BranchPrinterFuelRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchPrinterCoreRL
open OAI.MetricKMedian.Binary Automatic
namespace BranchPrinterCompileRL

-- Match the native compiler's range and distinctness checks even on malformed data.
def rawExpand (W : ℕ) (op : Op) : List (ℕ×ℕ×ℕ) :=
  if op.1=0 then
    if op.2.1 < W then [(3,op.2.1,0)] else []
  else if op.1=1 then
    if op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1≠op.2.2.1 then [(4,op.2.1,op.2.2.1)] else []
  else if op.1=2 then
    if op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧ op.2.1≠op.2.2.1 ∧
      op.2.1≠op.2.2.2 ∧ op.2.2.1≠op.2.2.2 then rawCcx op.2.1 op.2.2.1 op.2.2.2 else []
  else []

def rawCompile (W : ℕ) (ops : List Op) := ops.flatMap (rawExpand W)

lemma poly_and_comp {α : Type} [Automatic.Coding α] (P Q : α→Prop)
    [DecidablePred P] [DecidablePred Q]
    (hp : Automatic.Poly (fun x=>decide (P x))) (hq : Automatic.Poly (fun x=>decide (Q x))) :
    Automatic.Poly (fun x=>decide (P x ∧ Q x)) := by
  simpa only [Bool.decide_and] using poly_boolAnd_comp hp hq

lemma poly_ne_comp {α : Type} [Automatic.Coding α] {a b : α→ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x=>decide (a x≠b x)) := by
  simpa only [decide_not] using poly_boolNot_comp (Automatic.Poly.nat_eq_comp ha hb)

lemma poly_rawExpand_comp {α : Type} [Automatic.Coding α] {W : α→ℕ} {op : α→Op}
    (hW : Automatic.Poly W) (hop : Automatic.Poly op) :
    Automatic.Poly (fun x=>rawExpand (W x) (op x)) := by
  have ht := Automatic.Poly.comp Automatic.Poly.fst hop
  have ha := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd hop)
  have hb := Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hop))
  have hc := Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd hop))
  have hla := Automatic.Poly.nat_lt_comp ha hW
  have hlb := Automatic.Poly.nat_lt_comp hb hW
  have hlc := Automatic.Poly.nat_lt_comp hc hW
  have hnab := poly_ne_comp ha hb
  have hnac := poly_ne_comp ha hc
  have hnbc := poly_ne_comp hb hc
  have hcn := poly_and_comp _ _ hla (poly_and_comp _ _ hlb hnab)
  have hcc := poly_and_comp _ _ hla (poly_and_comp _ _ hlb (poly_and_comp _ _ hlc
    (poly_and_comp _ _ hnab (poly_and_comp _ _ hnac hnbc))))
  have hx := poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 3)
    (Automatic.Poly.pair ha (Automatic.Poly.const 0))) (Automatic.Poly.const [])
  have hcx := poly_cons_comp (Automatic.Poly.pair (Automatic.Poly.const 4)
    (Automatic.Poly.pair ha hb)) (Automatic.Poly.const [])
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 0))
    (Automatic.Poly.ite_prop hla hx (Automatic.Poly.const []))
    (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 1))
      (Automatic.Poly.ite_prop hcn hcx (Automatic.Poly.const []))
      (Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp ht (Automatic.Poly.const 2))
        (Automatic.Poly.ite_prop hcc (poly_rawCcx_comp ha hb hc) (Automatic.Poly.const []))
        (Automatic.Poly.const [])))

lemma poly_rawCompile_comp {α : Type} [Automatic.Coding α] {W : α→ℕ} {ops : α→List Op}
    (hW : Automatic.Poly W) (hops : Automatic.Poly ops) :
    Automatic.Poly (fun x=>rawCompile (W x) (ops x)) :=
  Automatic.Poly.list_flatMap (poly_rawExpand_comp (poly_comp_fst hW) Automatic.Poly.snd) hops

lemma expand_eq (W : ℕ) (op : Op) : (expandOp W op).map toRawInstr=rawExpand W op := by
  unfold expandOp rawExpand
  split_ifs <;> simp [toRawInstr,mapCirc,mapInstr,rawCcx,rawCcx3,wire3,ccx3,ccx3Mid,tdg]
  repeat (first | exact rfl | constructor)

lemma compile_eq (W : ℕ) (ops : List Op) : (compileOps W ops).map toRawInstr=rawCompile W ops := by
  simp only [compileOps,rawCompile,List.map_flatMap]
  exact congrArg (List.flatMap · ops) (funext fun op=>expand_eq W op)

end BranchPrinterCompileRL
end


section

set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchOutputArithmeticRL BranchOutputRegistersRL BranchOutputFlagsRL
open BranchOutputComputeRL BranchOutputCopyRL BranchOutputCircuitRL BranchPrinterCoreRL
open OAI.MetricKMedian.Binary Automatic
namespace BranchPrinterOpsRL

def stageRaw (fuel negF : List ℕ) (bs : List Bool) (r L p K start scr n : ℕ) : Instruction→List Op
  | .add a b=>fqAddOps fuel r (start+a*(r*L)) (start+b*(r*L)) (start+n*(r*L)) scr K L
  | .sub a b=>fqSubOps fuel r (start+a*(r*L)) (start+b*(r*L)) (start+n*(r*L)) scr p K L
  | .mul a b=>fqMulOps fuel negF r (start+a*(r*L)) (start+b*(r*L)) (start+n*(r*L)) scr K L
  | .power a=>fqPowOps fuel negF bs r (start+a*(r*L)) (start+n*(r*L)) scr K L

def execRaw (fuel negF : List ℕ) (bs : List Bool) (r L p K start scr m : ℕ) :=
  (List.range m).flatMap (fun j=>stageRaw fuel negF bs r L p K start scr (5+j) (command j))

lemma poly_stage_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel negF : α→List ℕ} {bs : α→List Bool} {r L p K start scr n : α→ℕ}
    (hf : Automatic.Poly fuel) (hneg : Automatic.Poly negF) (hbs : Automatic.Poly bs)
    (hr : Automatic.Poly r) (hL : Automatic.Poly L) (hp : Automatic.Poly p) (hK : Automatic.Poly K)
    (hst : Automatic.Poly start) (hs : Automatic.Poly scr) (hn : Automatic.Poly n) (ins : Instruction) :
    Automatic.Poly (fun x=>stageRaw (fuel x) (negF x) (bs x) (r x) (L x) (p x) (K x) (start x) (scr x) (n x) ins) := by
  have hR := poly_natMul_comp hr hL
  have hat (a : ℕ) := poly_natAdd_comp hst (poly_natMul_comp (Automatic.Poly.const a) hR)
  have hd := poly_natAdd_comp hst (poly_natMul_comp hn hR)
  cases ins with
  | add a b=>exact poly_fqAddOps_comp hf hr (hat a) (hat b) hd hs hK hL
  | sub a b=>exact poly_fqSubOps_comp hf hr (hat a) (hat b) hd hs hp hK hL
  | mul a b=>exact poly_fqMulOps_comp hf hneg hr (hat a) (hat b) hd hs hK hL
  | power a=>exact poly_fqPowOps_comp hf hneg hbs hr (hat a) hd hs hK hL

lemma poly_exec_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel negF : α→List ℕ} {bs : α→List Bool} {r L p K start scr : α→ℕ}
    (hf : Automatic.Poly fuel) (hneg : Automatic.Poly negF) (hbs : Automatic.Poly bs)
    (hr : Automatic.Poly r) (hL : Automatic.Poly L) (hp : Automatic.Poly p) (hK : Automatic.Poly K)
    (hst : Automatic.Poly start) (hs : Automatic.Poly scr) (m : ℕ) :
    Automatic.Poly (fun x=>execRaw (fuel x) (negF x) (bs x) (r x) (L x) (p x) (K x) (start x) (scr x) m) := by
  induction m with
  | zero=>exact Automatic.Poly.const []
  | succ m ih=>
    unfold execRaw
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact poly_append_comp ih (poly_stage_comp hf hneg hbs hr hL hp hK hst hs
      (Automatic.Poly.const (5+m)) (command m))

lemma stage_native (D : FieldData) (fuel : List ℕ) (start scr n : ℕ) (ins : Instruction) :
    stageRaw fuel (negFList D) (D.q-2).bits D.r D.labW D.p (2^D.labW-D.p) start scr n ins=
      stage D fuel start scr n ins := by cases ins <;> rfl

lemma exec_native (D : FieldData) (fuel : List ℕ) (start scr m : ℕ) :
    execRaw fuel (negFList D) (D.q-2).bits D.r D.labW D.p (2^D.labW-D.p) start scr m=
      execPrefix D fuel start scr m := by
  simp only [execRaw,execPrefix,stage_native]

lemma poly_writeWord_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel vals : α→List ℕ} {r off L : α→ℕ}
    (hf : Automatic.Poly fuel) (hv : Automatic.Poly vals) (hr : Automatic.Poly r)
    (ho : Automatic.Poly off) (hL : Automatic.Poly L) :
    Automatic.Poly (fun x=>writeWord (fuel x) (vals x) (r x) (off x) (L x)) := by
  exact Automatic.Poly.list_flatMap
    (poly_initConstOps_comp (poly_comp_fst hf)
      (poly_natAdd_comp (poly_comp_fst ho) (poly_natMul_comp Automatic.Poly.snd (poly_comp_fst hL)))
      (Automatic.Poly.list_getD_comp 0 (poly_comp_fst hv) Automatic.Poly.snd) (poly_comp_fst hL))
    (poly_rangeFuel_comp hf hr)

lemma poly_wordWires_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel : α→List ℕ} {off R : α→ℕ} (hf : Automatic.Poly fuel)
    (ho : Automatic.Poly off) (hR : Automatic.Poly R) :
    Automatic.Poly (fun x=>wordWires (fuel x) (off x) (R x)) :=
  Automatic.Poly.list_map (poly_natAdd_comp (poly_comp_fst ho) Automatic.Poly.snd) (poly_rangeFuel_comp hf hR)

lemma poly_testPair_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel : α→List ℕ} {a b R scr flag : α→ℕ} (hf : Automatic.Poly fuel)
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) (hR : Automatic.Poly R)
    (hs : Automatic.Poly scr) (hg : Automatic.Poly flag) :
    Automatic.Poly (fun x=>testPairOps (fuel x) (a x) (b x) (R x) (scr x) (flag x)) :=
  poly_allZeroFlagOps_comp (poly_append_comp (poly_wordWires_comp hf ha hR) (poly_wordWires_comp hf hb hR)) hs hg

lemma poly_selector_comp {α : Type} [Automatic.Coding α] {tag f : α→ℕ}
    (ht : Automatic.Poly tag) (hf : Automatic.Poly f) :
    Automatic.Poly (fun x=>selectorOps (tag x) (f x)) := by
  have h1 := poly_natAdd_comp hf (Automatic.Poly.const 1)
  have h2 := poly_natAdd_comp hf (Automatic.Poly.const 2)
  have h3 := poly_natAdd_comp hf (Automatic.Poly.const 3)
  have h4 := poly_natAdd_comp hf (Automatic.Poly.const 4)
  exact poly_cons_comp (poly_opCnot_comp hf h2)
    (poly_cons_comp (poly_opCnot_comp h1 h2)
    (poly_cons_comp (poly_opCcx_comp hf h1 h2)
    (poly_cons_comp (poly_opX_comp h2)
    (poly_cons_comp (poly_opCcx_comp ht h2 h4)
    (poly_cons_comp (poly_opX_comp ht)
    (poly_cons_comp (poly_opCcx_comp ht h2 h3)
    (poly_cons_comp (poly_opX_comp ht)
    (poly_cons_comp (poly_opX_comp h2) (Automatic.Poly.const [])))))))))

def programRaw (fuel negF : List ℕ) (bs : List Bool) (c0 c1 c2 : List ℕ) (r L p K : ℕ) :=
  let R := r*L
  let I := L+1+2*R
  let C := I+3*L+3*R
  let f := C+21*R
  let scr := f+5
  let init := cnotCopyOps fuel (L+1) (C+0*R) R ++
    cnotCopyOps fuel (L+1+R) (C+1*R) R ++
    writeWord fuel c2 r (C+2*R) L ++writeWord fuel c1 r (C+3*R) L ++writeWord fuel c0 r (C+4*R) L
  let flags := testPairOps fuel (C+20*R) (C+1*R) R scr f ++
    testPairOps fuel (C+5*R) (C+1*R) R scr (f+1) ++selectorOps L f
  let comp := init++execRaw fuel negF bs r L p K C scr 16++flags
  let so := I+2*L
  let theta := so+R
  let n0 := theta+L
  let n1 := n0+R
  let copy := cnotCopyOps fuel 0 I L++cnotCopyOps fuel 0 theta L++
    muxCopyOps fuel (f+3) (C+14*R) (C+2*R) so R++
    muxCopyOps fuel (f+4) (C+18*R) (C+2*R) n0 R++
    ctrlCopyOps fuel (f+4) (C+19*R) n1 R
  comp++copy++comp.reverse

lemma poly_program_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel negF c0 c1 c2 : α→List ℕ} {bs : α→List Bool} {r L p K : α→ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly negF) (he : Automatic.Poly bs)
    (h0 : Automatic.Poly c0) (h1 : Automatic.Poly c1) (h2 : Automatic.Poly c2)
    (hr : Automatic.Poly r) (hL : Automatic.Poly L) (hp : Automatic.Poly p) (hK : Automatic.Poly K) :
    Automatic.Poly (fun x=>programRaw (fuel x) (negF x) (bs x) (c0 x) (c1 x) (c2 x) (r x) (L x) (p x) (K x)) := by
  have hR := poly_natMul_comp hr hL
  have hI := poly_natAdd_comp (poly_natAdd_comp hL (Automatic.Poly.const 1)) (poly_natMul_comp (Automatic.Poly.const 2) hR)
  have hC := poly_natAdd_comp (poly_natAdd_comp hI (poly_natMul_comp (Automatic.Poly.const 3) hL))
    (poly_natMul_comp (Automatic.Poly.const 3) hR)
  have hF := poly_natAdd_comp hC (poly_natMul_comp (Automatic.Poly.const 21) hR)
  have hS := poly_natAdd_comp hF (Automatic.Poly.const 5)
  have hat (i : ℕ) := poly_natAdd_comp hC (poly_natMul_comp (Automatic.Poly.const i) hR)
  have hai := poly_natAdd_comp hL (Automatic.Poly.const 1)
  have hbi := poly_natAdd_comp hai hR
  have hinit := poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    (poly_cnotCopyOps_comp hf hai (hat 0) hR) (poly_cnotCopyOps_comp hf hbi (hat 1) hR))
    (poly_writeWord_comp hf h2 hr (hat 2) hL)) (poly_writeWord_comp hf h1 hr (hat 3) hL))
    (poly_writeWord_comp hf h0 hr (hat 4) hL)
  have hflags := poly_append_comp (poly_append_comp (poly_testPair_comp hf (hat 20) (hat 1) hR hS hF)
    (poly_testPair_comp hf (hat 5) (hat 1) hR hS (poly_natAdd_comp hF (Automatic.Poly.const 1))))
    (poly_selector_comp hL hF)
  have hcomp := poly_append_comp (poly_append_comp hinit (poly_exec_comp hf hn he hr hL hp hK hC hS 16)) hflags
  have hso := poly_natAdd_comp hI (poly_natMul_comp (Automatic.Poly.const 2) hL)
  have hto := poly_natAdd_comp hso hR
  have hn0 := poly_natAdd_comp hto hL
  have hn1 := poly_natAdd_comp hn0 hR
  have hcopy := poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    (poly_cnotCopyOps_comp hf (Automatic.Poly.const 0) hI hL)
    (poly_cnotCopyOps_comp hf (Automatic.Poly.const 0) hto hL))
    (poly_muxCopyOps_comp hf (poly_natAdd_comp hF (Automatic.Poly.const 3)) (hat 14) (hat 2) hso hR))
    (poly_muxCopyOps_comp hf (poly_natAdd_comp hF (Automatic.Poly.const 4)) (hat 18) (hat 2) hn0 hR))
    (poly_ctrlCopyOps_comp hf (poly_natAdd_comp hF (Automatic.Poly.const 4)) (hat 19) hn1 hR)
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma program_native (D : FieldData) (fuel : List ℕ) :
    programRaw fuel (negFList D) (D.q-2).bits (fieldDigits D (D.F.coeff 0))
      (fieldDigits D (D.F.coeff 1)) (fieldDigits D 1) D.r D.labW D.p (2^D.labW-D.p)=ops D fuel := by
  simp only [programRaw,ops,computeOps,initOps,flagsOps,copyOps,exec_native]
  rfl

end BranchPrinterOpsRL
end


section
set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchOutputArithmeticRL BranchPrinterCoreRL BranchPrinterDataRL BranchPrinterFuelRL
open OAI.MetricKMedian.Binary Automatic
namespace RatioEraseSerializeRL
def serVec (wv : List ℕ) (gs : List (ℕ×ℕ×ℕ)) := [0,0,0,0]++wv++gs.map (fun _=>0)
def serFuel (wv : List ℕ) (gs : List (ℕ×ℕ×ℕ)) := List.range (serVec wv gs).length

def serialize (wv : List ℕ) (gs : List (ℕ×ℕ×ℕ)) :=
  encNatFuel (serFuel wv gs) wv.length++encRawLayerFuel (serFuel wv gs) gs

lemma poly_serVec_comp {α : Type} [Automatic.Coding α]
    {wv : α→List ℕ} {gs : α→List (ℕ×ℕ×ℕ)} (hw : Automatic.Poly wv) (hg : Automatic.Poly gs) :
    Automatic.Poly (fun x=>serVec (wv x) (gs x)) :=
  poly_append_comp (poly_append_comp (Automatic.Poly.const [0,0,0,0]) hw)
    (Automatic.Poly.list_map (Automatic.Poly.const 0) hg)
lemma poly_serFuel_comp {α : Type} [Automatic.Coding α]
    {wv : α→List ℕ} {gs : α→List (ℕ×ℕ×ℕ)} (hw : Automatic.Poly wv) (hg : Automatic.Poly gs) :
    Automatic.Poly (fun x=>serFuel (wv x) (gs x)) :=
  poly_list_indices_comp (poly_serVec_comp hw hg)
lemma poly_serialize_comp {α : Type} [Automatic.Coding α]
    {wv : α→List ℕ} {gs : α→List (ℕ×ℕ×ℕ)} (hw : Automatic.Poly wv) (hg : Automatic.Poly gs) :
    Automatic.Poly (fun x=>serialize (wv x) (gs x)) :=
  poly_append_comp (poly_encNatFuel_comp (poly_serFuel_comp hw hg) (Automatic.Poly.comp Automatic.Poly.list_length hw))
    (poly_encRawLayerFuel_comp (poly_serFuel_comp hw hg) hg)

lemma serialize_eq {W : ℕ} (wv : List ℕ) (C : List (Instr W)) (hw : wv.length=W) :
    serialize wv (C.map toRawInstr)=encNat W++encLayer C := by
  have hlen : (serVec wv (C.map toRawInstr)).length=4+W+C.length := by
    simp [serVec,hw] <;> omega
  have h4 : 4 ≤ (serVec wv (C.map toRawInstr)).length := by omega
  have hW : W ≤ (serVec wv (C.map toRawInstr)).length := by omega
  have hC : C.length ≤ (serVec wv (C.map toRawInstr)).length := by omega
  simp only [serialize,serFuel,hw,encNatFuel_eq hW,encRawLayerFuel_eq h4 hW C hC]


def kRaw (xs : Str) := pow2Fuel (loopFuel xs) (labWRaw xs)-pRaw xs
lemma poly_kRaw : Automatic.Poly kRaw := by
  unfold kRaw
  exact poly_natSub_comp (poly_pow2Fuel_comp poly_loopFuel poly_labWRaw) poly_pRaw

lemma kRaw_encData (D : FieldData) (k : ℕ) : kRaw (D.encData++encNat k)=2^D.labW-D.p := by
  have hn := loop_ready D k
  have hL : D.labW≤(loopVec (D.encData++encNat k)).length := by dsimp [Ready] at hn; omega
  unfold kRaw loopFuel
  rw [labWRaw_encData,pRaw_encData,pow2Fuel_eq hL]

end RatioEraseSerializeRL
end


section
set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL (Op cnotCopyOps ctrlCopyInvOps negFList fqPowScrW fqMulScrW fqMulXScrW modMulScrW)
open BranchOutputArithmeticRL BranchOutputRegistersRL BranchOutputFlagsRL
open BranchPrinterCoreRL BranchPrinterDataRL BranchPrinterFuelRL BranchPrinterOpsRL BranchPrinterCompileRL
open RatioEraseCircuitRL
open OAI.MetricKMedian.Binary Automatic
namespace RatioErasePrinterRL

def execRaw (fuel negF : List ℕ) (bs : List Bool) (r L p K start scr m : ℕ) :=
  (List.range m).flatMap (fun j=>stageRaw fuel negF bs r L p K start scr (5+j) (cmd j))

lemma poly_exec_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel negF : α→List ℕ} {bs : α→List Bool} {r L p K start scr : α→ℕ}
    (hf : Automatic.Poly fuel) (hneg : Automatic.Poly negF) (hbs : Automatic.Poly bs)
    (hr : Automatic.Poly r) (hL : Automatic.Poly L) (hp : Automatic.Poly p) (hK : Automatic.Poly K)
    (hst : Automatic.Poly start) (hs : Automatic.Poly scr) (m : ℕ) :
    Automatic.Poly (fun x=>execRaw (fuel x) (negF x) (bs x) (r x) (L x) (p x) (K x) (start x) (scr x) m) := by
  induction m with
  | zero=>exact Automatic.Poly.const []
  | succ m ih=>
    unfold execRaw
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact poly_append_comp ih (poly_stage_comp hf hneg hbs hr hL hp hK hst hs
      (Automatic.Poly.const (5+m)) (cmd m))


lemma exec_native (D : FieldData) (fuel : List ℕ) (start scr m : ℕ) :
    execRaw fuel (negFList D) (D.q-2).bits D.r D.labW D.p (2^D.labW-D.p) start scr m=
      exec D fuel start scr m := by
  simp only [execRaw,exec,stage_native]

def programRaw (fuel negF : List ℕ) (bs : List Bool) (c0 c1 c2 : List ℕ) (r L p K : ℕ) :=
  let R := r*L
  let I := 1+2*R
  let C := I+(r+1)*L
  let f := C+25*R
  let scr := f+1
  let init := cnotCopyOps fuel 1 (C+0*R) R ++
    cnotCopyOps fuel (1+R) (C+1*R) R ++
    writeWord fuel c2 r (C+2*R) L ++writeWord fuel c1 r (C+3*R) L ++writeWord fuel c0 r (C+4*R) L
  let flags := testPairOps fuel (C+20*R) (C+1*R) R scr f
  let comp := init++execRaw fuel negF bs r L p K C scr 20++flags
  let cp := ctrlCopyInvOps fuel f (C+24*R) (I+L) R
  comp++cp++comp.reverse

lemma poly_program_comp {α : Type} [Automatic.Coding α] [Inhabited α]
    {fuel negF c0 c1 c2 : α→List ℕ} {bs : α→List Bool} {r L p K : α→ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly negF) (he : Automatic.Poly bs)
    (h0 : Automatic.Poly c0) (h1 : Automatic.Poly c1) (h2 : Automatic.Poly c2)
    (hr : Automatic.Poly r) (hL : Automatic.Poly L) (hp : Automatic.Poly p) (hK : Automatic.Poly K) :
    Automatic.Poly (fun x=>programRaw (fuel x) (negF x) (bs x) (c0 x) (c1 x) (c2 x) (r x) (L x) (p x) (K x)) := by
  have hR := poly_natMul_comp hr hL
  have hI := poly_natAdd_comp (Automatic.Poly.const 1) (poly_natMul_comp (Automatic.Poly.const 2) hR)
  have hC := poly_natAdd_comp hI (poly_natMul_comp (poly_natAdd_comp hr (Automatic.Poly.const 1)) hL)
  have hF := poly_natAdd_comp hC (poly_natMul_comp (Automatic.Poly.const 25) hR)
  have hS := poly_natAdd_comp hF (Automatic.Poly.const 1)
  have hat (i : ℕ) := poly_natAdd_comp hC (poly_natMul_comp (Automatic.Poly.const i) hR)
  have hinit := poly_append_comp (poly_append_comp (poly_append_comp (poly_append_comp
    (poly_cnotCopyOps_comp hf (Automatic.Poly.const 1) (hat 0) hR)
    (poly_cnotCopyOps_comp hf (poly_natAdd_comp (Automatic.Poly.const 1) hR) (hat 1) hR))
    (poly_writeWord_comp hf h2 hr (hat 2) hL)) (poly_writeWord_comp hf h1 hr (hat 3) hL))
    (poly_writeWord_comp hf h0 hr (hat 4) hL)
  have hflags := poly_testPair_comp hf (hat 20) (hat 1) hR hS hF
  have hcomp := poly_append_comp (poly_append_comp hinit (poly_exec_comp hf hn he hr hL hp hK hC hS 20)) hflags
  have hcopy := poly_ctrlCopyInvOps_comp hf hF (hat 24) (poly_natAdd_comp hI hL) hR
  exact poly_append_comp (poly_append_comp hcomp hcopy) (poly_listReverse_comp hcomp)

lemma program_native (D : FieldData) (fuel : List ℕ) :
    programRaw fuel (negFList D) (D.q-2).bits (fieldDigits D (D.F.coeff 0))
      (fieldDigits D (D.F.coeff 1)) (fieldDigits D 1) D.r D.labW D.p (2^D.labW-D.p)=ops D fuel := by
  simp only [programRaw,ops,compute,initOps,copy,exec_native]
  rfl

def workspaceVec (rv lv ev : List ℕ) : List ℕ :=
  let R := tensor rv lv
  let modScr := copies 3 (tensor lv lv)++copies 8 lv++[0,0]
  let mulXScr := copies 3 R++modScr
  let mulScr := tensor (copies 3 rv++[0]) R++mulXScr
  let powScr := tensor (copies 2 (ev++[0])) R++mulScr
  let fieldScr := longer (copies 9 lv++[0,0,0]) powScr
  [0,0]++copies 28 R++lv++fieldScr

def natWidth (r L E : ℕ) :=
  2+28*(r*L)+L+max (9*L+3) (fqPowScrW E r L)

def widthVec (xs : Str) := workspaceVec (rVec xs) (lVec xs) (eVec xs)
def widthRaw (xs : Str) := (widthVec xs).length

lemma workspace_length (rv lv ev : List ℕ) :
    (workspaceVec rv lv ev).length=natWidth rv.length lv.length ev.length := by
  simp only [workspaceVec,natWidth,tensor_length,copies_length,longer_length,List.length_append,
    List.length_cons,List.length_nil,fqPowScrW,fqMulScrW,fqMulXScrW,modMulScrW]
  congr 1 <;> congr 1 <;> ring

lemma poly_workspace_comp {α : Type} [Automatic.Coding α] {rv lv ev : α→List ℕ}
    (hr : Automatic.Poly rv) (hl : Automatic.Poly lv) (he : Automatic.Poly ev) :
    Automatic.Poly (fun x=>workspaceVec (rv x) (lv x) (ev x)) := by
  have hR := poly_tensor_comp hr hl
  have hm := poly_append_comp (poly_append_comp (poly_copies_comp 3 (poly_tensor_comp hl hl))
    (poly_copies_comp 8 hl)) (Automatic.Poly.const [0,0])
  have hmx := poly_append_comp (poly_copies_comp 3 hR) hm
  have hmul := poly_append_comp (poly_tensor_comp (poly_append_comp (poly_copies_comp 3 hr)
    (Automatic.Poly.const [0])) hR) hmx
  have hp := poly_append_comp (poly_tensor_comp (poly_copies_comp 2
    (poly_append_comp he (Automatic.Poly.const [0]))) hR) hmul
  have hfs := poly_longer_comp (poly_append_comp (poly_copies_comp 9 hl) (Automatic.Poly.const [0,0,0])) hp
  exact poly_append_comp (poly_append_comp (poly_append_comp (Automatic.Poly.const [0,0])
    (poly_copies_comp 28 hR)) hl) hfs

lemma poly_widthVec : Automatic.Poly widthVec := by
  unfold widthVec; exact poly_workspace_comp poly_rVec poly_lVec poly_eVec
lemma poly_widthRaw : Automatic.Poly widthRaw := by
  unfold widthRaw; exact Automatic.Poly.comp Automatic.Poly.list_length poly_widthVec

lemma widthRaw_encData (D : FieldData) (k : ℕ) : widthRaw (D.encData++encNat k)=width D := by
  simp only [widthRaw,widthVec,workspace_length,rVec_encData,List.length_range,lVec_length,
    eVec_length,labWRaw_encData,expBitsRaw_encData]
  dsimp [natWidth,width,scratch,flag,cache,outW,inW,wordSize]
  congr 1 <;> ring

def opsRaw (xs : Str) := programRaw (loopFuel xs) (negFRaw xs) (expBitsRaw xs)
  (coeffRaw 0 xs) (coeffRaw 1 xs) (coeffRaw 2 xs) (rClip xs) (labWRaw xs) (pRaw xs) (RatioEraseSerializeRL.kRaw xs)

def gatesRaw (xs : Str) := rawCompile (widthRaw xs) (opsRaw xs)

def build (xs : Str) := RatioEraseSerializeRL.serialize (widthVec xs) (gatesRaw xs)

lemma poly_opsRaw : Automatic.Poly opsRaw := by
  unfold opsRaw
  exact poly_program_comp poly_loopFuel poly_negFRaw poly_expBitsRaw
    (poly_coeffRaw 0) (poly_coeffRaw 1) (poly_coeffRaw 2) poly_rClip poly_labWRaw poly_pRaw RatioEraseSerializeRL.poly_kRaw
lemma poly_gatesRaw : Automatic.Poly gatesRaw := by
  unfold gatesRaw; exact poly_rawCompile_comp poly_widthRaw poly_opsRaw
lemma poly_build : Automatic.Poly build := by
  unfold build; exact RatioEraseSerializeRL.poly_serialize_comp poly_widthVec poly_gatesRaw

lemma opsRaw_encData (D : FieldData) (k : ℕ) :
    opsRaw (D.encData++encNat k)=ops D (loopFuel (D.encData++encNat k)) := by
  unfold opsRaw
  rw [negFRaw_encData,expBitsRaw_encData,coeffRaw_encData D k 0 (by decide),
    coeffRaw_encData D k 1 (by decide),coeffRaw_encData D k 2 (by decide),coeff_two,
    rClip_encData,labWRaw_encData,pRaw_encData,RatioEraseSerializeRL.kRaw_encData]
  exact program_native D _

lemma gatesRaw_encData (D : FieldData) (k : ℕ) :
    gatesRaw (D.encData++encNat k)=
      (circuit D (loopVec (D.encData++encNat k)).length).map toRawInstr := by
  rw [gatesRaw,widthRaw_encData,opsRaw_encData]
  exact (compile_eq _ _).symm

lemma build_encData (D : FieldData) (k : ℕ) :
    build (D.encData++encNat k)=encNat (width D)++
      encLayer (circuit D (loopVec (D.encData++encNat k)).length) := by
  unfold build
  rw [gatesRaw_encData]
  exact RatioEraseSerializeRL.serialize_eq _ _ (widthRaw_encData D k)

end RatioErasePrinterRL
end


section
set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.BranchOutputProgram BaseFieldProgramCoreRL BranchOutputArithmeticRL
open BranchOutputRegistersRL BranchOutputFlagsRL RatioEraseCircuitRL
namespace RatioEraseBoundsRL

def weight (D : FieldData) := ((D.q-2).bits.length+1)*D.r*D.r*D.labW*D.labW

lemma weight_bounds (D : FieldData) : 1 ≤ weight D ∧ wordSize D ≤ weight D ∧ D.labW ≤ wordSize D ∧
    D.r*D.r*D.labW*D.labW ≤ weight D := by
  have hr := D.hr
  have hw := labW_pos D
  have hL : D.labW ≤ D.labW*D.labW := Nat.le_mul_of_pos_right _ hw
  have hR : D.r ≤ D.r*D.r := Nat.le_mul_of_pos_right _ hr
  have hb : wordSize D ≤ D.r*D.r*D.labW*D.labW := by
    calc wordSize D=D.r*D.labW := rfl
      _ ≤ (D.r*D.r)*(D.labW*D.labW) := Nat.mul_le_mul hR hL
      _ = _ := by ring
  have ht : D.r*D.r*D.labW*D.labW ≤ weight D := by
    have := Nat.le_mul_of_pos_left (D.r*D.r*D.labW*D.labW) (by omega : 0 < (D.q-2).bits.length+1)
    simpa [weight,Nat.mul_assoc] using this
  have hlr : D.labW ≤ wordSize D := Nat.le_mul_of_pos_left _ hr
  exact ⟨le_trans hw (le_trans hlr (le_trans hb ht)),le_trans hb ht,hlr,ht⟩

lemma flat_length_bound {α β : Type} (l : List α) (f : α→List β) (C : ℕ)
    (h : ∀ a∈l,(f a).length ≤ C) : (l.flatMap f).length ≤ l.length*C := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun b hb=>h b (List.mem_cons_of_mem a hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

lemma stage_length (D : FieldData) {N start scr n : ℕ} (hN : Ready D N) (ins : Instruction) :
    (stage D (List.range N) start scr n ins).length ≤ 3810*weight D := by
  obtain ⟨hw1,hR,hLR,hbase⟩ := weight_bounds D
  have hr := D.hr
  have hL := labW_pos D
  cases ins with
  | add a b =>
    have h := fqAddOps_length_le (aOff:=wordAt D start a) (bOff:=wordAt D start b)
      (dst:=wordAt D start n) (scr:=scr) (K:=2^D.labW-D.p) (ready_small D hN)
    have hb : D.r ≤ wordSize D := by dsimp [wordSize]; exact Nat.le_mul_of_pos_right _ hL
    have he : D.r*(25*D.labW+2)=25*wordSize D+2*D.r := by dsimp [wordSize]; ring
    change _ ≤ _ at h
    dsimp only [stage]
    omega
  | sub a b =>
    have h := fqSubOps_length_le (aOff:=wordAt D start a) (bOff:=wordAt D start b)
      (dst:=wordAt D start n) (scr:=scr) (M:=D.p) (K:=2^D.labW-D.p) (ready_small D hN)
    have hb : D.r ≤ wordSize D := by dsimp [wordSize]; exact Nat.le_mul_of_pos_right _ hL
    have he : D.r*(41*D.labW+4)=41*wordSize D+4*D.r := by dsimp [wordSize]; ring
    dsimp only [stage]
    omega
  | mul a b =>
    have h := fqMulOps_length_le (negFList D) (aOff:=wordAt D start a) (bOff:=wordAt D start b)
      (dst:=wordAt D start n) (scr:=scr) (K:=2^D.labW-D.p) (ready_mul D hN) hL hr
    have he : 950*D.r*D.r*D.labW*D.labW=950*(D.r*D.r*D.labW*D.labW) := by ring
    dsimp only [stage]; omega
  | power a =>
    simpa [stage,weight,Nat.mul_assoc] using fqPowOps_length_le (negFList D) (D.q-2).bits
      (xOff:=wordAt D start a) (dst:=wordAt D start n) (scr:=scr) (K:=2^D.labW-D.p) hN hL hr

lemma write_length (D : FieldData) {N off : ℕ} (vals : List ℕ) (hN : Ready D N) :
    (writeWord (List.range N) vals D.r off D.labW).length ≤ wordSize D := by
  have hs := ready_small D hN
  have hr : D.r ≤ N := by omega
  have hL : D.labW ≤ N := by omega
  dsimp only [writeWord]
  rw [rangeFuel_eq_range hr]
  apply le_trans (flat_length_bound _ _ D.labW _)
  · simp [wordSize]
  · intro j hj
    simp only [initConstOps,rangeFuel_eq_range hL,List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)


lemma circuit_length (D : FieldData) {N : ℕ} (hN : Ready D N) :
    (circuit D N).length ≤ 4000000*weight D := by
  obtain ⟨hw1,hR,hLR,hbase⟩ := weight_bounds D
  have hRN : wordSize D ≤ N := by dsimp [Ready] at hN; omega
  have hinit : (initOps D (List.range N) 1 (1+wordSize D) (cache D)).length ≤ 5*wordSize D := by
    have h2 := write_length D (fieldDigits D 1) (off:=wordAt D (cache D) 2) hN
    have h3 := write_length D (fieldDigits D (D.F.coeff 1)) (off:=wordAt D (cache D) 3) hN
    have h4 := write_length D (fieldDigits D (D.F.coeff 0)) (off:=wordAt D (cache D) 4) hN
    simp only [initOps,List.length_append,cnotCopyOps,rangeFuel_eq_range hRN,List.length_map,List.length_range]
    omega
  have hex : (exec D (List.range N) (cache D) (scratch D) 20).length ≤ 76200*weight D := by
    have hh := flat_length_bound (List.range 20) (fun j=>stage D (List.range N) (cache D) (scratch D) (5+j) (cmd j))
      (3810*weight D) (fun j _=>stage_length D hN (cmd j))
    simpa [exec,←Nat.mul_assoc] using hh
  have htest := allZeroFlagOps_length
    (pairWires (List.range N) (wordAt D (cache D) 20) (wordAt D (cache D) 1) (wordSize D)) (scratch D) (flag D)
  rw [pairWires_length hRN] at htest
  have hcomp : (compute D (List.range N)).length ≤ 76200*weight D+13*wordSize D+1 := by
    simp only [compute,List.length_append,testPairOps]; omega
  have hcopy : (copy D (List.range N)).length=wordSize D+2 := by
    simp [copy,ctrlCopyInvOps,ctrlCopyOps,rangeFuel_eq_range hRN]
  have hops : (ops D (List.range N)).length ≤ 152431*weight D := by
    simp only [ops,List.length_append,List.length_reverse]; omega
  have h := compileOps_length_le (width D) (ops D (List.range N))
  change (circuit D N).length ≤ 24*(ops D (List.range N)).length at h
  omega

lemma size_bound (D : FieldData) (k : ℕ) {N : ℕ}
    (hc : (circuit D N).length ≤ 4000000 * (((D.q-2).bits.length+1)*D.r*D.r*D.labW*D.labW)) :
    (circuit D N).length ≤ 32*(Nat.log 2 D.q+k+2)^32 := by
  set B := Nat.log 2 D.q+k+2
  have hB : 2 ≤ B := by omega
  have hrB : D.r ≤ B := by
    have hp2 : 2 ≤ D.p := D.hp.two_le
    have hpow : 2^D.r ≤ D.q := Nat.pow_le_pow_left hp2 D.r
    have hq0 : D.q≠0 := by have := D.one_lt_q; omega
    have hrlog : D.r ≤ Nat.log 2 D.q := by
      rw [←Nat.log2_eq_log_two]
      exact (Nat.le_log2 hq0).mpr hpow
    omega
  have hLB : D.labW ≤ 2*B := by
    have hq := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.q
    have hq2 : D.q^2 < 2^(2*Nat.log 2 D.q+2) := by
      calc D.q^2=D.q*D.q := sq D.q
        _ < 2^(Nat.log 2 D.q+1)*2^(Nat.log 2 D.q+1) := Nat.mul_lt_mul_of_lt_of_lt hq hq
        _ = _ := by rw [←Nat.pow_add]; ring_nf
    have hclog : D.labW ≤ 2*Nat.log 2 D.q+2 := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt hq2)
    omega
  have hE : (D.q-2).bits.length ≤ D.labW := by
    rw [BranchPrinterCoreRL.natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q^2)
    change D.q^2 ≤ 2^D.labW at hp
    have hq := D.one_lt_q
    have hq2 : D.q ≤ D.q^2 := Nat.le_self_pow (by decide) D.q
    omega
  have hE1 : (D.q-2).bits.length+1 ≤ 3*B := by omega
  have hr2 : D.r*D.r ≤ B^2 := by
    calc D.r*D.r ≤ B*B := Nat.mul_le_mul hrB hrB
      _ = _ := by ring
  have hL2 : D.labW*D.labW ≤ 4*B^2 := by
    calc D.labW*D.labW ≤ (2*B)*(2*B) := Nat.mul_le_mul hLB hLB
      _ = _ := by ring
  have hprod : ((D.q-2).bits.length+1)*D.r*D.r*D.labW*D.labW ≤ 12*B^5 := by
    calc ((D.q-2).bits.length+1)*D.r*D.r*D.labW*D.labW
        = ((D.q-2).bits.length+1)*(D.r*D.r)*(D.labW*D.labW) := by ring
      _ ≤ (3*B)*(B^2)*(4*B^2) := Nat.mul_le_mul (Nat.mul_le_mul hE1 hr2) hL2
      _ = _ := by ring
  have h32 : 48000000 ≤ 32*B^27 := by
    have hp : 2^27 ≤ B^27 := Nat.pow_le_pow_left hB 27
    norm_num at hp
    omega
  calc (circuit D N).length ≤ 4000000*(12*B^5) := le_trans hc (Nat.mul_le_mul_left _ hprod)
    _ = 48000000*B^5 := by ring
    _ ≤ (32*B^27)*B^5 := Nat.mul_le_mul_right _ h32
    _ = 32*B^32 := by rw [Nat.mul_assoc,←pow_add]

end RatioEraseBoundsRL
end


section
set_option maxHeartbeats 600000
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open BaseFieldProgramCoreRL BranchOutputArithmeticRL BranchPrinterCoreRL BranchPrinterFuelRL
open RatioEraseCircuitRL RatioEraseNativeRL RatioEraseBoundsRL RatioErasePrinterRL
namespace RatioEraseFinalRL
lemma perm_id {X : Type} [Fintype X] [DecidableEq X] : permMat (id : X→X)=(1 : Matrix X X ℂ) := by
  ext y x
  simp [permMat,Matrix.one_apply]
end RatioEraseFinalRL
open RatioEraseFinalRL

theorem solution :
  UniformlyImplementsOn (fun D => 2 < D.q)
    (fun D (p : RatioParam D) => ratioParamCode D p.val)
    (fun D (p : RatioParam D) => boolAppCode (fq2Code D) p.val.1)
    (fun _ => 1) := by
  let N := fun (D : FieldData) (k : ℕ)=>(loopVec (D.encData++encNat k)).length
  refine ⟨fun D _=>width D,fun D k=>circuit D (N D k),build,32,BranchPrinterCoreRL.polyTime_of_automatic_str poly_build,?_,?_,?_⟩
  · intro D _ k
    exact build_encData D k
  · intro D _ k
    exact size_bound D k (circuit_length D (loop_ready D k))
  · intro D hD k
    refine ⟨width_in D,width_out D,?_⟩
    have hp := implements_of_act_ket_perm (circUnitary (circuit D (N D k)))
      (fun p : RatioParam D=>padTo (width D) (ratioParamCode D p.val))
      (fun p : RatioParam D=>padTo (width D) (boolAppCode (fq2Code D) p.val.1)) id ((1/2 : ℝ)^k) (by positivity)
      (by intro p; rw [circuit,circUnitary_compileOps _ (ops_valid D (loop_ready D k)),act_permMat,
        ops_eval D hD (loop_ready D k) p]; rfl)
    exact Eq.mp (congrArg (fun M : Matrix (RatioParam D) (RatioParam D) ℂ=>
      Implements (circUnitary (circuit D (N D k)))
        (fun p : RatioParam D=>padTo (width D) (ratioParamCode D p.val))
        (fun p : RatioParam D=>padTo (width D) (boolAppCode (fq2Code D) p.val.1)) M ((1/2 : ℝ)^k))
      (perm_id (X:=RatioParam D))) hp
end

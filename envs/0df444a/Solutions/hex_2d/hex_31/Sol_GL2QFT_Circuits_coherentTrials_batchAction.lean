-- Prove2me | solution 1 for GL2QFT.Circuits.coherentTrials_batchAction
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T17:41:28.331157+00:00
-- url     : https://prove2.me/submissions/08e84919-9008-4295-8b2c-ce3132721403

import Definitions.hex_f1.hex_53.Def_GL2QFT_Circuits_TrialBatch
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling GL2QFT.Circuits.TrialBatch ShorCleanCodesRL ShorCleanSemanticsRL


namespace BatchNativeUnitary
-- Unitarity of Clifford+T instructions and their wire embeddings, from the
-- accepted adjoint construction bd155073-7ac3-4cbf-a47e-fa9f1e2611bb.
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

lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]
      congr 1
      exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha
      have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu
      funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩
        exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]
        exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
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
    · intro v _
      have hcomp : mkU v ∘ w = v := by funext i; exact hmkU_w v i
      rw [hcomp]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M.conjTranspose w = (embedOp M w).conjTranspose := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 fun a ha => (h1 a ha).symm
  · exfalso; exact h1 fun a ha => (h3 a ha).symm
  · simp

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change embedOp M w * (embedOp M w).conjTranspose = 1
  rw [← embedOp_conjTranspose, ← embedOp_mul]
  change M * M.conjTranspose = 1 at hM
  rw [hM, embedOp_one]

def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun b _ := b
  left_inv b := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def q2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

lemma ofMatrix1_eq_submatrix (M : Matrix Bool Bool ℂ) :
    (Gate.ofMatrix1 M).mat = M.submatrix q1Equiv q1Equiv := rfl

lemma ofMatrix2_eq_submatrix (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (Gate.ofMatrix2 M).mat = M.submatrix q2Equiv q2Equiv := rfl

lemma submatrix_equiv_mul {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma submatrix_equiv_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = 1 := by
  ext x y
  simp [Matrix.one_apply, e.apply_eq_iff_eq]

lemma submatrix_equiv_conjTranspose {α β : Type} (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).conjTranspose = A.conjTranspose.submatrix e e := rfl

lemma hadamard_conjTranspose : hadamard.conjTranspose = hadamard := by
  ext a b; cases a <;> cases b <;> simp [hadamard]

lemma pauliX_conjTranspose : pauliX.conjTranspose = pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX]

lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]

lemma phaseS_cube : phaseS * phaseS * phaseS = phaseS.conjTranspose := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma phaseS_unitary : phaseS * phaseS.conjTranspose = 1 := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma gateT_seven :
    gateT * gateT * gateT * gateT * gateT * gateT * gateT = gateT.conjTranspose := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  simp only [← Complex.exp_add]
  have h1 : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 =
      -(Complex.I * ↑Real.pi / 4) + (1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp only [mul_one]
  congr 1; ring

lemma gateT_unitary : gateT * gateT.conjTranspose = 1 := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
  have h0 : Complex.I * ↑Real.pi / 4 + -Complex.I * ↑Real.pi / (4 : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

lemma cnot_conjTranspose : cnot.conjTranspose = cnot := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [cnot]

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type]

lemma instr_mem_unitaryGroup {n : ℕ} (g : Instr n) :
    embedOp (instrApp g).gate.mat (instrApp g).wires ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  apply embedOp_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff]
  change (instrApp g).gate.mat * (instrApp g).gate.mat.conjTranspose = 1
  cases g with
  | h i =>
    change hadamard.submatrix q1Equiv q1Equiv * (hadamard.submatrix q1Equiv q1Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, hadamard_conjTranspose,
      hadamard_mul_self, submatrix_equiv_one]
  | s i =>
    change phaseS.submatrix q1Equiv q1Equiv * (phaseS.submatrix q1Equiv q1Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, phaseS_unitary, submatrix_equiv_one]
  | t i =>
    change gateT.submatrix q1Equiv q1Equiv * (gateT.submatrix q1Equiv q1Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, gateT_unitary, submatrix_equiv_one]
  | x i =>
    change pauliX.submatrix q1Equiv q1Equiv * (pauliX.submatrix q1Equiv q1Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, pauliX_conjTranspose,
      pauliX_mul_self, submatrix_equiv_one]
  | cnot i j hij =>
    change cnot.submatrix q2Equiv q2Equiv * (cnot.submatrix q2Equiv q2Equiv).conjTranspose = 1
    rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, cnot_conjTranspose,
      cnot_mul_self, submatrix_equiv_one]

lemma circUnitary_mem_unitaryGroup {n : ℕ} (c : List (Instr n)) :
    circUnitary c ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil =>
    simp only [circUnitary, Circuit.unitary, List.map_nil, List.reverse_nil, List.prod_nil]
    exact one_mem _
  | cons g c ih =>
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    exact mul_mem ih (instr_mem_unitaryGroup g)


def equiv {b : ℕ} (c : List (Instr b)) :
    EuclideanSpace ℂ (Qubits b) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits b) := by
  let L := (circUnitary c).toEuclideanLin
  have hn : ∀ v, ‖L v‖ = ‖v‖ := act_norm_of_mem_unitaryGroup (circUnitary_mem_unitaryGroup c)
  let J : EuclideanSpace ℂ (Qubits b) →ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits b) := ⟨L,hn⟩
  exact { LinearEquiv.ofBijective L ⟨J.injective,LinearMap.surjective_of_injective J.injective⟩ with norm_map' := hn }

@[simp] lemma equiv_apply {b : ℕ} (c : List (Instr b)) (v : EuclideanSpace ℂ (Qubits b)) :
    equiv c v = act (circUnitary c) v := rfl
end BatchNativeUnitary

namespace BatchWiring
open BatchNativeUnitary
-- CNOT action and circuit reindexing from the mission's accepted field-arithmetic circuits.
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

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (i : ι) :
    act (permMat f) (ket i) = ket (f i) := by
  apply WithLp.ofLp_injective; funext j; simp [act_ket, permMat, ket_apply, eq_comm]

lemma wire2_0 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl

lemma wire2_1 {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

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
  | nil => simp [mapCirc, circUnitary_nil, QAlgorithms.embedOp_one]
  | cons g c ih =>
    have hc1 : mapCirc e (g :: c) = [mapInstr e g] ++ mapCirc e c := rfl
    have hc2 : g :: c = [g] ++ c := rfl
    rw [hc1, hc2, circUnitary_append, circUnitary_append, ih, embedOp_mul]
    congr 1
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    rw [instrApp_mapInstr, ← embedOp_trans]


def run {T : ℕ} (c : List (Instr T)) := act (circUnitary c)

lemma run_append {T : ℕ} (a b : List (Instr T)) (v : EuclideanSpace ℂ (Qubits T)) :
    run (a++b) v = run b (run a v) := by rw [run,circUnitary_append,act_mul]; rfl

@[simp] lemma run_nil {T : ℕ} (v : EuclideanSpace ℂ (Qubits T)) : run [] v = v := by
  simp [run,circUnitary_nil,act]

def read {T : ℕ} (q : Qubits T) (n : ℕ) : Bool := if h : n<T then q ⟨n,h⟩ else false

def copyBits {T : ℕ} (q : Qubits T) (src dst n : ℕ) : Qubits T := fun j =>
  if dst ≤ j.val ∧ j.val < dst+n then xor (q j) (read q (src+(j.val-dst))) else q j

lemma basis_ket {A : Type} [Fintype A] [dec : DecidableEq A] (a : A) : basis a = ket a := by
  unfold basis
  congr 1
  exact Subsingleton.elim _ _

@[simp] lemma basis_at {A : Type} [Fintype A] (a b : A) :
    basis a b = if a=b then 1 else 0 := by
  simp [basis,ket,eq_comm]

lemma cnot_basis {T : ℕ} (a b : Fin T) (h : a≠b) (q : Qubits T) :
    run [.cnot a b h] (basis q) = basis (Function.update q b (xor (q b) (q a))) := by
  rw [basis_ket q,basis_ket (Function.update q b (xor (q b) (q a)))]
  exact act_cnot_ket a b h q

lemma copy_run {T t d : ℕ} (ct : List (Instr t)) (cd : List (Instr d)) (q : Qubits T)
    (src dst n : ℕ) (hs : src+n ≤ T) (hd : dst+n ≤ T) (sep : src+n ≤ dst ∨ dst+n ≤ src) :
    run ((copies src dst (List.range n)).flatMap (emit T ct cd)) (basis q) =
      basis (copyBits q src dst n) := by
  induction n with
  | zero =>
    simp only [List.range_zero,copies,List.map_nil,List.flatMap_nil,run_nil]
    congr 1
    funext j
    simp [copyBits]
  | succ n ih =>
    have hsrc : src+n < T := by omega
    have hdst : dst+n < T := by omega
    have hne : src+n ≠ dst+n := by rcases sep with h|h <;> omega
    let i : Fin T := ⟨src+n,hsrc⟩
    let j : Fin T := ⟨dst+n,hdst⟩
    have hij : i ≠ j := fun h => hne (congrArg Fin.val h)
    have hpieces : copies src dst (List.range (n+1)) =
        copies src dst (List.range n) ++ [(0,src+n,dst+n)] := by
      simp only [copies,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    have hgate : ([(0,src+n,dst+n)] : List Piece).flatMap (emit T ct cd) = [.cnot i j hij] := by
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,emit,if_true,
        dif_pos (show src+n < T ∧ dst+n < T ∧ src+n ≠ dst+n from ⟨hsrc,hdst,hne⟩)]
      rfl
    have hsep : src+n ≤ dst ∨ dst+n ≤ src := by rcases sep with h|h <;> omega
    rw [hpieces,List.flatMap_append,run_append,hgate,ih (by omega) (by omega) hsep,cnot_basis]
    congr 1
    funext k
    by_cases hk : k=j
    · subst k
      simp only [Function.update_self]
      have hsi : ¬ (dst ≤ i.val ∧ i.val < dst+n) := by dsimp [i]; rcases sep with h|h <;> omega
      have hjn : ¬ (dst ≤ j.val ∧ j.val < dst+n) := by dsimp [j]; omega
      have hjn' : dst ≤ j.val ∧ j.val < dst+(n+1) := by dsimp [j]; omega
      simp only [copyBits,if_neg hsi,if_neg hjn,if_pos hjn']
      dsimp [i,j]
      simp only [Nat.add_sub_cancel_left,read,dif_pos hsrc]
    · have hnj : k.val ≠ dst+n := fun h => hk (Fin.ext h)
      have hr : (dst ≤ k.val ∧ k.val < dst+(n+1)) ↔ (dst ≤ k.val ∧ k.val < dst+n) := by omega
      simp [Function.update_of_ne hk,copyBits,hr]

def edit {b T : ℕ} (e : Fin b ↪ Fin T) (q : Qubits T) (v : Qubits b) : Qubits T :=
  fun i => if h : ∃ j, e j=i then v h.choose else q i
@[simp] lemma edit_on {b T : ℕ} (e : Fin b ↪ Fin T) (q : Qubits T) (v : Qubits b) (j : Fin b) :
    edit e q v (e j) = v j := by
  have h : ∃ i,e i=e j := ⟨j,rfl⟩
  simp only [edit,dif_pos h]
  rw [e.injective h.choose_spec]
lemma edit_off {b T : ℕ} (e : Fin b ↪ Fin T) (q : Qubits T) (v : Qubits b) (j : Fin T)
    (h : j ∉ Set.range e) : edit e q v j=q j := dif_neg h
lemma act_local {b T : ℕ} (e : Fin b ↪ Fin T) (A : Matrix (Qubits b) (Qubits b) ℂ)
    (v : EuclideanSpace ℂ (Qubits T)) (q : Qubits T) :
    act (embedOp A e) v q = ∑ a : Qubits b, A (q ∘ e) a * v (edit e q a) := by
  classical
  let agree := fun r : Qubits T => ∀ j, j∉Set.range e → q j = r j
  change (∑ r : Qubits T, (if agree r then A (q ∘ e) (r ∘ e) else 0)*v r) = _
  trans ∑ r ∈ Finset.univ.filter agree, A (q ∘ e) (r ∘ e) * v r
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    change ((if agree r then A (q ∘ e) (r ∘ e) else 0)*v r) =
      if agree r then A (q ∘ e) (r ∘ e)*v r else 0
    by_cases h : agree r
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,zero_mul]
  symm
  apply Finset.sum_nbij' (edit e q) (fun r : Qubits T => r ∘ e)
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j hj => (edit_off _ _ _ _ hj).symm⟩
  · intro _ _; simp
  · intro a _; funext j; exact edit_on .. 
  · intro r hr
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h; exact edit_on ..
    · rw [edit_off _ _ _ _ h]
      exact (Finset.mem_filter.mp hr).2 j h
  · intro a _
    rw [show edit e q a ∘ e=a by funext j; exact edit_on ..]

lemma local_basis {b T : ℕ} (e : Fin b ↪ Fin T) (A : Matrix (Qubits b) (Qubits b) ℂ)
    (q : Qubits T) (p : Qubits b) (h : act A (basis (q ∘ e)) = basis p) :
    act (embedOp A e) (basis q) = basis (edit e q p) := by
  rw [basis_ket (q ∘ e),act_ket] at h
  rw [basis_ket q,act_ket]
  apply WithLp.ofLp_injective
  funext y
  have hc := congrArg (fun (v : EuclideanSpace ℂ (Qubits b)) => v (y ∘ e)) h
  change A (y ∘ e) (q ∘ e) = basis p (y ∘ e) at hc
  change (if ∀ j, j ∉ Set.range e → y j = q j then A (y ∘ e) (q ∘ e) else 0) = basis (edit e q p) y
  rw [hc,basis_at,basis_at]
  by_cases hq : edit e q p = y
  · subst y
    have ho : ∀ j, j ∉ Set.range e → edit e q p j = q j := fun j hj => edit_off _ _ _ _ hj
    have hc : edit e q p ∘ e = p := by funext j; exact edit_on ..
    simp only [if_pos ho,hc,if_true]
  · rw [if_neg hq]
    split_ifs with ho hp
    · exfalso
      apply hq
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨k,rfl⟩ := hj; rw [edit_on,hp]; rfl
      · rw [edit_off _ _ _ _ hj,ho j hj]
    all_goals rfl
end BatchWiring

namespace BatchWiring

abbrev Total (f M t d : ℕ) := f+M*t+d

def headI (f M t d : ℕ) (j : Fin f) : Fin (Total f M t d) :=
  Fin.castAdd d (Fin.castAdd (M*t) j)
def cellI (f M t d : ℕ) (i : Fin M) (j : Fin t) : Fin (Total f M t d) :=
  Fin.castAdd d (Fin.natAdd f (finProdFinEquiv (i,j)))
def tailI (f M t d : ℕ) (j : Fin d) : Fin (Total f M t d) :=
  Fin.natAdd (f+M*t) j
@[simp] lemma head_val (f M t d : ℕ) (j : Fin f) : (headI f M t d j).val=j.val := rfl
@[simp] lemma cell_val (f M t d : ℕ) (i : Fin M) (j : Fin t) :
    (cellI f M t d i j).val=f+i.val*t+j.val := by
  change f+(j.val+t*i.val)=_
  ac_rfl
@[simp] lemma tail_val (f M t d : ℕ) (j : Fin d) : (tailI f M t d j).val=f+M*t+j.val := rfl

def regs {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (r : Qubits d) : Qubits (Total f M t d) :=
  Fin.append (Fin.append h (fun k => let p := finProdFinEquiv.symm k; s p.1 p.2)) r
@[simp] lemma regs_head {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (r : Qubits d) (j : Fin f) :
    regs h s r (headI f M t d j)=h j := by simp only [regs,headI,Fin.append_left]
@[simp] lemma regs_cell {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (r : Qubits d)
    (i : Fin M) (j : Fin t) : regs h s r (cellI f M t d i j)=s i j := by
  simp only [regs,cellI,Fin.append_left,Fin.append_right,Equiv.symm_apply_apply]
@[simp] lemma regs_tail {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (r : Qubits d) (j : Fin d) :
    regs h s r (tailI f M t d j)=r j := by simp only [regs,tailI,Fin.append_right]

lemma reg_ext {f M t d : ℕ} {u v : Qubits (Total f M t d)}
    (hh : ∀ j, u (headI f M t d j)=v (headI f M t d j))
    (hs : ∀ i j, u (cellI f M t d i j)=v (cellI f M t d i j))
    (hr : ∀ j, u (tailI f M t d j)=v (tailI f M t d j)) : u=v := by
  funext n
  refine Fin.addCases (fun k => ?_) hr n
  refine Fin.addCases hh (fun a => ?_) k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  exact hs i j

def regEquiv (f M t d : ℕ) : (Qubits f × (Fin M → Qubits t) × Qubits d) ≃ Qubits (Total f M t d) where
  toFun p := regs p.1 p.2.1 p.2.2
  invFun q := (q ∘ headI f M t d,(fun i => q ∘ cellI f M t d i),q ∘ tailI f M t d)
  left_inv := by
    rintro ⟨h,s,r⟩
    exact Prod.ext (funext fun j => regs_head ..)
      (Prod.ext (funext fun i => funext fun j => regs_cell ..) (funext fun j => regs_tail ..))
  right_inv := by
    intro q
    apply reg_ext (f := f) (M := M) (t := t) (d := d) <;> intros <;> simp [Function.comp_def]

lemma regs_eq {f M t d : ℕ} {h h' : Qubits f} {s s' : Fin M → Qubits t} {r r' : Qubits d} :
    regs h s r = regs h' s' r' ↔ h=h' ∧ s=s' ∧ r=r' := by
  change regEquiv f M t d (h,s,r) = regEquiv f M t d (h',s',r') ↔ _
  simp [Prod.ext_iff]

lemma reg_inj {f M t d : ℕ} (h : Qubits f) (r : Qubits d) : Function.Injective (fun s : Fin M → Qubits t => regs h s r) :=
  fun _ _ he => (regs_eq.mp he).2.1

lemma end_le {i j : ℕ} (h : i<j) (t : ℕ) : i*t+t ≤ j*t := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right t h

lemma trial_fits (f M t d : ℕ) (i : Fin M) : (f+i.val*t)+t ≤ Total f M t d := by
  have hi := end_le i.isLt t
  unfold Total
  omega

def cellEmb (f M t d : ℕ) (i : Fin M) : Fin t ↪ Fin (Total f M t d) :=
  shiftEmb (f+i.val*t) t _ (trial_fits f M t d i)
lemma cell_apply (f M t d : ℕ) (i : Fin M) (j : Fin t) : cellEmb f M t d i j = cellI f M t d i j := by
  apply Fin.ext; exact (cell_val ..).symm

def tailEmb (f M t d : ℕ) : Fin d ↪ Fin (Total f M t d) := shiftEmb (f+M*t) d _ le_rfl
lemma tail_apply (f M t d : ℕ) (j : Fin d) : tailEmb f M t d j=tailI f M t d j := rfl

lemma head_ne_cell {f M t d : ℕ} (a : Fin f) (i : Fin M) (b : Fin t) :
    headI f M t d a ≠ cellI f M t d i b := by
  intro he
  have hv := congrArg Fin.val he
  simp only [head_val,cell_val] at hv
  omega
lemma cell_ne_tail {f M t d : ℕ} (i : Fin M) (a : Fin t) (b : Fin d) :
    cellI f M t d i a ≠ tailI f M t d b := by
  intro he
  have hv := congrArg Fin.val he
  simp only [tail_val,cell_val] at hv
  have ha := end_le i.isLt t
  omega
lemma head_ne_tail {f M t d : ℕ} (a : Fin f) (b : Fin d) :
    headI f M t d a ≠ tailI f M t d b := by
  intro he
  have hv := congrArg Fin.val he
  simp only [head_val,tail_val] at hv
  omega
lemma cell_ne_cell {f M t d : ℕ} {i j : Fin M} (h : i≠j) (a b : Fin t) :
    cellI f M t d i a ≠ cellI f M t d j b := by
  intro he
  have hv := congrArg Fin.val he
  simp only [cell_val] at hv
  rcases lt_or_gt_of_ne h with h | h
  · have hs := end_le (show i.val < j.val from h) t; omega
  · have hs := end_le (show j.val < i.val from h) t; omega

end BatchWiring

namespace BatchWiring

lemma regs_comp_cell {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (r : Qubits d) (i : Fin M) :
    regs h s r ∘ cellEmb f M t d i = s i := by
  funext j
  simp only [Function.comp_apply,cell_apply,regs_cell]

lemma regs_comp_tail {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (r : Qubits d) :
    regs h s r ∘ tailEmb f M t d = r := by
  funext j
  simp only [Function.comp_apply,tail_apply,regs_tail]

lemma edit_cell {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (r : Qubits d)
    (i : Fin M) (x : Qubits t) :
    edit (cellEmb f M t d i) (regs h s r) x = regs h (Function.update s i x) r := by
  apply reg_ext
  · intro j
    rw [edit_off]
    · simp
    · rintro ⟨k,hk⟩
      exact head_ne_cell j i k (hk.symm.trans (cell_apply ..))
  · intro a j
    by_cases ha : a = i
    · subst a
      rw [←cell_apply,edit_on,cell_apply,regs_cell,Function.update_self]
    · rw [edit_off]
      · simp [ha]
      · rintro ⟨k,hk⟩
        exact cell_ne_cell ha j k (hk.symm.trans (cell_apply ..))
  · intro j
    rw [edit_off]
    · simp
    · rintro ⟨k,hk⟩
      exact cell_ne_tail i k j ((cell_apply ..).symm.trans hk)

lemma edit_tail {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (r x : Qubits d) :
    edit (tailEmb f M t d) (regs h s r) x = regs h s x := by
  apply reg_ext
  · intro j
    rw [edit_off]
    · simp
    · rintro ⟨k,hk⟩
      exact head_ne_tail j k (hk.symm.trans (tail_apply ..))
  · intro i j
    rw [edit_off]
    · simp
    · rintro ⟨k,hk⟩
      exact cell_ne_tail i j k (hk.symm.trans (tail_apply ..))
  · intro j
    rw [←tail_apply,edit_on,tail_apply,regs_tail]

-- Coordinate-inclusion norm identity from the mission's clean-recovery construction.
section
variable {T R : Type} [Fintype T] [Fintype R]
lemma push_at (e : T→R) (he : Function.Injective e) (v : EuclideanSpace ℂ T) (t : T) :
    push e v (e t)=v t := by simp [push,he.eq_iff]
lemma push_out (e : T→R) (v : EuclideanSpace ℂ T) (r : R) (hr : r∉Finset.univ.image e) :
    push e v r=0 := by
  have hn : ∀ t,e t≠r := by intro t ht; exact hr (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩)
  simp [push,hn]

lemma push_norm (e : T→R) (he : Function.Injective e) (v : EuclideanSpace ℂ T) : ‖push e v‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  calc
    (∑ r : R,‖push e v r‖^2) = (∑ r ∈ Finset.univ.image e, ‖push e v r‖^2) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r hr hr'
      rw [push_out e v r hr',norm_zero,zero_pow (by decide : 2≠0)]
    _ =∑ t : T,‖push e v (e t)‖^2 := Finset.sum_image (fun _ _ _ _ h=>he h)
    _ =_ := by simp only [push_at e he]


def pin (e : T → R) (he : Function.Injective e) : EuclideanSpace ℂ T →ₗᵢ[ℂ] EuclideanSpace ℂ R where
  toFun := push e
  map_add' v w := by
    apply WithLp.ofLp_injective
    funext a
    simp only [push,WithLp.ofLp_toLp,PiLp.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp
  map_smul' c v := by
    apply WithLp.ofLp_injective
    funext a
    simp only [push,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp
  norm_map' := push_norm e he

lemma push_basis (e : T → R) (p : T) : push e (basis p) = basis (e p) := by
  apply WithLp.ofLp_injective
  funext y
  simp only [push,WithLp.ofLp_toLp,basis_at]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact (h (Finset.mem_univ _)).elim
end

def multi {M : ℕ} {K : Type} [Fintype K] (v : Fin M → EuclideanSpace ℂ K) :
    EuclideanSpace ℂ (Fin M → K) :=
  WithLp.toLp 2 fun z => ∏ i, v i (z i)

lemma multi_basis {M : ℕ} {K : Type} [Fintype K] (q : Fin M → K) :
    multi (fun i => basis (q i)) = basis q := by
  apply WithLp.ofLp_injective
  funext z
  simp only [multi,WithLp.ofLp_toLp,basis_at]
  by_cases h : q=z
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

lemma coeff {f M t d : ℕ} (h h' : Qubits f) (r r' : Qubits d)
    (v : EuclideanSpace ℂ (Fin M → Qubits t)) (s : Fin M → Qubits t) :
    push (fun x => regs h x r) v (regs h' s r') = if h=h' ∧ r=r' then v s else 0 := by
  by_cases hh : h=h' ∧ r=r'
  · obtain ⟨rfl,rfl⟩ := hh
    simp only [and_self,if_true,push_at _ (reg_inj h r)]
  · rw [if_neg hh]
    have hn (x : Fin M → Qubits t) : regs h x r ≠ regs h' s r' := fun hx =>
      hh ⟨(regs_eq.mp hx).1,(regs_eq.mp hx).2.2⟩
    simp [push,hn]

lemma product_slot {M : ℕ} {K : Type} [Fintype K]
    (A : Matrix K K ℂ) (v : Fin M → EuclideanSpace ℂ K) (z : Fin M → K) (i : Fin M) :
    (∑ b : K, A (z i) b * multi v (Function.update z i b)) =
      multi (Function.update v i (act A (v i))) z := by
  let C := ∏ j ∈ Finset.univ.erase i, v j (z j)
  have hc (b : K) : multi v (Function.update z i b) = v i b * C := by
    change (∏ j, v j (Function.update z i b j)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hc' : multi (Function.update v i (act A (v i))) z = act A (v i) (z i) * C := by
    change (∏ j, Function.update v i (act A (v i)) j (z j)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hc,hc',←mul_assoc]
  rw [← Finset.sum_mul]
  rfl

lemma cell_gate {f M t d : ℕ} (h : Qubits f) (r : Qubits d)
    (v : Fin M → EuclideanSpace ℂ (Qubits t)) (i : Fin M) (c : List (Instr t)) :
    run (place (Total f M t d) (f+i.val*t) c) (push (fun x => regs h x r) (multi v)) =
      push (fun x => regs h x r) (multi (Function.update v i (run c (v i)))) := by
  simp only [run,place,dif_pos (trial_fits f M t d i),circUnitary_mapCirc]
  apply WithLp.ofLp_injective
  funext y
  obtain ⟨⟨h',z,r'⟩,rfl⟩ := (regEquiv f M t d).surjective y
  change act (embedOp (circUnitary c) (cellEmb f M t d i)) _ (regs h' z r') =
    push (fun x => regs h x r) (multi (Function.update v i (act (circUnitary c) (v i)))) (regs h' z r')
  rw [act_local,regs_comp_cell]
  simp_rw [edit_cell,coeff]
  by_cases he : h=h' ∧ r=r'
  · simp only [if_pos he]
    exact product_slot _ _ _ _
  · simp only [if_neg he,mul_zero,Finset.sum_const_zero]

def many {f M t d : ℕ} (c : List (Instr t)) (k : ℕ) : List (Instr (Total f M t d)) :=
  (List.range k).flatMap fun i => place (Total f M t d) (f+i*t) c

lemma many_run {f M t d : ℕ} (h : Qubits f) (r : Qubits d) (x : Qubits t) (c : List (Instr t)) :
    run (many (f:=f) (M:=M) (d:=d) c M) (basis (regs h (fun _ => x) r)) =
      push (fun y => regs h y r) (tensorArray M (run c (basis x))) := by
  let v (k : ℕ) (i : Fin M) := if i.val < k then run c (basis x) else basis x
  have H (k : ℕ) (hk : k ≤ M) :
      run (many (f:=f) (M:=M) (d:=d) c k) (basis (regs h (fun _ => x) r)) =
        push (fun y => regs h y r) (multi (v k)) := by
    induction k with
    | zero =>
      have hv : v 0 = (fun _ : Fin M => basis x) := by funext a; simp [v]
      rw [hv,multi_basis,push_basis]
      simp [many]
    | succ k ih =>
      let i : Fin M := ⟨k,by omega⟩
      have hv : v (k+1) = Function.update (v k) i (run c ((v k) i)) := by
        funext j
        by_cases hj : j=i
        · subst j
          simp [v,i]
        · have hvj : j.val ≠ k := fun he => hj (Fin.ext he)
          have hh : j.val < k+1 ↔ j.val < k := by omega
          simp [Function.update_of_ne hj,v,hh]
      have hstep : many (f:=f) (M:=M) (d:=d) c (k+1) = many c k ++ place (Total f M t d) (f+i.val*t) c := by
        simp [many,List.range_succ,i]
      rw [hstep,run_append,ih (by omega),hv,cell_gate]
  have hv : v M = (fun _ : Fin M => run c (basis x)) := by funext a; simp [v,a.isLt]
  simpa only [hv,multi,tensorArray] using H M le_rfl

end BatchWiring

set_option backward.isDefEq.respectTransparency false

namespace BatchWiring

lemma read_index {T : ℕ} (q : Qubits T) (n : ℕ) (k : Fin T) (hk : n = k.val) :
    read q n = q k := by
  subst n
  simp [read,k.isLt]

lemma copy_input {f M t d m : ℕ} (hm : m ≤ f) (ht : m ≤ t)
    (h : Qubits f) (s : Fin M → Qubits t) (r : Qubits d) (i : Fin M)
    (hz : ∀ j, s i j = false) :
    copyBits (regs h s r) 0 (f+i.val*t) m =
      regs h (Function.update s i (fun j => if hj : j.val < m then h ⟨j.val,lt_of_lt_of_le hj hm⟩ else false)) r := by
  apply reg_ext
  · intro j
    have hu : ¬ (f+i.val*t ≤ j.val ∧ j.val < f+i.val*t+m) := by omega
    simp only [copyBits,head_val,if_neg hu,regs_head]
  · intro a j
    by_cases ha : a=i
    · subst a
      simp only [copyBits,cell_val,regs_cell,Function.update_self,hz,Bool.false_xor]
      by_cases hj : j.val < m
      · have hh : f+i.val*t ≤ f+i.val*t+j.val ∧ f+i.val*t+j.val < f+i.val*t+m := by omega
        rw [if_pos hh,dif_pos hj]
        rw [read_index _ _ (headI f M t d ⟨j.val,lt_of_lt_of_le hj hm⟩) (by simp)]
        simp
      · have hh : ¬(f+i.val*t ≤ f+i.val*t+j.val ∧ f+i.val*t+j.val < f+i.val*t+m) := by omega
        rw [if_neg hh,dif_neg hj]
    · have hnot : ¬(f+i.val*t ≤ f+a.val*t+j.val ∧ f+a.val*t+j.val < f+i.val*t+m) := by
        rcases lt_or_gt_of_ne ha with hlo|hhi
        · have hb := end_le (show a.val < i.val from hlo) t; omega
        · have hb := end_le (show i.val < a.val from hhi) t; omega
      simp only [copyBits,cell_val,if_neg hnot,regs_cell,Function.update_of_ne ha]
  · intro j
    have hi := end_le i.isLt t
    have hu : ¬ (f+i.val*t ≤ f+M*t+j.val ∧ f+M*t+j.val < f+i.val*t+m) := by omega
    simp only [copyBits,tail_val,if_neg hu,regs_tail]

def preG {t d : ℕ} (m W M k : ℕ) (c : List (Instr t)) (r : List (Instr d)) :
    List (Instr (wires m W M t d)) :=
  ((List.range k).flatMap fun i => copies 0 (start m W i t) (List.range m)).flatMap (emit _ c r)

lemma prefix_run {m W M t d : ℕ} (hmt : m ≤ t) (c : List (Instr t)) (r : List (Instr d)) (x : Qubits m) :
    run (preG m W M M c r) (basis (padTo (wires m W M t d) x)) =
      basis (regs (padTo (m+W) x) (fun _ : Fin M => padTo t x) (fun _ : Fin d => false)) := by
  let f := m+W
  let head := padTo f x
  let z : Qubits d := fun _ => false
  let xs (k : ℕ) (i : Fin M) : Qubits t := if i.val < k then padTo t x else fun _ => false
  have H (k : ℕ) (hk : k ≤ M) :
      run (preG m W M k c r) (basis (padTo (wires m W M t d) x)) = basis (regs head (xs k) z) := by
    induction k with
    | zero =>
      simp only [preG,List.range_zero,List.flatMap_nil,run_nil]
      congr 1
      apply reg_ext (f:=f) (M:=M) (t:=t) (d:=d)
      · intro j; change padTo _ x (headI f M t d j) = regs head (xs 0) z (headI f M t d j)
        simp only [regs_head,head,padTo,head_val]
      · intro a j
        have hn : ¬(f+a.val*t+j.val < m) := by dsimp [f]; omega
        simp [xs,padTo,hn]
      · intro j
        have hn : ¬(f+M*t+j.val < m) := by dsimp [f]; omega
        simp [z,padTo,hn]
    | succ k ih =>
      let i : Fin M := ⟨k,by omega⟩
      have hstep : preG m W M (k+1) c r = preG m W M k c r ++
          (copies 0 (f+i.val*t) (List.range m)).flatMap (emit _ c r) := by
        simp only [preG,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,start,f,i]
      have hfit := trial_fits f M t d i
      have hmf : m ≤ f := by dsimp [f]; omega
      have hs : 0+m ≤ wires m W M t d := by dsimp [wires,start]; omega
      have hd : f+i.val*t+m ≤ wires m W M t d := by change _ ≤ Total f M t d; omega
      have hsep : 0+m ≤ f+i.val*t := by omega
      rw [hstep,run_append,ih (by omega)]
      change run ((copies 0 (f+i.val*t) (List.range m)).flatMap (emit (Total f M t d) c r)) (basis (regs head (xs k) z)) = _
      rw [copy_run c r (regs head (xs k) z) 0 (f+i.val*t) m hs hd (Or.inl hsep)]
      rw [copy_input hmf hmt head (xs k) z i (by simp [xs,i])]
      apply congrArg basis
      congr 1
      funext a j
      by_cases ha : a=i
      · subst a
        simp only [Function.update_self,xs,i,Nat.lt_succ_self,if_true,head,padTo]
        split_ifs <;> first | rfl | omega
      · have hne : a.val ≠ k := fun he => ha (Fin.ext he)
        have hh : a.val < k+1 ↔ a.val < k := by omega
        simp only [Function.update_of_ne ha,xs,hh]
  have hx : xs M = fun _ : Fin M => padTo t x := by funext a; simp [xs,a.isLt]
  simpa only [hx] using H M le_rfl

lemma copy_to_tail {f M t d : ℕ} (head : Qubits f) (s : Fin M → Qubits t) (r r' : Qubits d)
    (i : Fin M) (a o n : ℕ) (ht : a+n ≤ t)
    (hit : ∀ j : Fin d, o ≤ j.val ∧ j.val < o+n →
      r' j = xor (r j) (read (s i) (a+(j.val-o))))
    (miss : ∀ j : Fin d, ¬(o ≤ j.val ∧ j.val < o+n) → r' j=r j) :
    copyBits (regs head s r) (f+i.val*t+a) (f+M*t+o) n = regs head s r' := by
  apply reg_ext
  · intro j
    have hu : ¬(f+M*t+o ≤ j.val ∧ j.val < f+M*t+o+n) := by omega
    simp only [copyBits,head_val,if_neg hu,regs_head]
  · intro b j
    have hb := end_le b.isLt t
    have hu : ¬(f+M*t+o ≤ f+b.val*t+j.val ∧ f+b.val*t+j.val < f+M*t+o+n) := by omega
    simp only [copyBits,cell_val,if_neg hu,regs_cell]
  · intro j
    have hh : (f+M*t+o ≤ f+M*t+j.val ∧ f+M*t+j.val < f+M*t+o+n) ↔ (o ≤ j.val ∧ j.val < o+n) := by omega
    simp only [copyBits,tail_val,hh,regs_tail]
    by_cases h : o ≤ j.val ∧ j.val < o+n
    · rw [if_pos h,hit j h]
      let b : Fin t := ⟨a+(j.val-o),by omega⟩
      rw [read_index _ _ (cellI f M t d i b) (by rw [cell_val]; dsimp [b]; omega),regs_cell,
        read_index _ _ b rfl]
    · rw [if_neg h,miss j h]

def swapState {T : ℕ} (q : Qubits T) (a W : ℕ) :=
  copyBits (copyBits (copyBits q 0 a W) a 0 W) 0 a W

lemma swap_read {T : ℕ} (q : Qubits T) (a W : ℕ) (h1 : W ≤ a) (h2 : a+W ≤ T) :
    readOut (by omega : W ≤ T) (swapState q a W) = fun j => read q (a+j.val) := by
  funext j
  let b : Fin T := ⟨a+j.val,by omega⟩
  let g : Fin T := ⟨j.val,by omega⟩
  have hno : ¬(a ≤ g.val ∧ g.val < a+W) := by dsimp [g]; omega
  have hyes : a ≤ b.val ∧ b.val < a+W := by dsimp [b]; omega
  have hfront : 0 ≤ g.val ∧ g.val < 0+W := by dsimp [g]; omega
  change copyBits (copyBits (copyBits q 0 a W) a 0 W) 0 a W g = read q (a+j.val)
  simp only [copyBits,if_neg hno,if_pos hfront,Nat.sub_zero]
  rw [read_index _ _ b rfl, read_index q _ b rfl]
  change xor (q g) (copyBits q 0 a W b) = q b
  simp only [copyBits,if_pos hyes]
  rw [read_index q _ g (by dsimp [g,b]; omega)]
  cases q g <;> cases q b <;> rfl

end BatchWiring

namespace BatchWiring

def pairBits {N : ℕ} (W : ℕ) (u v : ZMod N) : Qubits (2*W) := fun j =>
  Fin.append (zmodCode W N u) (zmodCode W N v) (Fin.cast (by omega : 2*W = W+W) j)

lemma block_read {m W t L N : ℕ} (ht : m+(W+W)+L ≤ t)
    (x : Qubits m) (l : ZMod N → Qubits L) (u v a : ZMod N) (j : Fin (2*W)) :
    read (block t W N x l u v a) (m+j.val) = pairBits W u v j := by
  let k := Fin.cast (by omega : 2*W=W+W) j
  let idx := Fin.castAdd L (Fin.natAdd m k)
  have hc : m+j.val < t := by omega
  rw [read_index _ _ ⟨m+j.val,hc⟩ rfl]
  simp only [block,padTo,dif_pos (show m+j.val < m+(W+W)+L by omega)]
  change Fin.append (Fin.append x (Fin.append (zmodCode W N u) (zmodCode W N v))) (l a) idx = _
  rw [Fin.append_left,Fin.append_right]
  rfl

-- The bit-code injectivity lemma and bit expansion come from the mission's cyclic-QFT
-- and reversible finite-arithmetic proofs.
lemma code_injective {n w : ℕ} [NeZero n] (hn : n ≤ 2^w) :
    Function.Injective (zmodCode w n) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<w
  · exact congrFun h ⟨k,hk⟩
  · have hb : 2^w ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le (hn.trans hb)),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le (hn.trans hb))]

lemma append_left_inj {m n : ℕ} {a a' : Qubits m} {b b' : Qubits n}
    (h : Fin.append a b=Fin.append a' b') : a=a' := by
  funext i
  have hh := congrFun h (Fin.castAdd n i)
  simpa only [Fin.append_left] using hh
lemma append_right_inj {m n : ℕ} {a a' : Qubits m} {b b' : Qubits n}
    (h : Fin.append a b=Fin.append a' b') : b=b' := by
  funext i
  have hh := congrFun h (Fin.natAdd m i)
  simpa only [Fin.append_right] using hh


lemma pad_injective {m t : ℕ} (h : m ≤ t) : Function.Injective (padTo t (m:=m)) := by
  intro x y he
  funext j
  have hh := congrFun he (Fin.castLE h j)
  simpa only [padTo,Fin.coe_castLE,dif_pos j.isLt] using hh

def localCodes {m W t L N M : ℕ} (s : Qubits m) (l : ZMod N → Qubits L)
    (p : Outcomes N M) (i : Fin M) := block t W N s l (p.1 i) (p.2.1 i) (p.2.2 i)

lemma localCodes_inj {m W t L N M : ℕ} [NeZero N] (ht : m+(W+W)+L ≤ t) (hN : N ≤ 2^W)
    (s : Qubits m) (l : ZMod N → Qubits L) (hl : Function.Injective l) :
    Function.Injective (localCodes (W:=W) (t:=t) (M:=M) s l) := by
  intro x y he
  have H (i : Fin M) : x.1 i=y.1 i ∧ x.2.1 i=y.2.1 i ∧ x.2.2 i=y.2.2 i := by
    have hh := pad_injective ht (congrFun he i)
    have hfreq := append_right_inj (append_left_inj hh)
    exact ⟨code_injective hN (append_left_inj hfreq),code_injective hN (append_right_inj hfreq),
      hl (append_right_inj hh)⟩
  exact Prod.ext (funext fun i => (H i).1) (Prod.ext (funext fun i => (H i).2.1) (funext fun i => (H i).2.2))

def samples {M W : ℕ} (f : Fin M → Qubits (2*W)) (n : ℕ) : Bool :=
  if hn : n < M*(2*W) then
    let p := @finProdFinEquiv M (2*W) |>.symm ⟨n,hn⟩
    f p.1 p.2
  else false

lemma samples_at {M W : ℕ} (f : Fin M → Qubits (2*W)) (i : Fin M) (j : Fin (2*W)) :
    samples f (i.val*(2*W)+j.val) = f i j := by
  let idx := finProdFinEquiv (i,j)
  have hv : idx.val = i.val*(2*W)+j.val := by
    change j.val+(2*W)*i.val = _; ac_rfl
  change samples f _ = _
  rw [←hv]
  simp only [samples,dif_pos idx.isLt,Fin.eta,idx,Equiv.symm_apply_apply]

def buffer {M W : ℕ} (d k : ℕ) (f : Fin M → Qubits (2*W)) : Qubits d := fun j =>
  if j.val < k*(2*W) then samples f j.val else false

def freqs {N M : ℕ} (W : ℕ) (p : Outcomes N M) (i : Fin M) := pairBits W (p.1 i) (p.2.1 i)

def gather {t d : ℕ} (m W M k : ℕ) (c : List (Instr t)) (r : List (Instr d)) :
    List (Instr (wires m W M t d)) :=
  ((List.range k).flatMap fun i => copies (start m W i t+m) (start m W M t+2*i*W)
    (List.range (2*W))).flatMap (emit _ c r)

lemma gather_run {m W M t L d N : ℕ} (ht : m+(W+W)+L ≤ t) (hd : M*(2*W) ≤ d)
    (x : Qubits m) (l : ZMod N → Qubits L) (p : Outcomes N M) (head : Qubits (m+W))
    (c : List (Instr t)) (r : List (Instr d)) :
    run (gather m W M M c r) (basis (regs head (localCodes (t:=t) (W:=W) x l p) (fun _ : Fin d => false))) =
      basis (regs head (localCodes (t:=t) (W:=W) x l p) (buffer d M (freqs W p))) := by
  let f := m+W
  let zs := localCodes (W:=W) (t:=t) x l p
  let get := freqs W p
  have H (k : ℕ) (hk : k ≤ M) :
      run (gather m W M k c r) (basis (regs head zs (fun _ : Fin d => false))) = basis (regs head zs (buffer d k get)) := by
    induction k with
    | zero =>
      have hz : buffer d 0 get = fun _ => false := by funext j; simp [buffer]
      rw [hz]
      simp [gather]
    | succ k ih =>
      let i : Fin M := ⟨k,by omega⟩
      let o := k*(2*W)
      have hh : 2*k*W=o := by dsimp [o]; ring
      have hnext : (k+1)*(2*W) = o+2*W := by dsimp [o]; ring
      have hstep : gather m W M (k+1) c r = gather m W M k c r ++
          (copies (f+i.val*t+m) (f+M*t+o) (List.range (2*W))).flatMap (emit _ c r) := by
        simp only [gather,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,start,f,i,hh]
      have hcell := end_le i.isLt t
      have hoff : o+2*W ≤ M*(2*W) := end_le (show k < M by omega) (2*W)
      have hsrc : f+i.val*t+m+2*W ≤ Total f M t d := by unfold Total; omega
      have hdst : f+M*t+o+2*W ≤ Total f M t d := by unfold Total; omega
      have hsep : f+i.val*t+m+2*W ≤ f+M*t+o := by omega
      rw [hstep,run_append,ih (by omega)]
      change run ((copies _ _ _).flatMap (emit (Total f M t d) c r)) (basis (regs head zs (buffer d k get))) = _
      rw [copy_run c r _ _ _ _ hsrc hdst (Or.inl hsep)]
      apply congrArg basis
      apply copy_to_tail head zs _ _ i m o (2*W) (by omega)
      · intro j hj
        let b : Fin (2*W) := ⟨j.val-o,by omega⟩
        have hread : read (zs i) (m+(j.val-o)) = get i b := block_read ht x l _ _ _ b
        have hjb : j.val = i.val*(2*W)+b.val := by change j.val = o+(j.val-o); omega
        have ho : ¬ j.val < k*(2*W) := by change ¬ j.val < o; omega
        have ho' : j.val < (k+1)*(2*W) := by rw [hnext]; omega
        simp only [buffer,if_neg ho,if_pos ho',Bool.false_xor,hread]
        rw [hjb,samples_at]
      · intro j hj
        have hh' : j.val < (k+1)*(2*W) ↔ j.val < k*(2*W) := by rw [hnext]; change _ ↔ j.val < o; omega
        simp only [buffer,hh']
  exact H M le_rfl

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


def value {d : ℕ} (W off : ℕ) (q : Qubits d) : ℕ :=
  ∑ j : Fin W, if read q (off+j.val) then 2^j.val else 0

lemma value_of_bits {d : ℕ} (W off : ℕ) (q : Qubits d) (a : ℕ) (ha : a < 2^W)
    (h : ∀ j : Fin W, read q (off+j.val) = a.testBit j.val) : value W off q = a := by
  unfold value
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => if a.testBit j then 2^j else 0)]
  simpa using sum_testBit_mul a 1 W ha

lemma buffer_value {M W N d : ℕ} [NeZero N] (hN : N ≤ 2^W) (hd : M*(2*W) ≤ d)
    (p : Outcomes N M) (i : Fin M) :
    value W (2*i.val*W) (buffer d M (freqs W p)) = (p.1 i).val ∧
    value W ((2*i.val+1)*W) (buffer d M (freqs W p)) = (p.2.1 i).val := by
  have H (j : Fin (2*W)) : read (buffer d M (freqs W p)) (i.val*(2*W)+j.val) = freqs W p i j := by
    have hi := end_le i.isLt (2*W)
    let k : Fin d := ⟨i.val*(2*W)+j.val,by omega⟩
    rw [read_index _ _ k rfl]
    have hk : k.val < M*(2*W) := by dsimp [k]; omega
    simp only [buffer,if_pos hk,k,samples_at]
  constructor
  · apply value_of_bits _ _ _ _ ((ZMod.val_lt _).trans_le hN)
    intro j
    let b : Fin (2*W) := ⟨j.val,by omega⟩
    rw [show 2*i.val*W+j.val = i.val*(2*W)+b.val by dsimp [b]; ring,H b]
    exact Fin.append_left (zmodCode W N (p.1 i)) (zmodCode W N (p.2.1 i)) j
  · apply value_of_bits _ _ _ _ ((ZMod.val_lt _).trans_le hN)
    intro j
    let b : Fin (2*W) := ⟨W+j.val,by omega⟩
    rw [show (2*i.val+1)*W+j.val = i.val*(2*W)+b.val by dsimp [b]; ring,H b]
    exact Fin.append_right (zmodCode W N (p.1 i)) (zmodCode W N (p.2.1 i)) j

end BatchWiring

namespace BatchWiring

def rawValue {d : ℕ} (W off : ℕ) (q : Qubits d) : ℕ :=
  ∑ j : Fin W, if h : off+j.val < d then (if q ⟨off+j.val,h⟩ then 2^j.val else 0) else 0

lemma raw_eq_value {d : ℕ} (W off : ℕ) (q : Qubits d) : rawValue W off q = value W off q := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : off+j.val < d <;> simp [read,h]

def reply {M N : ℕ} (W anc : ℕ) (p : Outcomes N M) (decode : ℕ → ℕ → List (ℕ×ℕ) → ℕ) :
    Qubits ((2*M+1)*W+anc) := fun j =>
  let q := buffer ((2*M+1)*W+anc) M (freqs W p)
  if 2*M*W ≤ j.val ∧ j.val < (2*M+1)*W then
    xor (q j) ((decode N W (transcript p.1 p.2.1)).testBit (j.val-2*M*W))
  else q j

lemma decode_run {N W M anc : ℕ} [NeZero N] (hN : N ≤ 2^W)
    (decode : ℕ → ℕ → List (ℕ×ℕ) → ℕ) (p : Outcomes N M)
    (r : List (Instr ((2*M+1)*W+anc))) (hr : DecoderAction N W M anc decode r) :
    run r (basis (buffer ((2*M+1)*W+anc) M (freqs W p))) = basis (reply W anc p decode) := by
  let d := (2*M+1)*W+anc
  let q := buffer d M (freqs W p)
  have he : (2*M+1)*W = M*(2*W)+W := by ring
  have hd : M*(2*W) ≤ d := by dsimp [d]; omega
  have V (i : Fin M) :
      rawValue W (2*i.val*W) q = (p.1 i).val ∧ rawValue W ((2*i.val+1)*W) q = (p.2.1 i).val := by
    simpa only [raw_eq_value] using buffer_value hN hd p i
  have hz (j : Fin d) (hj : (2*M+1)*W ≤ j.val) : q j=false := by
    have hh : ¬ j.val < M*(2*W) := by omega
    simp only [q,buffer,if_neg hh]
  have hv (i : Fin M) : rawValue W (2*i.val*W) q < N ∧ rawValue W ((2*i.val+1)*W) q < N := by
    rw [(V i).1,(V i).2]
    exact ⟨ZMod.val_lt _,ZMod.val_lt _⟩
  have hvv : (List.ofFn fun i : Fin M => (rawValue W (2*i.val*W) q,rawValue W ((2*i.val+1)*W) q)) =
      transcript p.1 p.2.1 := by
    apply congrArg List.ofFn
    funext i
    exact Prod.ext (V i).1 (V i).2
  have H := hr q hz hv
  change act (circUnitary r) (ket q) = ket (fun j : Fin d =>
    if 2*M*W ≤ j.val ∧ j.val < (2*M+1)*W then
      xor (q j) ((decode N W (List.ofFn fun i : Fin M =>
        (rawValue W (2*i.val*W) q,rawValue W ((2*i.val+1)*W) q))).testBit (j.val-2*M*W))
    else q j) at H
  rw [hvv] at H
  change run r (basis q) = basis (reply W anc p decode)
  rw [run,basis_ket q,basis_ket (reply W anc p decode)]
  exact H

lemma reply_read {M N : ℕ} (W anc : ℕ) (p : Outcomes N M) (decode : ℕ → ℕ → List (ℕ×ℕ) → ℕ)
    (j : Fin W) :
    read (reply W anc p decode) (2*M*W+j.val) = word W (decode N W (transcript p.1 p.2.1)) j := by
  let d := (2*M+1)*W+anc
  have he : (2*M+1)*W = 2*M*W+W := by ring
  have hr : M*(2*W) = 2*M*W := by ring
  let k : Fin d := ⟨2*M*W+j.val,by dsimp [d]; omega⟩
  have hk : 2*M*W ≤ k.val ∧ k.val < (2*M+1)*W := by dsimp [k]; omega
  have hk' : ¬ k.val < M*(2*W) := by dsimp [k]; omega
  rw [read_index _ _ k rfl]
  simp only [reply,if_pos hk,buffer,if_neg hk',Bool.false_xor,k,Nat.add_sub_cancel_left,word]

lemma tail_gate {f M t d : ℕ} (h : Qubits f) (s : Fin M → Qubits t) (q q' : Qubits d) (r : List (Instr d))
    (hr : run r (basis q) = basis q') :
    run (place (Total f M t d) (f+M*t) r) (basis (regs h s q)) = basis (regs h s q') := by
  simp only [run,place,dif_pos (le_rfl : f+M*t+d ≤ Total f M t d),circUnitary_mapCirc]
  change act (embedOp (circUnitary r) (tailEmb f M t d)) _ = _
  rw [←edit_tail h s q q']
  apply local_basis
  rw [regs_comp_tail]
  exact hr

def swaps {t d : ℕ} (T a W : ℕ) (c : List (Instr t)) (r : List (Instr d)) : List (Instr T) :=
  (copies 0 a (List.range W)).flatMap (emit T c r) ++
  (copies a 0 (List.range W)).flatMap (emit T c r) ++
  (copies 0 a (List.range W)).flatMap (emit T c r)

lemma swaps_run {T t d : ℕ} (a W : ℕ) (c : List (Instr t)) (r : List (Instr d)) (q : Qubits T)
    (h1 : W ≤ a) (h2 : a+W ≤ T) : run (swaps T a W c r) (basis q) = basis (swapState q a W) := by
  have h0 : 0+W ≤ T := by omega
  have hsep : 0+W ≤ a := by omega
  unfold swaps
  rw [run_append,run_append,copy_run c r _ 0 a W h0 h2 (Or.inl hsep),
    copy_run c r _ a 0 W h2 h0 (Or.inr hsep),copy_run c r _ 0 a W h0 h2 (Or.inl hsep)]
  rfl

def postG {t d : ℕ} (m W M : ℕ) (c : List (Instr t)) (r : List (Instr d)) : List (Instr (wires m W M t d)) :=
  gather m W M M c r ++ place _ (start m W M t) r ++ swaps _ (start m W M t + 2*M*W) W c r

lemma circuit_split {t d : ℕ} (m W M : ℕ) (c : List (Instr t)) (r : List (Instr d)) :
    circuit m W M c r = preG m W M M c r ++
      (show List (Instr (wires m W M t d)) from many (f:=m+W) (M:=M) (d:=d) c M) ++ postG m W M c r := by
  simp only [circuit,plan,preG,many,postG,gather,swaps,List.flatMap_append,List.flatMap_map,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,start,Function.comp_def]
  simp [emit,wires,start]

def result {m W M t L N : ℕ} (anc : ℕ) (x : Qubits m) (l : ZMod N → Qubits L) (p : Outcomes N M)
    (decode : ℕ → ℕ → List (ℕ×ℕ) → ℕ) : Qubits (wires m W M t ((2*M+1)*W+anc)) :=
  swapState (regs (padTo (m+W) x) (localCodes (W:=W) (t:=t) x l p) (reply W anc p decode))
    (start m W M t+2*M*W) W

lemma post_run {m W M t L N anc : ℕ} [NeZero N] (hN : N ≤ 2^W) (ht : m+(W+W)+L ≤ t)
    (x : Qubits m) (l : ZMod N → Qubits L) (p : Outcomes N M)
    (decode : ℕ → ℕ → List (ℕ×ℕ) → ℕ) (c : List (Instr t)) (r : List (Instr ((2*M+1)*W+anc)))
    (hr : DecoderAction N W M anc decode r) :
    run (postG m W M c r)
      (basis (regs (padTo (m+W) x) (localCodes (t:=t) (W:=W) x l p) (fun _ : Fin ((2*M+1)*W+anc) => false))) =
      basis (result (W:=W) (t:=t) anc x l p decode) := by
  let d := (2*M+1)*W+anc
  let off := start m W M t
  have he : (2*M+1)*W = 2*M*W+W := by ring
  have hm : M*(2*W) ≤ d := by dsimp [d]; nlinarith only [he,Nat.zero_le W,Nat.zero_le anc]
  have h1 : W ≤ off+2*M*W := by dsimp [off,start]; omega
  have h2 : off+2*M*W+W ≤ wires m W M t d := by change _ ≤ off+((2*M+1)*W+anc); omega
  unfold postG
  rw [run_append,run_append,gather_run ht hm x l p _ c r]
  change run (swaps (Total (m+W) M t d) (off+2*M*W) W c r)
    (run (place (Total (m+W) M t d) ((m+W)+M*t) r)
      (basis (regs (padTo (m+W) x) (localCodes (t:=t) (W:=W) x l p) (buffer d M (freqs W p))))) = _
  rw [tail_gate (padTo (m+W) x) (localCodes (t:=t) (W:=W) x l p) _ _ r (decode_run hN decode p r hr)]
  exact swaps_run (T:=Total (m+W) M t d) _ W c r _ h1 h2

lemma result_read {m W M t L N anc : ℕ} (x : Qubits m) (l : ZMod N → Qubits L) (p : Outcomes N M)
    (decode : ℕ → ℕ → List (ℕ×ℕ) → ℕ) :
    readOut (by dsimp [wires,start]; omega : W ≤ wires m W M t ((2*M+1)*W+anc))
      (result (W:=W) (t:=t) anc x l p decode) = word W (decode N W (transcript p.1 p.2.1)) := by
  let f := m+W
  let off := start m W M t
  let d := (2*M+1)*W+anc
  have he : (2*M+1)*W = 2*M*W+W := by ring
  have h1 : W ≤ off+2*M*W := by dsimp [off,start]; omega
  have h2 : off+2*M*W+W ≤ wires m W M t d := by change _ ≤ off+((2*M+1)*W+anc); omega
  unfold result
  rw [swap_read _ _ _ h1 h2]
  funext j
  let k : Fin d := ⟨2*M*W+j.val,by dsimp [d]; omega⟩
  rw [read_index _ _ (tailI f M t d k) (by change off+2*M*W+j.val = off+(2*M*W+j.val); omega),regs_tail]
  exact (read_index (reply W anc p decode) _ k rfl).symm.trans (reply_read W anc p decode j)

lemma basis_inj {K : Type} [Fintype K] : Function.Injective (basis (K:=K)) := by
  intro x y he
  by_contra hn
  have hh := congrArg (fun v : EuclideanSpace ℂ K => v x) he
  simp only [basis_at,if_true,if_neg (Ne.symm hn),one_ne_zero] at hh

end BatchWiring

open BatchWiring

theorem solution
    (m W M t L N anc : ℕ) [NeZero N] (hN : N ≤ 2^W) (ht : m+(W+W)+L ≤ t)
    (label : ZMod N → Qubits L) (hlab : Function.Injective label)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (c : List (Instr t))
    (r : List (Instr ((2*M+1)*W+anc))) (hr : DecoderAction N W M anc decode r) :
    let T := wires m W M t ((2*M+1)*W+anc)
    ∃ U : EuclideanSpace ℂ (Qubits T) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits T),
      (∀ v, U v = act (circUnitary (circuit m W M c r)) v) ∧
      ∀ s : Qubits m, ∃ J : EuclideanSpace ℂ (Fin M → Qubits t) →ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits T),
      ∃ pack : Outcomes N M ↪ Qubits T,
        U (basis (padTo T s)) = J (tensorArray M (act (circUnitary c) (basis (padTo t s)))) ∧
        (∀ p : Outcomes N M, J (basis (fun i => block t W N s label (p.1 i) (p.2.1 i) (p.2.2 i))) =
          basis (pack p)) ∧
        (∀ p : Outcomes N M, readOut (show W ≤ T by dsimp [T,wires,start]; omega) (pack p) =
          word W (decode N W (transcript p.1 p.2.1))) := by
  let d := (2*M+1)*W+anc
  let T := wires m W M t d
  let cfull := circuit m W M c r
  let post := postG m W M c r
  refine ⟨BatchNativeUnitary.equiv cfull,fun _ => rfl,?_⟩
  intro s
  let h := padTo (m+W) s
  let z : Qubits d := fun _ => false
  let placeTuple (ys : Fin M → Qubits t) : Qubits T := regs h ys z
  let J := (BatchNativeUnitary.equiv post).toLinearIsometry.comp (pin placeTuple (reg_inj h z))
  have J_apply (v : EuclideanSpace ℂ (Fin M → Qubits t)) : J v = run post (push placeTuple v) := rfl
  let P (p : Outcomes N M) : Qubits T := result (t:=t) (W:=W) anc s label p decode
  have H (p : Outcomes N M) : J (basis (localCodes (W:=W) (t:=t) s label p)) = basis (P p) := by
    rw [J_apply,push_basis]
    exact post_run hN ht s label p decode c r hr
  have hP : Function.Injective P := by
    intro x y he
    have hh : J (basis (localCodes (W:=W) (t:=t) s label x)) =
        J (basis (localCodes (W:=W) (t:=t) s label y)) := by rw [H,H,he]
    exact localCodes_inj ht hN s label hlab (basis_inj (J.injective hh))
  refine ⟨J,⟨P,hP⟩,?_,H,fun p => result_read s label p decode⟩
  change run (circuit m W M c r) (basis (padTo T s)) = J (tensorArray M (run c (basis (padTo t s))))
  rw [circuit_split,run_append,run_append,prefix_run (by omega : m ≤ t) c r s,many_run,J_apply]

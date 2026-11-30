-- Prove2me | solution 1 for GL2QFT.Circuits.totalA_hard_route_uniform
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T20:19:02.03013+00:00
-- url     : https://prove2.me/submissions/54e9b60b-acf3-44fc-8f11-dac787a84d34

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Theorems.hex_83.hex_fc.Thm_GL2QFT_Circuits_totalA_hard_entry
import Theorems.hex_fd.hex_4f.Thm_GL2QFT_Circuits_totalA_hard_in_uniform
import Theorems.hex_fd.hex_29.Thm_GL2QFT_Circuits_totalA_hard_out_uniform
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq

set_option autoImplicit false

noncomputable section

open Classical

namespace GL2QFT_TotalAHardRoute_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity QAlgorithms.LocalHamiltonian

/-! ### Section 1: Elementary quantum gates, `ccx3`, `RevGate`, and unitarity -/

@[simp] lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl
@[simp] lemma wire2_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 0 = i := rfl
@[simp] lemma wire2_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) : wire2 i j hij 1 = j := rfl

lemma ket_apply {ι : Type} [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if j = i then 1 else 0 := by
  simp [ket, PiLp.single_apply]

lemma act_add {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act M (u + v) = act M u + act M v := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (c : ℂ) (u : EuclideanSpace ℂ ι) :
    act M (c • u) = c • act M u := by
  apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_smul]

lemma act_sum {ι α : Type} [Fintype ι] (M : Matrix ι ι ℂ) (s : Finset α)
    (v : α → EuclideanSpace ℂ ι) :
    act M (∑ a ∈ s, v a) = ∑ a ∈ s, act M (v a) := by
  induction s using Finset.induction_on with
  | empty => apply WithLp.ofLp_injective; funext y; simp [act, Matrix.mulVec_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, act_add, ih, Finset.sum_insert ha]

lemma ofLp_sum {ι α : Type} [Fintype ι] (s : Finset α) (f : α → EuclideanSpace ℂ ι) :
    (∑ a ∈ s, f a).ofLp = ∑ a ∈ s, (f a).ofLp := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

lemma act_ket {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (q : ι) :
    act M (ket q) = WithLp.toLp 2 (fun y => M y q) := by
  apply WithLp.ofLp_injective; funext y
  simp only [act, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, ket_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro z _ hz; simp [hz]
  · intro hm; exact absurd (Finset.mem_univ q) hm

lemma matrix_eq_of_act_ket {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (h : ∀ q : ι, act A (ket q) = act B (ket q)) : A = B := by
  ext y q
  have hy := congrArg (fun v : EuclideanSpace ℂ ι => v y) (h q)
  simpa [act_ket] using hy

lemma act_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_permMat {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι) (q : ι) :
    act (permMat f) (ket q) = ket (f q) := by
  apply WithLp.ofLp_injective; funext y; simp [act_ket, permMat, ket_apply]

lemma permMat_mul {X Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
    (g : Y → Z) (f : X → Y) :
    permMat g * permMat f = permMat (g ∘ f) := by
  ext z x
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy; simp [hy]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

lemma embedOp_one {k n : ℕ} (w : Fin k ↪ Fin n) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) w = 1 := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exfalso; apply hyz; funext a
      by_cases ha : ∃ i, w i = a
      · rcases ha with ⟨i, rfl⟩; exact congrFun h2 i
      · exact h1 a (fun ⟨i, hi⟩ => ha ⟨i, hi⟩)
    · rfl
    · rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (Gate.ofMatrix1 M).mat (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  unfold embedOp Gate.ofMatrix1
  rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a) ↔ (∀ a : Fin n, a ≠ i → y a = z a) := by
    constructor
    · intro h a ha; exact h a (by rintro ⟨x, rfl⟩; exact ha rfl)
    · intro h a ha; exact h a (fun heq => ha ⟨0, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma embedOp_wire2 {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (i j : Fin n) (hij : i ≠ j)
    (y z : Qubits n) :
    embedOp (Gate.ofMatrix2 M).mat (wire2 i j hij) y z =
      if ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a then M (y i, y j) (z i, z j) else 0 := by
  unfold embedOp Gate.ofMatrix2
  rw [Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → y a = z a) ↔
      (∀ a : Fin n, a ≠ i → a ≠ j → y a = z a) := by
    constructor
    · intro h a hai haj
      apply h a
      rintro ⟨b, hb⟩
      fin_cases b
      · exact hai hb.symm
      · exact haj hb.symm
    · intro h a ha
      exact h a (fun heq => ha ⟨0, heq.symm⟩) (fun heq => ha ⟨1, heq.symm⟩)
  by_cases h : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma instr_x_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.x i] = permMat (fun q : Qubits n => Function.update q i (!q i)) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [pauliX, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z i (!z i)
  · subst hy
    rw [if_pos rfl, if_pos (fun a ha => by simp [ha])]
    cases hzi : z i <;> simp
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i
      · rw [if_pos h2]
      · exfalso; apply hy; funext a
        by_cases hai : a = i
        · subst hai; cases hza : z a <;> cases hya : y a <;> simp_all
        · simp [hai, h1 a hai]
    · rw [if_neg h1]

lemma instr_cnot_unitary {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    circUnitary [.cnot i j hij] =
      permMat (fun q : Qubits n => Function.update q j (xor (q j) (q i))) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire2]
  simp only [cnot, permMat, Matrix.of_apply]
  by_cases hy : y = Function.update z j (xor (z j) (z i))
  · subst hy
    rw [if_pos rfl, if_pos (fun a _ haj => by simp [haj])]
    simp [hij]
  · rw [if_neg hy]
    by_cases h1 : ∀ a : Fin n, a ≠ i → a ≠ j → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y i = z i ∧ y j = xor (z j) (z i)
      · exfalso; apply hy; funext a
        by_cases haj : a = j
        · subst haj; simpa using h2.2
        · by_cases hai : a = i
          · subst hai; simpa [haj] using h2.1
          · simpa [haj] using h1 a hai haj
      · rw [if_neg h2]
    · rw [if_neg h1]

lemma instr_s_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.s i] = Matrix.diagonal (fun q : Qubits n => if q i then Complex.I else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [phaseS, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := by
        intro heq; apply hyz; funext a
        by_cases hai : a = i
        · subst hai; exact heq
        · exact h1 a hai
      rw [if_neg hne]
    · rw [if_neg h1]

lemma instr_t_unitary {n : ℕ} (i : Fin n) :
    circUnitary [.t i] =
      Matrix.diagonal (fun q : Qubits n => if q i then Complex.exp (Complex.I * Real.pi / 4) else 1) := by
  ext y z
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [embedOp_wire1]
  simp only [gateT, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; rw [if_pos rfl, if_pos (fun _ _ => rfl), if_pos rfl]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
    · rw [if_pos h1]
      have hne : y i ≠ z i := by
        intro heq; apply hyz; funext a
        by_cases hai : a = i
        · subst hai; exact heq
        · exact h1 a hai
      rw [if_neg hne]
    · rw [if_neg h1]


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


lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (M : Matrix Y X ℂ) (hM : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hnorm_sq : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
      ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) = ∑ i : ι, star (v i) * v i := by
    intro ι _ v
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      RCLike.star_def, mul_comm]
  have hlhs_c : ((‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ^ 2 : ℝ) : ℂ) =
      ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, hnorm_sq, hnorm_sq]
    simp_rw [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    have hx : ∀ x₂ : X, (∑ y : Y, star (ψ x₁) * star (M y x₁) * (M y x₂ * ψ x₂)) =
        star (ψ x₁) * ((∑ y : Y, star (M y x₁) * M y x₂) * ψ x₂) := by
      intro x₂
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hx]
    have hinner : ∀ x₂ : X, (∑ y : Y, star (M y x₁) * M y x₂) = (1 : Matrix X X ℂ) x₁ x₂ := by
      intro x₂
      have := congrFun (congrFun hM x₁) x₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [hinner, Matrix.one_apply]
    simp
  have hsq : ‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 :=
    Complex.ofReal_injective hlhs_c
  nlinarith [norm_nonneg (WithLp.toLp 2 (M.mulVec (WithLp.ofLp ψ))), norm_nonneg ψ]

lemma permMat_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) :
    (permMat f).conjTranspose * permMat f = 1 := by
  ext x₁ x₂
  simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f x₁)]
  · simp [hf.eq_iff]
  · intro y _ hy
    rw [if_neg hy, star_zero, zero_mul]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    (embedOp M w).conjTranspose = embedOp M.conjTranspose w := by
  ext y z
  simp only [Matrix.conjTranspose_apply, embedOp, Matrix.of_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → z a = y a
  · have h' : ∀ a : Fin n, a ∉ Set.range w → y a = z a := fun a ha => (h a ha).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ (∀ a : Fin n, a ∉ Set.range w → y a = z a) := fun h1 => h fun a ha => (h1 a ha).symm
    rw [if_neg h, if_neg h', star_zero]

lemma embedOp_iso {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (hM : M.conjTranspose * M = 1) :
    (embedOp M w).conjTranspose * embedOp M w = 1 := by
  rw [embedOp_conjTranspose, ← embedOp_mul, hM, embedOp_one]

lemma submatrix1_iso (M : Matrix Bool Bool ℂ) (hM : M.conjTranspose * M = 1) :
    (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)).conjTranspose *
      (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
  let e1 : Qubits 1 ≃ Bool :=
    ⟨fun q => q 0, fun b _ => b, fun q => funext fun a => by fin_cases a; rfl, fun _ => rfl⟩
  have hm := congrFun (congrFun hM (y 0)) (z 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hm
  rw [Fintype.sum_equiv e1 (fun q => star (M (q 0) (y 0)) * M (q 0) (z 0))
    (fun b => star (M b (y 0)) * M b (z 0)) (fun _ => rfl), hm]
  by_cases hyz : y = z
  · subst hyz; simp
  · have hne : y 0 ≠ z 0 := fun h => hyz (funext fun a => by fin_cases a; exact h)
    simp [hyz, hne]

lemma hadamard_unitary : hadamard.conjTranspose * hadamard = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hadamard, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  have hsq : star ((Complex.ofReal (Real.sqrt 2))⁻¹ : ℂ) * ((Complex.ofReal (Real.sqrt 2))⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Bool.and_true, Bool.and_false, star_neg, neg_mul, mul_neg, neg_neg]
  · rw [hsq]; norm_num
  · ring
  · ring
  · rw [hsq]; norm_num

lemma phaseS_unitary : phaseS.conjTranspose * phaseS = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseS, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp [Complex.I_mul_I]

lemma gateT_unitary : gateT.conjTranspose * gateT = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gateT, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul,
    star_one, mul_zero, add_zero] <;> try (first | rfl | norm_num)
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
  have h0 : -Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = 0 := by ring
  rw [h0, Complex.exp_zero]

lemma pauliX_unitary : pauliX.conjTranspose * pauliX = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliX, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> simp

lemma cnot_unitary :
    (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))).conjTranspose *
      (cnot.submatrix (fun b : Qubits 2 => (b 0, b 1)) (fun b : Qubits 2 => (b 0, b 1))) = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply, cnot, Matrix.of_apply]
  let e2 : Qubits 2 ≃ Bool × Bool :=
    ⟨fun q => (q 0, q 1), fun p a => if a = 0 then p.1 else p.2,
      fun q => funext fun a => by fin_cases a <;> rfl,
      fun p => by ext <;> rfl⟩
  rw [Fintype.sum_equiv e2
    (fun q => star (if q 0 = y 0 ∧ q 1 = xor (y 1) (y 0) then (1 : ℂ) else 0) *
      (if q 0 = z 0 ∧ q 1 = xor (z 1) (z 0) then (1 : ℂ) else 0))
    (fun p => star (if p.1 = y 0 ∧ p.2 = xor (y 1) (y 0) then (1 : ℂ) else 0) *
      (if p.1 = z 0 ∧ p.2 = xor (z 1) (z 0) then (1 : ℂ) else 0))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  by_cases hyz : y = z
  · subst hyz; cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp [hy0, hy1]
  · have hne : y 0 ≠ z 0 ∨ y 1 ≠ z 1 := by
      by_contra h; push_neg at h
      apply hyz; funext a; fin_cases a <;> simp [h.1, h.2]
    rw [if_neg hyz]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp_all

lemma instrApp_iso {n : ℕ} (ins : Instr n) :
    (embedOp (instrApp ins).gate.mat (instrApp ins).wires).conjTranspose *
      embedOp (instrApp ins).gate.mat (instrApp ins).wires = 1 := by
  cases ins with
  | h i => exact embedOp_iso _ _ (submatrix1_iso hadamard hadamard_unitary)
  | s i => exact embedOp_iso _ _ (submatrix1_iso phaseS phaseS_unitary)
  | t i => exact embedOp_iso _ _ (submatrix1_iso gateT gateT_unitary)
  | x i => exact embedOp_iso _ _ (submatrix1_iso pauliX pauliX_unitary)
  | cnot i j hij => exact embedOp_iso _ _ cnot_unitary

lemma circUnitary_iso {n : ℕ} (c : List (Instr n)) :
    (circUnitary c).conjTranspose * circUnitary c = 1 := by
  induction c with
  | nil => simp [circUnitary_nil]
  | cons g gs ih =>
    have hcons : g :: gs = [g] ++ gs := rfl
    rw [hcons, circUnitary_append, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (circUnitary gs).conjTranspose (circUnitary gs), ih, Matrix.one_mul]
    have hg : circUnitary [g] = embedOp (instrApp g).gate.mat (instrApp g).wires := by
      simp [circUnitary, Circuit.unitary]
    rw [hg]
    exact instrApp_iso g

/-! ### Section 2: Hard-block routing maps, matrix factorization, and norm bounds -/

def hardInMap (D : FieldData) (x : InRegHard D) : D.Lab × Option D.Lab :=
  match x.1.1.1 with
  | .inr γ => (γ, if x.1.1.2.2.1 then (match x.1.1.2.1 with | .inl ab => some ab.1 | .inr _ => none) else none)
  | .inl _ => (0, none)

def hardOutMap (D : FieldData) (p : D.Lab × D.Irr) : OutRegHard D :=
  ⟨(.inr p.1, p.2, .inr p.1), rfl⟩

lemma validIn_hard_eq (D : FieldData) (x : InRegHard D) :
    ∃ (γ : D.Lab) (κ : D.BIrr) (ω : Bool) (hv : ValidIn D (.inr γ) κ ω (.inr γ)),
      x.1 = ⟨(.inr γ, κ, ω, .inr γ), hv⟩ ∧
      (ω = false → κ = .inr γ) ∧
      (∀ ab, ω = true → κ = .inl ab → ab.1 + ab.2 = γ) := by
  rcases x with ⟨⟨⟨l, κ, ω, lt⟩, hv⟩, hh⟩
  cases l with
  | inl _ => simp [isHardIn] at hh
  | inr γ =>
    cases lt with
    | inl _ => simp [isHardIn] at hh
    | inr γ' =>
      have hγγ' : γ' = γ := by
        cases ω
        · simp only [ValidIn, Bool.false_eq_true, ↓reduceIte] at hv
          exact congrArg (fun b : D.BIrr => match b with | .inr x => x | .inl _ => 0) hv.2
        · simp only [ValidIn, ↓reduceIte] at hv
          rcases hv with ⟨ab, _, h1, h2⟩
          exact h2.symm.trans h1
      subst γ'
      refine ⟨γ, κ, ω, hv, rfl, ?_, ?_⟩
      · intro hω
        subst hω
        simp only [ValidIn, Bool.false_eq_true, ↓reduceIte] at hv
        exact hv.1
      · intro ab hω hκ
        subst hω hκ
        simp only [ValidIn, ↓reduceIte] at hv
        rcases hv with ⟨ab', h1, hsum, _⟩
        cases h1
        exact hsum

lemma hardInMap_injective (D : FieldData) : Function.Injective (hardInMap D) := by
  intro x₁ x₂ heq
  obtain ⟨γ₁, κ₁, ω₁, hv₁, hx₁, hf₁, _⟩ := validIn_hard_eq D x₁
  obtain ⟨γ₂, κ₂, ω₂, hv₂, hx₂, hf₂, _⟩ := validIn_hard_eq D x₂
  have h1 : hardInMap D x₁ =
      (γ₁, if ω₁ then (match κ₁ with | .inl ab => some ab.1 | .inr _ => none) else none) := by
    simp [hardInMap, hx₁]
  have h2 : hardInMap D x₂ =
      (γ₂, if ω₂ then (match κ₂ with | .inl ab => some ab.1 | .inr _ => none) else none) := by
    simp [hardInMap, hx₂]
  rw [h1, h2] at heq
  have hγ : γ₁ = γ₂ := (Prod.ext_iff.mp heq).1
  have hc : (if ω₁ then (match κ₁ with | .inl ab => some ab.1 | .inr _ => none) else none) =
      (if ω₂ then (match κ₂ with | .inl ab => some ab.1 | .inr _ => none) else none) :=
    (Prod.ext_iff.mp heq).2
  subst hγ
  apply Subtype.ext
  apply Subtype.ext
  have hv1 : x₁.1.1 = (.inr γ₁, κ₁, ω₁, .inr γ₁) := congrArg Subtype.val hx₁
  have hv2 : x₂.1.1 = (.inr γ₁, κ₂, ω₂, .inr γ₁) := congrArg Subtype.val hx₂
  rw [hv1, hv2]
  cases ω₁ <;> cases ω₂
  · rw [hf₁ rfl, hf₂ rfl]
  · simp only [ValidIn, ↓reduceIte] at hv₂
    rcases hv₂ with ⟨ab₂, rfl, _⟩
    simp at hc
  · simp only [ValidIn, ↓reduceIte] at hv₁
    rcases hv₁ with ⟨ab₁, rfl, _⟩
    simp at hc
  · simp only [ValidIn, ↓reduceIte] at hv₁ hv₂
    rcases hv₁ with ⟨ab₁, rfl, hsum₁, _⟩
    rcases hv₂ with ⟨ab₂, rfl, hsum₂, _⟩
    simp only [↓reduceIte, Option.some.injEq] at hc
    have hb : ab₁.2 = ab₂.2 := by
      calc ab₁.2 = γ₁ - ab₁.1 := (eq_sub_iff_add_eq'.mpr hsum₁)
        _ = γ₁ - ab₂.1 := by rw [hc]
        _ = ab₂.2 := (eq_sub_iff_add_eq'.mpr hsum₂).symm
    have hab : ab₁ = ab₂ := Prod.ext hc hb
    subst hab
    rfl

lemma hardOutMap_injective (D : FieldData) : Function.Injective (hardOutMap D) := by
  intro p₁ p₂ h
  have h' := congrArg Subtype.val h
  simp only [hardOutMap, Prod.mk.injEq, Sum.inr.injEq] at h'
  exact Prod.ext h'.1 h'.2.1

def agBlockMat (D : FieldData) : Matrix (D.Lab × D.Irr) (D.Lab × Option D.Lab) ℂ :=
  Matrix.of fun out inp => if out.1 = inp.1 then D.AGamma inp.1 out.2 inp.2 else 0

lemma totalA_hard_eq_mul (D : FieldData) (hq : 2 < D.q) :
    (totalA D).submatrix Subtype.val Subtype.val =
      permMat (hardOutMap D) * (agBlockMat D * permMat (hardInMap D)) := by
  ext y x
  obtain ⟨γ, κ, ω, hv, hx, _, _⟩ := validIn_hard_eq D x
  have hmid : ∀ p : D.Lab × D.Irr,
      (agBlockMat D * permMat (hardInMap D)) p x =
        if p.1 = γ then D.AGamma γ p.2 (hardInMap D x).2 else 0 := by
    intro p
    rw [Matrix.mul_apply, Finset.sum_eq_single (hardInMap D x)]
    · rw [permMat, Matrix.of_apply, if_pos rfl, mul_one]
      dsimp only [agBlockMat, Matrix.of_apply]
      have hfst : (hardInMap D x).1 = γ := by simp [hardInMap, hx]
      rw [hfst]
    · intro b _ hb
      simp [permMat, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Matrix.mul_apply]
  rcases y with ⟨⟨ly, μ, lty⟩, hy⟩
  cases ly with
  | inl _ => simp [isHardOut] at hy
  | inr γy =>
    cases lty with
    | inl _ => simp [isHardOut] at hy
    | inr γy' =>
      by_cases hy_eq : γy' = γy
      · subst γy'
        have hy_map : (⟨(.inr γy, μ, .inr γy), hy⟩ : OutRegHard D) = hardOutMap D (γy, μ) := rfl
        rw [Finset.sum_eq_single (γy, μ)]
        · rw [hmid]
          simp only [permMat, Matrix.of_apply, hy_map, ↓reduceIte, one_mul]
          simp only [Matrix.submatrix_apply]
          by_cases hγ : γy = γ
          · subst γy
            rw [if_pos rfl]
            have hsnd : (hardInMap D x).2 =
                if ω then (match κ with | .inl ab => some ab.1 | .inr _ => none) else none := by
              simp [hardInMap, hx]
            have htot : totalA D (hardOutMap D (γ, μ)).1 x.1 =
                D.AGamma γ μ (if ω then (match κ with | .inl ab => some ab.1 | .inr _ => none) else none) := by
              rw [congrArg (fun s => totalA D (hardOutMap D (γ, μ)).1 s) hx]
              have hent := totalA_hard_entry D hq γ γ κ ω hv μ
              dsimp only [hardOutMap]
              cases ω <;> cases κ <;> exact hent
            rw [hsnd, htot]
            congr 1
            cases ω <;> cases κ <;> rfl
          · rw [if_neg hγ]
            simp [totalA, hardOutMap, hx, hγ]
        · intro p _ hp
          have hne : (⟨(.inr γy, μ, .inr γy), hy⟩ : OutRegHard D) ≠ hardOutMap D p := by
            intro heq
            apply hp
            have hv' := congrArg Subtype.val heq
            simp only [hardOutMap, Prod.mk.injEq, Sum.inr.injEq] at hv'
            exact Prod.ext hv'.1.symm hv'.2.1.symm
          simp [permMat, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hrhs : ∑ p : D.Lab × D.Irr, permMat (hardOutMap D) ⟨(.inr γy, μ, .inr γy'), hy⟩ p *
            (agBlockMat D * permMat (hardInMap D)) p x = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          have hne : (⟨(.inr γy, μ, .inr γy'), hy⟩ : OutRegHard D) ≠ hardOutMap D p := by
            intro heq
            apply hy_eq
            have hv' := congrArg Subtype.val heq
            simp only [hardOutMap, Prod.mk.injEq, Sum.inr.injEq] at hv'
            exact hv'.2.2.trans hv'.1.symm
          simp [permMat, hne]
        rw [hrhs]
        simp only [Matrix.submatrix_apply, totalA, Matrix.of_apply, hx]
        rw [if_neg]
        intro ⟨h1, h2⟩
        apply hy_eq
        exact (Sum.inr.inj h2).trans (Sum.inr.inj h1).symm

lemma two_le_labW (D : FieldData) : 2 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 1 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 1 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  have := D.one_lt_q
  nlinarith

lemma four_le_labW (D : FieldData) (hq : 2 < D.q) : 4 ≤ D.labW := by
  by_contra h
  have hle : D.labW ≤ 3 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ 3 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
  nlinarith

lemma q_sq_le_two_pow_labW (D : FieldData) : D.q ^ 2 ≤ 2 ^ D.labW :=
  (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl

lemma packNat_inj {m W : ℕ} {v₁ v₂ : Fin m → ℕ}
    (h₁ : ∀ j, v₁ j < 2 ^ W) (h₂ : ∀ j, v₂ j < 2 ^ W)
    (heq : packNat m W v₁ = packNat m W v₂) : v₁ = v₂ := by
  funext j
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < W
  · have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
    have hidx : j.val * W + k < m * W := by
      have hj : j.val + 1 ≤ m := j.isLt
      calc j.val * W + k < j.val * W + W := Nat.add_lt_add_left hk _
        _ = (j.val + 1) * W := by ring
        _ ≤ m * W := Nat.mul_le_mul_right W hj
    have hbit := congrFun heq ⟨j.val * W + k, hidx⟩
    simp only [packNat] at hbit
    have hdiv : (j.val * W + k) / W = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hk, zero_add]
    have hmod : (j.val * W + k) % W = k := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
    simpa [hdiv, hmod] using hbit
  · have hk1 : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1' : v₁ j < 2 ^ k := lt_of_lt_of_le (h₁ j) hk1
    have h2' : v₂ j < 2 ^ k := lt_of_lt_of_le (h₂ j) hk1
    rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2']

lemma append_castAdd {m n : ℕ} (u : Qubits m) (v : Qubits n) (i : Fin m) :
    Fin.append u v (Fin.castAdd n i) = u i := by
  simp [Fin.append, Fin.addCases]

lemma append_natAdd {m n : ℕ} (u : Qubits m) (v : Qubits n) (j : Fin n) :
    Fin.append u v (Fin.natAdd m j) = v j := by
  simp [Fin.append, Fin.addCases]

lemma gammaInCode_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.gammaInCode := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  have h1_lt : 1 < 2 ^ D.labW := by have := two_le_labW D; exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) this)
  have h0_lt : 0 < 2 ^ D.labW := Nat.pos_of_ne_zero (by positivity)
  intro ⟨γ₁, c₁⟩ ⟨γ₂, c₂⟩ heq
  have hfst : packNat 1 D.labW ![γ₁.val] = packNat 1 D.labW ![γ₂.val] := by
    funext i
    have hi := congrFun heq (Fin.castAdd ((D.r + 1) * D.labW) i)
    simpa [FieldData.gammaInCode, append_castAdd] using hi
  have hsnd : D.tagCode (D.xEmb c₁) = D.tagCode (D.xEmb c₂) := by
    funext j
    have hj := congrFun heq (Fin.natAdd (1 * D.labW) j)
    simpa [FieldData.gammaInCode, append_natAdd] using hj
  have hγ_fn := packNat_inj (m := 1) (W := D.labW)
    (fun j => by fin_cases j; exact hlab_lt γ₁)
    (fun j => by fin_cases j; exact hlab_lt γ₂) hfst
  have hγ : γ₁ = γ₂ := ZMod.val_injective _ (congrFun hγ_fn 0)
  subst hγ
  have hc : c₁ = c₂ := by
    cases c₁ with
    | none =>
      cases c₂ with
      | none => rfl
      | some α₂ =>
        exfalso
        unfold FieldData.tagCode FieldData.xEmb at hsnd
        have htag := packNat_inj (m := D.r + 1) (W := D.labW)
          (fun j => by by_cases hj : j.val = 0 <;> simp [hj, FieldData.digit, h0_lt])
          (fun j => by by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, FieldData.digit, h1_lt, hlab_lt, h0_lt])
          hsnd
        have h0 := congrFun htag ⟨0, Nat.zero_lt_succ D.r⟩
        simp at h0
    | some α₁ =>
      cases c₂ with
      | none =>
        exfalso
        unfold FieldData.tagCode FieldData.xEmb at hsnd
        have htag := packNat_inj (m := D.r + 1) (W := D.labW)
          (fun j => by by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, FieldData.digit, h1_lt, hlab_lt, h0_lt])
          (fun j => by by_cases hj : j.val = 0 <;> simp [hj, FieldData.digit, h0_lt])
          hsnd
        have h0 := congrFun htag ⟨0, Nat.zero_lt_succ D.r⟩
        simp at h0
      | some α₂ =>
        unfold FieldData.tagCode FieldData.xEmb at hsnd
        have htag := packNat_inj (m := D.r + 1) (W := D.labW)
          (fun j => by by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, FieldData.digit, h1_lt, hlab_lt, h0_lt])
          (fun j => by by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, FieldData.digit, h1_lt, hlab_lt, h0_lt])
          hsnd
        have h1 := congrFun htag ⟨1, by have := D.hr; omega⟩
        simp only [Fin.val_one] at h1
        have hval : α₁.val = α₂.val := by simpa using h1
        exact congrArg some (ZMod.val_injective _ hval)
  subst hc
  rfl

lemma irrFields_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.irrFields := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  intro μ₁ μ₂ heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  cases μ₁ with
  | inl α₁ =>
    cases μ₂ with
    | inl α₂ => exact congrArg Sum.inl (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
    | inr μ₂' =>
      cases μ₂' with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
  | inr μ₁' =>
    cases μ₁' with
    | inl α₁ =>
      cases μ₂ with
      | inl _ => simp [FieldData.irrFields] at h0
      | inr μ₂' =>
        cases μ₂' with
        | inl α₂ => exact congrArg (fun a => Sum.inr (Sum.inl a)) (ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1))
        | inr μ₂'' => cases μ₂'' <;> simp [FieldData.irrFields] at h0
    | inr μ₁'' =>
      cases μ₁'' with
      | inl ab₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl ab₂ =>
              have ha := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              have hb := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h2)
              have hp : ab₁.1 = ab₂.1 := Prod.ext ha hb
              exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl p))) (Subtype.ext hp)
            | inr _ => simp [FieldData.irrFields] at h0
      | inr k₁ =>
        cases μ₂ with
        | inl _ => simp [FieldData.irrFields] at h0
        | inr μ₂' =>
          cases μ₂' with
          | inl _ => simp [FieldData.irrFields] at h0
          | inr μ₂'' =>
            cases μ₂'' with
            | inl _ => simp [FieldData.irrFields] at h0
            | inr k₂ =>
              have hk := ZMod.val_injective _ (by simpa [FieldData.irrFields] using h1)
              exact congrArg (fun k => Sum.inr (Sum.inr (Sum.inr k))) (Subtype.ext hk)

lemma irrFields_lt (D : FieldData) (hq : 2 < D.q) (μ : D.Irr) (i : Fin 3) :
    D.irrFields μ i < 2 ^ D.labW := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have h1_lt_sq : 1 < D.q ^ 2 := by nlinarith
  haveI : NeZero (D.q ^ 2 - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hq2_lt : D.q ^ 2 - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  have hlab2_lt : ∀ k : D.Lab2, k.val < 2 ^ D.labW := fun k =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt k) hq2_lt) hpow
  have h4 : 4 ≤ D.labW := four_le_labW D hq
  have h3_lt : 3 < 2 ^ D.labW := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  cases μ with
  | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
  | inr μ' =>
    cases μ' with
    | inl α => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
    | inr μ'' =>
      cases μ'' with
      | inl ab => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab_lt _
      | inr k => fin_cases i <;> simp [FieldData.irrFields] <;> first | omega | exact hlab2_lt _

lemma gammaIrrCode_inj (D : FieldData) (hq : 2 < D.q) : Function.Injective D.gammaIrrCode := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  have hq_le_sq : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
  have hq_sq_lt : D.q - 1 < D.q ^ 2 := by omega
  have hpow : D.q ^ 2 ≤ 2 ^ D.labW := q_sq_le_two_pow_labW D
  have hlab_lt : ∀ α : D.Lab, α.val < 2 ^ D.labW := fun α =>
    lt_of_lt_of_le (lt_trans (ZMod.val_lt α) hq_sq_lt) hpow
  intro ⟨γ₁, μ₁⟩ ⟨γ₂, μ₂⟩ heq
  have hv := packNat_inj (m := 4) (W := D.labW)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₁ | exact irrFields_lt D hq μ₁ 0 | exact irrFields_lt D hq μ₁ 1 | exact irrFields_lt D hq μ₁ 2)
    (fun j => by fin_cases j <;> first | exact hlab_lt γ₂ | exact irrFields_lt D hq μ₂ 0 | exact irrFields_lt D hq μ₂ 1 | exact irrFields_lt D hq μ₂ 2)
    heq
  have hγ : γ₁ = γ₂ := ZMod.val_injective _ (congrFun hv 0)
  have hμ : μ₁ = μ₂ := irrFields_inj D hq (funext fun i => by fin_cases i <;> first | exact congrFun hv 1 | exact congrFun hv 2 | exact congrFun hv 3)
  exact Prod.ext hγ hμ

lemma norm_embedVec_eq {X : Type} [Fintype X] {n : ℕ} (c : X → Qubits n)
    (hc : Function.Injective c) (ψ : EuclideanSpace ℂ X) :
    ‖embedVec c ψ‖ = ‖ψ‖ := by
  have hsq : ‖embedVec c ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [embedVec, WithLp.ofLp_toLp]
    have hpt : ∀ y : Qubits n, ‖∑ x : X, if c x = y then ψ x else 0‖ ^ 2 =
        ∑ x : X, if c x = y then ‖ψ x‖ ^ 2 else 0 := by
      intro y
      by_cases hex : ∃ x₀ : X, c x₀ = y
      · rcases hex with ⟨x₀, hx₀⟩
        have h1 : (∑ x : X, if c x = y then ψ x else 0) = ψ x₀ := by
          rw [Finset.sum_eq_single x₀]
          · simp [hx₀]
          · intro x _ hne; rw [if_neg (fun h => hne (hc (h.trans hx₀.symm)))]
          · intro hm; exact absurd (Finset.mem_univ x₀) hm
        have h2 : (∑ x : X, if c x = y then ‖ψ x‖ ^ 2 else 0) = ‖ψ x₀‖ ^ 2 := by
          rw [Finset.sum_eq_single x₀]
          · simp [hx₀]
          · intro x _ hne; rw [if_neg (fun h => hne (hc (h.trans hx₀.symm)))]
          · intro hm; exact absurd (Finset.mem_univ x₀) hm
        rw [h1, h2]
      · have hzero : ∀ x : X, c x ≠ y := fun x h => hex ⟨x, h⟩
        simp [hzero]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (c x)]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  nlinarith [norm_nonneg (embedVec c ψ), norm_nonneg ψ]

lemma padTo_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (padTo n (m := m)) := by
  intro a b hab
  funext i
  have hi := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  simpa [padTo, i.isLt] using hi

lemma norm_agBlock_le_of_hAG
    (hAG : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => D.gammaInCode) (fun D => D.gammaIrrCode)
      (fun D => agBlockMat D))
    (D : FieldData) (hq : 2 < D.q) (ψ : EuclideanSpace ℂ (D.Lab × Option D.Lab)) :
    ‖WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  rcases hAG with ⟨wires, circ, _, _, _, _, _, hspec⟩
  have hle : ∀ k : ℕ, ‖WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ))‖ ≤
      (1 + (1 / 2 : ℝ) ^ k) * ‖ψ‖ := by
    intro k
    rcases hspec D hq k with ⟨hin, hout, himp⟩
    have hcin : Function.Injective (fun x => padTo (wires D k) (D.gammaInCode x)) :=
      (padTo_injective hin).comp (gammaInCode_inj D hq)
    have hcout : Function.Injective (fun y => padTo (wires D k) (D.gammaIrrCode y)) :=
      (padTo_injective hout).comp (gammaIrrCode_inj D hq)
    have h1 : ‖embedVec (fun y => padTo (wires D k) (D.gammaIrrCode y))
        (WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ)))‖ =
        ‖WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ))‖ :=
      norm_embedVec_eq _ hcout _
    have h2 : ‖act (circUnitary (circ D k)) (embedVec (fun x => padTo (wires D k) (D.gammaInCode x)) ψ)‖ ≤
        ‖ψ‖ := by
      have hU := norm_mulVec_le_of_iso (circUnitary (circ D k)) (circUnitary_iso (circ D k))
        (embedVec (fun x => padTo (wires D k) (D.gammaInCode x)) ψ)
      rw [norm_embedVec_eq _ hcin ψ] at hU
      exact hU
    have h3 : ‖act (circUnitary (circ D k)) (embedVec (fun x => padTo (wires D k) (D.gammaInCode x)) ψ) -
        embedVec (fun y => padTo (wires D k) (D.gammaIrrCode y))
          (WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ)))‖ ≤ (1 / 2 : ℝ) ^ k * ‖ψ‖ :=
      himp ψ
    calc ‖WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ))‖
        = ‖embedVec (fun y => padTo (wires D k) (D.gammaIrrCode y))
            (WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ)))‖ := h1.symm
      _ ≤ ‖act (circUnitary (circ D k)) (embedVec (fun x => padTo (wires D k) (D.gammaInCode x)) ψ)‖ +
            ‖act (circUnitary (circ D k)) (embedVec (fun x => padTo (wires D k) (D.gammaInCode x)) ψ) -
              embedVec (fun y => padTo (wires D k) (D.gammaIrrCode y))
                (WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ)))‖ := by
          let u := embedVec (fun y => padTo (wires D k) (D.gammaIrrCode y))
            (WithLp.toLp 2 ((agBlockMat D).mulVec (WithLp.ofLp ψ)))
          let v := act (circUnitary (circ D k)) (embedVec (fun x => padTo (wires D k) (D.gammaInCode x)) ψ)
          calc ‖u‖ = ‖v + (u - v)‖ := by rw [add_sub_cancel]
            _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le v (u - v)
            _ = ‖v‖ + ‖v - u‖ := by rw [norm_sub_rev]
      _ ≤ ‖ψ‖ + (1 / 2 : ℝ) ^ k * ‖ψ‖ := add_le_add h2 h3
      _ = (1 + (1 / 2 : ℝ) ^ k) * ‖ψ‖ := by ring
  have htend : Filter.Tendsto (fun k : ℕ => (1 + (1 / 2 : ℝ) ^ k) * ‖ψ‖) Filter.atTop (nhds ‖ψ‖) := by
    have h0 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add h0).mul (tendsto_const_nhds (x := ‖ψ‖)))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hle)


lemma totalA_hard_route_uniform_aux
    (hAG : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => D.gammaInCode) (fun D => D.gammaIrrCode)
      (fun D => Matrix.of fun out inp => if out.1 = inp.1 then D.AGamma inp.1 out.2 inp.2 else 0)) :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegHard D) => inCodeA D x.1)
      (fun D (y : OutRegHard D) => outCodeA D y.1)
      (fun D => (totalA D).submatrix Subtype.val Subtype.val) := by
  have hAG' : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => D.gammaInCode) (fun D => D.gammaIrrCode)
      (fun D => agBlockMat D) := hAG
  have h12 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegHard D) => inCodeA D x.1)
      (fun D => D.gammaIrrCode)
      (fun D => agBlockMat D * permMat (hardInMap D)) :=
    uniformlyImplementsOn_seq totalA_hard_in_uniform hAG' (fun D _ ψ =>
      norm_mulVec_le_of_iso (permMat (hardInMap D)) (permMat_iso _ (hardInMap_injective D)) ψ)
  have h123 : UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegHard D) => inCodeA D x.1)
      (fun D (y : OutRegHard D) => outCodeA D y.1)
      (fun D => permMat (hardOutMap D) * (agBlockMat D * permMat (hardInMap D))) :=
    uniformlyImplementsOn_seq h12 totalA_hard_out_uniform (fun D hq ψ => by
      have hmul : (agBlockMat D * permMat (hardInMap D)).mulVec (WithLp.ofLp ψ) =
          (agBlockMat D).mulVec ((permMat (hardInMap D)).mulVec (WithLp.ofLp ψ)) := by
        rw [Matrix.mulVec_mulVec]
      rw [hmul]
      let v : EuclideanSpace ℂ (D.Lab × Option D.Lab) :=
        WithLp.toLp 2 ((permMat (hardInMap D)).mulVec (WithLp.ofLp ψ))
      have h1 := norm_agBlock_le_of_hAG hAG' D hq v
      have h2 := norm_mulVec_le_of_iso (permMat (hardInMap D)) (permMat_iso _ (hardInMap_injective D)) ψ
      exact le_trans h1 h2)
  exact uniformlyImplementsOn_eq h123 (fun D hq => (totalA_hard_eq_mul D hq).symm)


end GL2QFT_TotalAHardRoute_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
  QAlgorithms QAlgorithms.Complexity GL2QFT_TotalAHardRoute_Aux in
theorem solution
    (hAG : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => D.gammaInCode) (fun D => D.gammaIrrCode)
      (fun D => Matrix.of fun out inp => if out.1 = inp.1 then D.AGamma inp.1 out.2 inp.2 else 0)) :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegHard D) => inCodeA D x.1)
      (fun D (y : OutRegHard D) => outCodeA D y.1)
      (fun D => (totalA D).submatrix Subtype.val Subtype.val) :=
  totalA_hard_route_uniform_aux hAG


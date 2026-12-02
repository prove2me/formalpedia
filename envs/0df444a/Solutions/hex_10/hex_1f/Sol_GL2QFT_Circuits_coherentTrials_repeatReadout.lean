-- Prove2me | solution 1 for GL2QFT.Circuits.coherentTrials_repeatReadout
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T17:23:32.402413+00:00
-- url     : https://prove2.me/submissions/6eab21dd-1249-4978-8366-9eacdf33574d

import Definitions.hex_f1.hex_53.Def_GL2QFT_Circuits_TrialBatch
import Theorems.hex_5d.hex_2c.Thm_GL2QFT_Circuits_coherentTrials_tensorError
import Theorems.hex_2d.hex_31.Thm_GL2QFT_Circuits_coherentTrials_batchAction
import Theorems.hex_56.hex_7d.Thm_GL2QFT_Circuits_coherentTrials_batchPrinter
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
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
namespace BatchProof
-- The trailing-padding identity is from the accepted cyclic QFT construction.
lemma pad_trailing {w : ℕ} (l m : ℕ) (s : Qubits w) :
    padTo m (Fin.append s (fun _ : Fin l => false)) = padTo m s := by
  funext i
  unfold padTo
  by_cases h : i.val < w
  · have he : i.val < w+l := by omega
    simp only [dif_pos h, dif_pos he]
    exact Fin.append_left s (fun _ : Fin l => false) ⟨i.val,h⟩
  · rw [dif_neg h]
    split_ifs with hb
    · let t : Fin l := ⟨i.val-w,by omega⟩
      have hidx : (⟨i.val,hb⟩ : Fin (w+l)) = Fin.natAdd w t := by
        apply Fin.ext
        change i.val = w + (i.val-w)
        omega
      rw [hidx, Fin.append_right]
    · rfl

-- The two zero frequency registers occupy a trailing suffix of the native input.
lemma input_pad {X : Type} {m : ℕ} (cx : X → Qubits m) (W N t : ℕ) [NeZero N] (x : X) :
    padTo t (trialIn cx W N x) = padTo t (cx x) := by
  have zz : zmodCode W N (0 : ZMod N) = fun _ => false := by funext j; simp [zmodCode]
  have zpair : Fin.append (zmodCode W N (0 : ZMod N)) (zmodCode W N (0 : ZMod N)) =
      fun _ => false := by
    rw [zz]
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Fin.append_left ..
    · exact Fin.append_right ..
  change padTo t (Fin.append (cx x) (Fin.append (zmodCode W N 0) (zmodCode W N 0))) = _
  rw [zpair,pad_trailing]

private lemma emb_basis {X : Type} [Fintype X] [DecidableEq X] {t : ℕ}
    (c : X → Qubits t) (x : X) : embedVec c (basis x) = basis (c x) := by
  apply WithLp.ofLp_injective
  funext y
  simp only [embedVec,WithLp.ofLp_toLp,basis,ket,EuclideanSpace.single_apply]
  rw [Finset.sum_eq_single x]
  · simp [eq_comm]
  · intro j _ hj
    simp [hj,Ne.symm hj]
  · simp

abbrev Triple (N : ℕ) := ZMod N × ZMod N × ZMod N

private def coord {N M : ℕ} : Outcomes N M ≃ (Fin M → Triple N) where
  toFun p i := (p.1 i,p.2.1 i,p.2.2 i)
  invFun v := (fun i => (v i).1,fun i => (v i).2.1,fun i => (v i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def tagVec {N : ℕ} [NeZero N] (A : ZMod N → ZMod N → ZMod N → ℂ) :
    EuclideanSpace ℂ (Triple N) := WithLp.toLp 2 fun p => A p.1 p.2.1 p.2.2

private def tagWord {m L : ℕ} (t W N : ℕ) (s : Qubits m) (label : ZMod N → Qubits L) :
    Triple N → Qubits t := fun p => block t W N s label p.1 p.2.1 p.2.2

private lemma one_basis {X : Type} [Fintype X] [DecidableEq X] {m L N : ℕ} [NeZero N]
    (cx : X → Qubits m) (W t : ℕ) (label : ZMod N → Qubits L) (A : X → ZMod N → ZMod N → ZMod N → ℂ)
    (x : X) :
    embedVec (fun y => padTo t (trialOut cx W N label y))
        (WithLp.toLp 2 ((trialMat A).mulVec (WithLp.ofLp (basis x)))) =
      push (tagWord t W N (cx x) label) (tagVec (A x)) := by
  apply WithLp.ofLp_injective
  funext y
  simp only [embedVec,push,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,
    basis,ket,EuclideanSpace.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Fintype.sum_prod_type,trialMat,Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · simp [tagWord,tagVec,block,trialOut,appendCode]
    repeat' (apply Finset.sum_congr rfl; intro i _)
    split_ifs with h <;> simp [h]
  · intro j _ hj
    simp [hj]
  · simp

private lemma tensor_push {N M : ℕ} [NeZero N] {R : Type} [Fintype R]
    (e : Triple N → R) (A : ZMod N → ZMod N → ZMod N → ℂ) :
    tensorArray M (push e (tagVec A)) =
      push (fun p : Outcomes N M => fun i => e (coord p i)) (productState A) := by
  classical
  apply WithLp.ofLp_injective
  funext q
  change (∏ i, ∑ b : Triple N, if e b=q i then A b.1 b.2.1 b.2.2 else 0) = _
  rw [Fintype.prod_sum, ← (coord (N := N) (M := M)).sum_comp]
  change (∑ p : Outcomes N M, ∏ i, if e (coord p i) = q i then _ else 0) = _
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : (fun i => e (coord p i)) = q
  · simp only [h,if_true]
    exact Finset.prod_congr rfl (fun i _ => if_pos (congrFun h i))
  · have hj : ∃ i, e (coord p i) ≠ q i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i,hi⟩ := hj
    simp only [h,if_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma push_expansion {I R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (e : I → R) (v : EuclideanSpace ℂ I) :
    push e v = ∑ i, v i • basis (e i) := by
  apply WithLp.ofLp_injective
  funext y
  simp [push,basis,ket,EuclideanSpace.single_apply,PiLp.smul_apply,
    Pi.single_apply,mul_ite,eq_comm]

private lemma apply_push {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    (J : EuclideanSpace ℂ K →ₗᵢ[ℂ] EuclideanSpace ℂ R) (e : I → K) (f : I → R)
    (h : ∀ i, J (basis (e i)) = basis (f i)) (v : EuclideanSpace ℂ I) :
    J (push e v) = push f v := by
  rw [push_expansion,push_expansion,map_sum]
  simp only [map_smul,h]

def precision (k M : ℕ) := 2*k+3+2*M

private lemma accumulated (k M : ℕ) :
    (M : ℝ)*2^M*(1/2:ℝ)^(precision k M) ≤ (1/2:ℝ)^(2*k+3) := by
  have hM : (M : ℝ) ≤ 2^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  have he : (2:ℝ)^M * 2^M * (1/2:ℝ)^(precision k M) = (1/2:ℝ)^(2*k+3) := by
    unfold precision
    rw [pow_add, two_mul M, pow_add]
    simp only [one_div,inv_pow]
    field_simp
    rw [pow_add,pow_two]
  rw [← he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) (by positivity)
end BatchProof

namespace BatchProof
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

-- The suffix parser is from the proved left-frame construction.
private def dropTrueT : Transducer where
  Q := Bool
  initial := false
  next q b := (q || !b, if q || !b then [b] else [])
  finish _ := []

private lemma dropTrueT_true (xs : List Bool) : dropTrueT.run true xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change [b] ++ dropTrueT.run true xs = b :: xs
      rw [ih]; rfl

private lemma dropTrueT_run (xs : List Bool) : dropTrueT.run false xs = xs.dropWhile id := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      cases b
      · change [false] ++ dropTrueT.run true xs = (false :: xs).dropWhile id
        rw [dropTrueT_true]
        simp
      · change [] ++ dropTrueT.run false xs = (true :: xs).dropWhile id
        rw [ih]
        simp

private def extractData (xs : Str) : Str :=
  (xs.reverse.tail.dropWhile id).reverse

private noncomputable def extractDataProgram : PolyProgram id id extractData :=
  let dp : PolyProgram id id (List.dropWhile id) :=
    dropTrueT.program.of_word (eb := id) (f := List.dropWhile id) dropTrueT_run
  ((PolyProgram.reverse.comp PolyProgram.tail).comp dp).comp PolyProgram.reverse

private lemma encBin_getLast (m : ℕ) : ∃ p, LocalHamiltonian.encBin m = p ++ [false] := by
  refine ⟨(Nat.bits m).flatMap (fun β => [true, β]) ++ [false], ?_⟩
  simp [LocalHamiltonian.encBin, List.append_assoc]

private lemma dropWhile_replicate_true (k : ℕ) (ys : List Bool) :
    (List.replicate k true ++ false :: ys).dropWhile id = false :: ys := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private lemma encData_ends_false (D : FieldData) : ∃ p, D.encData = p ++ [false] := by
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero D.hr.ne'
  let f := fun j => (List.range D.r).flatMap fun l =>
    LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l)
  have hrange2 : List.range 2 = [0, 1] := by decide
  have hrangeR : List.range D.r = List.range r' ++ [r'] := by
    rw [hr', List.range_succ]
  obtain ⟨p0, hp0⟩ := encBin_getLast (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) r')
  have hlast : f 1 = ((List.range r').flatMap fun l =>
      LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) l)) ++ p0 ++ [false] := by
    dsimp [f]
    rw [hrangeR, List.flatMap_append, List.flatMap_singleton, hp0, List.append_assoc]
  refine ⟨LocalHamiltonian.encBin D.p ++ LocalHamiltonian.encBin D.r ++
      ((List.range (D.r + 1)).flatMap fun j => LocalHamiltonian.encBin (D.f.coeff j).val) ++
      ((List.range 3).flatMap fun j =>
        (List.range D.r).flatMap fun l => LocalHamiltonian.encBin (D.digit (D.F.coeff j) l)) ++
      f 0 ++ ((List.range r').flatMap fun l =>
        LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) l)) ++ p0, ?_⟩
  change LocalHamiltonian.encBin D.p ++ LocalHamiltonian.encBin D.r ++
      ((List.range (D.r + 1)).flatMap fun j => LocalHamiltonian.encBin (D.f.coeff j).val) ++
      ((List.range 3).flatMap fun j =>
        (List.range D.r).flatMap fun l => LocalHamiltonian.encBin (D.digit (D.F.coeff j) l)) ++
      ((List.range 2).flatMap f) = _
  rw [hrange2, List.flatMap_cons, List.flatMap_singleton, hlast]
  simp only [List.append_assoc]

private lemma extractData_encData (D : FieldData) (k : ℕ) :
    extractData (D.encData ++ encNat k) = D.encData := by
  obtain ⟨p, hp⟩ := encData_ends_false D
  rw [hp]
  simp only [extractData, encNat, List.append_assoc, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.reverse_replicate, List.cons_append, List.tail_cons]
  rw [dropWhile_replicate_true k p.reverse]
  simp


private def countK (s : Str) : Str :=
  let tail := s.reverse.tail
  tail.take (tail.findIdx Bool.not)

private lemma countK_eq (D : FieldData) (k : ℕ) :
    countK (D.encData ++ encNat k) = List.replicate k true := by
  obtain ⟨p,hp⟩ := encData_ends_false D
  have stop (n : ℕ) (b : Str) : (List.replicate n true ++ false :: b).findIdx Bool.not = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,List.findIdx_cons,ih]
  simp [countK,hp,encNat,List.reverse_append,List.append_assoc,stop]

private def request (fm : Str → Str) (s : Str) : Str :=
  let k := countK s
  let m := (fm s).reverse.tail.reverse
  extractData s ++ k ++ k ++ m ++ m ++ [true,true,true,false]

private lemma request_eq {P : FieldData → Prop} (M : FieldData → ℕ → ℕ) (fm : Str → Str)
    (h : ∀ D, P D → ∀ k, fm (D.encData ++ encNat k) = encNat (M D k)) (D : FieldData) (hD : P D) (k : ℕ) :
    request fm (D.encData ++ encNat k) = D.encData ++ encNat (precision k (M D k)) := by
  have hu (n : ℕ) : (encNat n).reverse.tail.reverse = List.replicate n true := by
    simp [encNat,List.reverse_append]
  rw [request,extractData_encData,countK_eq,h D hD,hu]
  rw [show precision k (M D k) = (k+k)+(M D k+M D k)+3 by unfold precision; omega]
  simp only [encNat,List.replicate_add,List.append_assoc]
  rfl

private lemma print_from {P : FieldData → Prop} (m W : FieldData → ℕ) (M t d : FieldData → ℕ → ℕ)
    (c : ∀ D k,List (Instr (t D k))) (r : ∀ D k,List (Instr (d D k)))
    (hm : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (m D))
    (hw : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData++encNat k)=encNat (M D k))
    (hc : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData++encNat k)=encNat (t D k)++encLayer (c D k))
    (hr : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData++encNat k)=encNat (d D k)++encLayer (r D k)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      let a := precision k (M D k)
      f (D.encData++encNat k)=encNat (wires (m D) (W D) (M D k) (t D a) (d D k)) ++
        encLayer (circuit (m D) (W D) (M D k) (c D a) (r D k)) := by
  obtain ⟨g,hg,hge⟩ := coherentTrials_batchPrinter
  obtain ⟨mx,hmx,hmxe⟩ := hm
  obtain ⟨wx,hwx,hwxe⟩ := hw
  obtain ⟨rs,hrs,hrse⟩ := hM
  obtain ⟨ct,hct,hcte⟩ := hc
  obtain ⟨dd,hdd,hdde⟩ := hr
  let input := fun s : Str => (mx (extractData s),wx (extractData s),rs s,ct (request rs s),dd s)
  have he : Poly extractData := ⟨(BooleanLists.unpackProgram.comp extractDataProgram).comp BooleanLists.packProgram⟩
  have rev : Poly (List.reverse : Str → Str) := QMCNumericRuntime.parser_reverse_poly
  have hcK : Poly countK := by
    let tail := fun s : Str => s.reverse.tail
    have hh : Poly tail := Poly.comp Poly.list_tail rev
    exact Poly.comp (f := fun z : Str × ℕ => z.1.take z.2)
      (g := fun s : Str => (tail s,(tail s).findIdx Bool.not)) QMCNumericRuntime.parser_take_poly
      (Poly.pair hh (Poly.list_findIdx (Poly.comp Poly.bool_not Poly.snd) hh))
  have app {α : Type} [Coding α] {a b : α → Str} (ha : Poly a) (hb : Poly b) :
      Poly (fun x => a x++b x) := Poly.comp Poly.list_append (Poly.pair ha hb)
  have hrep := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hrs
  have hrt := Poly.comp rev (Poly.comp Poly.list_tail (Poly.comp rev hrep))
  have hreq : Poly (request rs) :=
    app (app (app (app (app he hcK) hcK) hrt) hrt) (Automatic.Poly.const _)
  have hinput : Poly input := Poly.pair (Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hmx) he)
    (Poly.pair (Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hwx) he)
      (Poly.pair hrep (Poly.pair (Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hct) hreq)
        (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hdd))))
  have ⟨prog⟩ := Poly.comp hg hinput
  refine ⟨fun s => g (input s),⟨((BooleanLists.packProgram.comp prog).comp BooleanLists.unpackProgram).stock⟩,?_⟩
  intro D hD k
  dsimp only [input]
  rw [extractData_encData,hmxe D hD,hwxe D hD,hrse D hD,request_eq M rs hrse D hD,hcte D hD,hdde D hD,hge]

private def B (D : FieldData) (k : ℕ) := Nat.log 2 D.q + k + 2
private def Fits (P : FieldData → Prop) (f : FieldData → ℕ → ℕ) : Prop :=
  ∃ e : ℕ, ∀ D, P D → ∀ k, f D k ≤ (B D k)^e
private lemma twoB (D : FieldData) (k : ℕ) : 2 ≤ B D k := by unfold B; omega
private lemma const_le (n : ℕ) (D : FieldData) (k : ℕ) : n ≤ (B D k)^n :=
  (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left (twoB D k) _)
private lemma constant {P : FieldData → Prop} (n : ℕ) : Fits P (fun _ _ => n) :=
  ⟨n,fun D _ k => const_le n D k⟩
private lemma dominated {P : FieldData → Prop} {f g : FieldData → ℕ → ℕ}
    (hg : Fits P g) (h : ∀ D, P D → ∀ k, f D k ≤ g D k) : Fits P f := by
  obtain ⟨a,ha⟩ := hg
  exact ⟨a,fun D hp k => (h D hp k).trans (ha D hp k)⟩
private lemma addFits {P : FieldData → Prop} {f g : FieldData → ℕ → ℕ}
    (hf : Fits P f) (hg : Fits P g) : Fits P (fun D k => f D k + g D k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun D hD k => ?_⟩
  let p := (B D k)^(max a b)
  have hB := twoB D k
  have h1 : f D k ≤ p := (ha D hD k).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have h2 : g D k ≤ p := (hb D hD k).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  calc
    f D k+g D k ≤ p*2 := by omega
    _ ≤ p*(B D k) := Nat.mul_le_mul_left _ hB
    _ = _ := (pow_succ ..).symm
private lemma mulFits {P : FieldData → Prop} {f g : FieldData → ℕ → ℕ}
    (hf : Fits P f) (hg : Fits P g) : Fits P (fun D k => f D k * g D k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b, fun D hD k => (Nat.mul_le_mul (ha D hD k) (hb D hD k)).trans_eq (pow_add ..).symm⟩
private lemma powFits {P : FieldData → Prop} {f : FieldData → ℕ → ℕ} (hf : Fits P f)
    (b : ℕ) : Fits P (fun D k => (f D k)^b) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*b, fun D hD k => (Nat.pow_le_pow_left (ha D hD k) _).trans_eq (pow_mul ..).symm⟩
private lemma givenFits {P : FieldData → Prop} {f : FieldData → ℕ → ℕ}
    (h : ∃ a : ℕ, ∀ D, P D → ∀ k, f D k ≤ a*(B D k)^a) : Fits P f := by
  obtain ⟨a,ha⟩ := h
  have p : Fits P B := ⟨1,by simp⟩
  exact dominated (mulFits (constant a) (powFits p a)) ha

private lemma emit_bound {t d : ℕ} (T : ℕ) (c : List (Instr t)) (r : List (Instr d)) (p : Piece) :
    (emit T c r p).length ≤ c.length+r.length+1 := by
  unfold emit place
  split_ifs <;> simp [mapCirc] <;> omega
private lemma flatBound {α β : Type} (xs : List α) (f : α → List β) (n : ℕ) (h : ∀ x,(f x).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; linarith [h a]
private lemma plan_len (m W M t : ℕ) :
    (plan m W M t).length = M*(m+1+2*W)+1+3*W := by
  simp [plan,copies,List.length_flatMap,Function.comp_def]
  ring
private lemma raw_bound {t d : ℕ} (m W M : ℕ) (c : List (Instr t)) (r : List (Instr d)) :
    (circuit m W M c r).length ≤ (M*(m+1+2*W)+1+3*W)*(c.length+r.length+1) := by
  rw [←plan_len m W M t]
  exact flatBound _ _ _ (emit_bound _ c r)

private lemma count_bound {P : FieldData → Prop} {m W : FieldData → ℕ} {M t d : FieldData → ℕ → ℕ}
    (c : ∀ D k, List (Instr (t D k))) (r : ∀ D k,List (Instr (d D k)))
    (hm : ∃ a : ℕ, ∀ D, P D → m D ≤ a*(Nat.log 2 D.q+2)^a)
    (hW : ∃ a : ℕ, ∀ D, P D → W D ≤ a*(Nat.log 2 D.q+2)^a)
    (hM : ∃ a : ℕ, ∀ D, P D → ∀ k, M D k ≤ a*(B D k)^a)
    (hc : ∃ a : ℕ, ∀ D, P D → ∀ k, (c D k).length ≤ a*(B D k)^a)
    (hr : ∃ a : ℕ, ∀ D, P D → ∀ k, (r D k).length ≤ a*(B D k)^a) :
    ∃ a : ℕ, ∀ D, P D → ∀ k,
      (circuit (m D) (W D) (M D k) (c D (precision k (M D k))) (r D k)).length ≤ a*(B D k)^a := by
  have fixed (F : FieldData → ℕ) (hf : ∃ a : ℕ, ∀ D, P D → F D ≤ a*(Nat.log 2 D.q+2)^a) :
      Fits P (fun D _ => F D) := by
    obtain ⟨a,ha⟩ := hf
    exact givenFits ⟨a,fun D hp k => (ha D hp).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show Nat.log 2 D.q+2 ≤ B D k by unfold B; omega) _))⟩
  have mx := fixed m hm
  have wx := fixed W hW
  have reps := givenFits hM
  have kk : Fits P (fun _ k => k) := ⟨1,by intro D _ k; simp [B]; omega⟩
  have ll : Fits P (fun D _ => Nat.log 2 D.q) := ⟨1,by intro D _ k; simp [B]; omega⟩
  have prec := addFits (addFits (mulFits (constant 2) kk) (constant 3)) (mulFits (constant 2) reps)
  obtain ⟨b,hb⟩ := hc
  have trial : Fits P (fun D k => (c D (precision k (M D k))).length) :=
    dominated (mulFits (constant b) (powFits (addFits (addFits ll prec) (constant 2)) b))
      (fun D hD k => hb D hD _)
  have num := addFits (addFits (mulFits reps (addFits (addFits mx (constant 1)) (mulFits (constant 2) wx)))
    (constant 1)) (mulFits (constant 3) wx)
  obtain ⟨e,he⟩ := dominated (mulFits num (addFits (addFits trial (givenFits hr)) (constant 1)))
     (fun D _ k => raw_bound (m D) (W D) (M D k) (c D (precision k (M D k))) (r D k))
  refine ⟨e+1,fun D hD k => (he D hD k).trans ?_⟩
  have hB := twoB D k
  exact (Nat.pow_le_pow_right (by omega) (Nat.le_succ e)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
end BatchProof

open BatchProof

theorem solution
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX L : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (label : ∀ D, ZMod (N D) → Qubits (L D))
    (hcx : ∀ D, P D → Function.Injective (cx D))
    (hlab : ∀ D, P D → Function.Injective (label D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (width : ∀ F ∈ [mX, L, W], ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ D, P D → f D.encData = encNat (F D))
    (bound : ∀ F ∈ [mX, L, W], ∃ c : ℕ, ∀ D, P D → F D ≤ c * (Nat.log 2 D.q + 2)^c)
    (M : FieldData → ℕ → ℕ)
    (hfM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData ++ encNat k) = encNat (M D k))
    (hMbnd : ∃ c : ℕ, ∀ D, P D → ∀ k, M D k ≤ c * (Nat.log 2 D.q + k + 2)^c)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (hdecode : HasDecoder P N W M decode)
    (A : ∀ D, X D → ZMod (N D) → ZMod (N D) → ZMod (N D) → ℂ)
    (htrial : UniformlyImplementsOn P (fun D => trialIn (cx D) (W D) (N D))
      (fun D => trialOut (cx D) (W D) (N D) (label D)) (fun D => trialMat (A D))) :
    ∃ (w : FieldData → ℕ → ℕ) (c : ∀ D k, List (Instr (w D k)))
      (u : ∀ D k, EuclideanSpace ℂ (Qubits (w D k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits (w D k)))
      (hw : ∀ D, P D → ∀ k, mX D ≤ w D k ∧ W D ≤ w D k),
      (∀ D, P D → ∀ k v, u D k v = act (circUnitary (c D k)) v) ∧
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
        f (D.encData ++ encNat k) = encNat (w D k) ++ encLayer (c D k)) ∧
      (∃ a : ℕ, ∀ D, P D → ∀ k, (c D k).length ≤ a * (Nat.log 2 D.q + k + 2)^a) ∧
      (∀ D (hD : P D) (k : ℕ) (x : X D), ∃ pack : Outcomes (N D) (M D k) ↪ Qubits (w D k),
        (∀ p, readOut (hw D hD k).2 (pack p) =
          word (W D) (decode (N D) (W D) (transcript p.1 p.2.1))) ∧
        ‖u D k (basis (padTo (w D k) (cx D x))) -
          push pack (productState (M := M D k) (A D x))‖ ≤ (1/2 : ℝ)^(2*k+3)) := by
  classical
  obtain ⟨anc,fr,cr,lr,hpr,_,hr⟩ := hdecode
  let d := fun D k => (2*M D k+1)*W D+anc D k
  let r : ∀ D k, List (Instr (d D k)) :=
    fun D k => if h : P D then (hr D h k).choose else []
  have hdec (D : FieldData) (hD : P D) (k : ℕ) :
      fr (D.encData++encNat k) = encNat (d D k) ++ encLayer (r D k) ∧
      (r D k).length ≤ lr*(B D k)^lr ∧ DecoderAction (N D) (W D) (M D k) (anc D k) decode (r D k) := by
    simp only [r,dif_pos hD,d,B,DecoderAction]
    obtain ⟨h1,h2,h3⟩ := (hr D hD k).choose_spec
    refine ⟨h1,h2,?_⟩
    intro q hz hv
    exact h3 q hz hv
  obtain ⟨t,c,fc,cc,hpc,hprint,hlen,himpl⟩ := htrial
  let a := fun D k => precision k (M D k)
  let T := fun D k => wires (mX D) (W D) (M D k) (t D (a D k)) (d D k)
  let gates := fun D k => circuit (mX D) (W D) (M D k) (c D (a D k)) (r D k)
  have hw (D : FieldData) (_ : P D) (k : ℕ) : mX D ≤ T D k ∧ W D ≤ T D k := by
    dsimp [T,wires,start]
    omega
  refine ⟨T,gates,fun D k => BatchNativeUnitary.equiv (gates D k),hw,fun _ _ _ _ => rfl,?_,?_,?_⟩
  · exact print_from mX W M t d c r (width _ (by simp)) (width _ (by simp)) hfM
      ⟨_,hpc,hprint⟩ ⟨_,hpr,fun D hD k => (hdec D hD k).1⟩
  · exact count_bound c r (bound _ (by simp)) (bound _ (by simp)) hMbnd
      ⟨cc,hlen⟩ ⟨lr,fun D hD k => (hdec D hD k).2.1⟩
  · intro D hD k x
    let s := cx D x
    obtain ⟨_,ht,hit⟩ := himpl D hD (a D k)
    obtain ⟨U,hU,H⟩ := coherentTrials_batchAction (mX D) (W D) (M D k) (t D (a D k)) (L D)
      (N D) (anc D k) (hN D hD).2.le ht (label D) (hlab D hD) decode (c D (a D k)) (r D k)
      (hdec D hD k).2.2
    obtain ⟨J,pack,hactual,htags,hwords⟩ := H s
    refine ⟨pack,hwords,?_⟩
    let e := tagWord (t D (a D k)) (W D) (N D) s (label D)
    let v := act (circUnitary (c D (a D k))) (basis (padTo (t D (a D k)) s))
    let z := push e (tagVec (A D x))
    have hclose : ‖v-z‖ ≤ (1/2:ℝ)^(a D k) := by
      have hh := hit (basis x)
      rw [emb_basis,input_pad,one_basis] at hh
      rw [show ‖basis x‖ = 1 by simp [basis,ket], mul_one] at hh
      exact hh
    have hv : ‖v‖ ≤ 1 := by
      dsimp [v]
      rw [act_norm_of_mem_unitaryGroup (BatchNativeUnitary.circUnitary_mem_unitaryGroup _)]
      simp [basis,ket]
    have hz : ‖z‖ ≤ 2 := by
      have h := norm_le_insert' z v
      rw [norm_sub_rev] at h
      have eps : (1/2:ℝ)^(a D k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have htarget : J (tensorArray (M D k) z) = push pack (productState (A D x)) := by
      dsimp only [z]
      rw [tensor_push]
      exact apply_push J _ pack htags _
    rw [BatchNativeUnitary.equiv_apply,←hU,hactual,←htarget,←map_sub,J.norm_map]
    exact (coherentTrials_tensorError (M D k) v z hv hz).trans
      ((mul_le_mul_of_nonneg_left hclose (by positivity)).trans (accumulated k (M D k)))

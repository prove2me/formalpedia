-- Prove2me | solution 1 for GL2QFT.Circuits.sk_uniform_u2
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T17:51:30.432996+00:00
-- url     : https://prove2.me/submissions/52eaa43e-7c43-4b4f-b846-bb20eff6bd8d

import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators
import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_1e.hex_43.Thm_SKAlgorithm_Qudit_base_case
import Theorems.hex_94.hex_32.Thm_SKAlgorithm_Qudit_recursion_invariant
import Theorems.hex_af.hex_08.Thm_QuantumMaxCutEnergy_tm2_of_polyprogram
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_e0.hex_4f.Thm_GL2QFT_Circuits_sk_cliffordT_isInstructionSet
import Theorems.hex_9a.hex_6b.Thm_GL2QFT_Circuits_sk_gc_poly_spec
import Theorems.hex_df.hex_0a.Thm_GL2QFT_Circuits_sk_u2_approx_decomp

set_option autoImplicit false

noncomputable section

open Classical
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity SKAlgorithm.Qudit

namespace GL2QFT_SK_Sec1

/-! ### 1.1 Equivalences and Quaternions -/

def bEquiv : Fin 2 ≃ Bool where
  toFun i := i == 1
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun b _ := b
  left_inv b := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def fqEquiv : Fin 2 ≃ Qubits 1 := bEquiv.trans q1Equiv.symm

def toFin2 (M : Matrix (Qubits 1) (Qubits 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.submatrix fqEquiv fqEquiv

def ofFin2 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  A.submatrix fqEquiv.symm fqEquiv.symm

lemma toFin2_mul (M N : Matrix (Qubits 1) (Qubits 1) ℂ) :
    toFin2 (M * N) = toFin2 M * toFin2 N := by
  ext i j
  simp only [toFin2, Matrix.mul_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv fqEquiv _ _ fun _ => rfl).symm

lemma toFin2_one : toFin2 (1 : Matrix (Qubits 1) (Qubits 1) ℂ) = 1 := by
  ext i j
  simp [toFin2, Matrix.one_apply, fqEquiv.apply_eq_iff_eq]

@[ext]
structure Quat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def quatMat (q : Quat) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.w : ℂ) - (q.z : ℂ) * Complex.I, -(q.y : ℂ) - (q.x : ℂ) * Complex.I;
     (q.y : ℂ) - (q.x : ℂ) * Complex.I, (q.w : ℂ) + (q.z : ℂ) * Complex.I]

def quatMul (a b : Quat) : Quat :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

def quatConj (a : Quat) : Quat := ⟨a.w, -a.x, -a.y, -a.z⟩
def quatSub (a b : Quat) : Quat := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩
def quatNormSq (a : Quat) : ℝ := a.w ^ 2 + a.x ^ 2 + a.y ^ 2 + a.z ^ 2

lemma quatNormSq_nonneg (a : Quat) : 0 ≤ quatNormSq a := by
  unfold quatNormSq; positivity

lemma quatNormSq_mul (a b : Quat) : quatNormSq (quatMul a b) = quatNormSq a * quatNormSq b := by
  unfold quatNormSq quatMul; ring

lemma quatNormSq_conj (a : Quat) : quatNormSq (quatConj a) = quatNormSq a := by
  unfold quatNormSq quatConj; ring

lemma quatMat_sub (a b : Quat) : quatMat (quatSub a b) = quatMat a - quatMat b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat, quatSub] <;> ring

private lemma mat2_mul (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_eq_quatMat (a b c d : ℂ) (q : Quat)
    (h00 : a = (q.w : ℂ) - (q.z : ℂ) * Complex.I)
    (h01 : b = -(q.y : ℂ) - (q.x : ℂ) * Complex.I)
    (h10 : c = (q.y : ℂ) - (q.x : ℂ) * Complex.I)
    (h11 : d = (q.w : ℂ) + (q.z : ℂ) * Complex.I) :
    !![a, b; c, d] = quatMat q := by
  subst h00 h01 h10 h11; rfl

private lemma quatMat_real (r : ℝ) :
    quatMat ⟨r, 0, 0, 0⟩ = Matrix.diagonal (fun _ => (r : ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]

lemma quatMat_mul (a b : Quat) : quatMat (quatMul a b) = quatMat a * quatMat b := by
  dsimp only [quatMat]
  rw [mat2_mul]
  symm
  apply mat2_eq_quatMat <;> dsimp only [quatMul] <;> push_cast <;> ring_nf <;> rw [Complex.I_sq] <;> ring

lemma quatMat_conj (a : Quat) : quatMat (quatConj a) = (quatMat a).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, quatConj, Matrix.conjTranspose_apply]

lemma quatMat_conj_mul_self (a : Quat) :
    (quatMat a).conjTranspose * quatMat a = Matrix.diagonal (fun _ => (quatNormSq a : ℂ)) := by
  rw [← quatMat_conj, ← quatMat_mul,
    show quatMul (quatConj a) a = ⟨quatNormSq a, 0, 0, 0⟩ by
      ext <;> dsimp only [quatMul, quatConj, quatNormSq] <;> ring,
    quatMat_real]

lemma quatMat_mul_conj (a : Quat) :
    quatMat a * (quatMat a).conjTranspose = Matrix.diagonal (fun _ => (quatNormSq a : ℂ)) := by
  rw [← quatMat_conj, ← quatMat_mul,
    show quatMul a (quatConj a) = ⟨quatNormSq a, 0, 0, 0⟩ by
      ext <;> dsimp only [quatMul, quatConj, quatNormSq] <;> ring,
    quatMat_real]

lemma quatMat_det (a : Quat) : Matrix.det (quatMat a) = (quatNormSq a : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [quatMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, quatNormSq]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma quatMat_mem_su (a : Quat) (ha : quatNormSq a = 1) :
    quatMat a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change quatMat a * (quatMat a).conjTranspose = 1
    rw [quatMat_mul_conj, ha]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [quatMat_det, ha]; simp

def quatSU (a : Quat) (ha : quatNormSq a = 1) : SU 2 :=
  ⟨quatMat a, quatMat_mem_su a ha⟩

private lemma quatSU_congr {a b : Quat} {ha : quatNormSq a = 1} {hb : quatNormSq b = 1}
    (h : a = b) : quatSU a ha = quatSU b hb := by
  subst h; rfl

lemma quatSU_one : quatSU ⟨1, 0, 0, 0⟩ (by simp [quatNormSq]) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatSU, quatMat]

lemma quatSU_mul (a b : Quat) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1)
    (hab : quatNormSq (quatMul a b) = 1) :
    quatSU a ha * quatSU b hb = quatSU (quatMul a b) hab := by
  ext i j; simp [quatSU, quatMat_mul]

lemma quatSU_inv (a : Quat) (ha : quatNormSq a = 1) (hac : quatNormSq (quatConj a) = 1) :
    (quatSU a ha)⁻¹ = quatSU (quatConj a) hac := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  have h : (quatSU a ha * quatSU (quatConj a) hac : SU 2) = 1 := by
    ext r c
    change (quatMat a * quatMat (quatConj a)) r c = (1 : Matrix (Fin 2) (Fin 2) ℂ) r c
    rw [quatMat_conj, quatMat_mul_conj, ha]
    fin_cases r <;> fin_cases c <;> simp
  exact congrFun (congrFun (congrArg Subtype.val h) i) j

lemma specNorm_quatMat (a : Quat) : specNorm (quatMat a) = Real.sqrt (quatNormSq a) := by
  unfold specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  have hmul : ‖quatMat a‖ * ‖quatMat a‖ = quatNormSq a := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, quatMat_conj_mul_self, Matrix.l2_opNorm_diagonal]
    have hnn : 0 ≤ quatNormSq a := quatNormSq_nonneg a
    rw [Pi.norm_def]
    simp only [Finset.sup_const (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)]
    change ((‖((quatNormSq a : ℝ) : ℂ)‖₊ : ℝ) : ℝ) = quatNormSq a
    simp only [coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [← Real.sqrt_sq (norm_nonneg (quatMat a)), sq, hmul]

lemma opDist_quatSU (a b : Quat) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1) :
    opDist (quatSU a ha) (quatSU b hb) = Real.sqrt (quatNormSq (quatSub a b)) := by
  unfold opDist quatSU
  rw [← quatMat_sub, specNorm_quatMat]

lemma opDist_self (A : SU 2) : opDist A A = 0 := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [sub_self, norm_zero]

lemma opDist_symm (A B : SU 2) : opDist A B = opDist B A := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [← neg_sub, norm_neg]

lemma opDist_triangle (A B C : SU 2) : opDist A C ≤ opDist A B + opDist B C := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

def suToQuat (U : SU 2) : Quat :=
  ⟨(U.1 0 0).re, -(U.1 0 1).im, -(U.1 0 1).re, -(U.1 0 0).im⟩

lemma suToQuat_mat (U : SU 2) : quatMat (suToQuat U) = U.1 := by
  have h1 : U.1.conjTranspose * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2.1
  have hdet : Matrix.det U.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have h2 : U.1 * Matrix.adjugate U.1 = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  have hadj : U.1.conjTranspose = Matrix.adjugate U.1 := by
    calc U.1.conjTranspose = U.1.conjTranspose * 1 := (Matrix.mul_one _).symm
      _ = U.1.conjTranspose * (U.1 * Matrix.adjugate U.1) := by rw [h2]
      _ = (U.1.conjTranspose * U.1) * Matrix.adjugate U.1 := by rw [Matrix.mul_assoc]
      _ = 1 * Matrix.adjugate U.1 := by rw [h1]
      _ = Matrix.adjugate U.1 := Matrix.one_mul _
  have h00 : U.1 1 1 = star (U.1 0 0) := by
    have h := congrFun (congrFun hadj 0) 0
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using h.symm
  have h10 : U.1 1 0 = -star (U.1 0 1) := by
    have h := congrFun (congrFun hadj 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have := congrArg star h
    simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatMat, suToQuat, h10, h00]

lemma suToQuat_normSq (U : SU 2) : quatNormSq (suToQuat U) = 1 := by
  have hdet : Matrix.det U.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have hd : (quatNormSq (suToQuat U) : ℂ) = 1 := by
    rw [← quatMat_det, suToQuat_mat, hdet]
  exact Complex.ofReal_injective (by simpa using hd)

lemma suToQuat_eq (U : SU 2) : quatSU (suToQuat U) (suToQuat_normSq U) = U := by
  ext i j; exact congrFun (congrFun (suToQuat_mat U) i) j

lemma suToQuat_quatSU (q : Quat) (hq : quatNormSq q = 1) : suToQuat (quatSU q hq) = q := by
  ext <;> simp [suToQuat, quatSU, quatMat]

lemma specNorm_su (U : SU 2) : specNorm (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← suToQuat_mat U, specNorm_quatMat, suToQuat_normSq U, Real.sqrt_one]

lemma opDist_mul_le (A B C D : SU 2) :
    opDist (A * B) (C * D) ≤ opDist A C + opDist B D := by
  unfold opDist
  have heq : ((A * B : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) - (C * D : SU 2) =
      ((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B + C * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D) := by
    change (A.1 * B.1 - C.1 * D.1) = (A.1 - C.1) * B.1 + C.1 * (B.1 - D.1)
    rw [sub_mul, mul_sub]; abel
  unfold specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [heq]
  have h1 := norm_add_le
    (((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B)
    ((C : Matrix (Fin 2) (Fin 2) ℂ) * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D))
  have h2 : ‖((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B‖ ≤
      ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - C‖ * ‖(B : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    Matrix.l2_opNorm_mul _ _
  have h3 : ‖(C : Matrix (Fin 2) (Fin 2) ℂ) * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D)‖ ≤
      ‖(C : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(B : Matrix (Fin 2) (Fin 2) ℂ) - D‖ :=
    Matrix.l2_opNorm_mul _ _
  have hB : ‖(B : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := specNorm_su B
  have hC : ‖(C : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := specNorm_su C
  rw [hB, mul_one] at h2
  rw [hC, one_mul] at h3
  linarith

lemma opDist_pow_le (A B : SU 2) (m : ℕ) : opDist (A ^ m) (B ^ m) ≤ m * opDist A B := by
  induction m with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      rw [opDist_self]
  | succ m ih =>
      rw [pow_succ, pow_succ]
      have h := opDist_mul_le (A ^ m) A (B ^ m) B
      push_cast
      linarith

/-! ### 1.2 Explicit 6-gate instruction set over Clifford+T -/

def gateWord : Fin 6 → List (Instr 1)
  | 0 => [.s 0, .x 0, .s 0]
  | 1 => [.s 0, .s 0, .s 0, .x 0, .s 0, .s 0, .s 0]
  | 2 => [.s 0, .s 0, .s 0, .x 0, .s 0, .x 0]
  | 3 => [.s 0, .x 0, .s 0, .s 0, .s 0, .x 0]
  | 4 => [.h 0, .t 0, .t 0, .t 0, .t 0, .t 0, .t 0, .t 0, .h 0, .t 0]
  | 5 => [.t 0, .t 0, .t 0, .t 0, .t 0, .t 0, .t 0, .h 0, .t 0, .h 0]

def gateQuat : Fin 6 → Quat
  | 0 => ⟨0, -1, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 0, -1⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨(2 + Real.sqrt 2) / 4, -Real.sqrt 2 / 4, (Real.sqrt 2 - 2) / 4, Real.sqrt 2 / 4⟩
  | 5 => ⟨(2 + Real.sqrt 2) / 4, Real.sqrt 2 / 4, (2 - Real.sqrt 2) / 4, -Real.sqrt 2 / 4⟩

lemma gateQuat_normSq (i : Fin 6) : quatNormSq (gateQuat i) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; ring_nf; rw [h2]; norm_num
  · dsimp only [gateQuat, quatNormSq]; ring_nf; rw [h2]; norm_num

def gateSU (i : Fin 6) : SU 2 := quatSU (gateQuat i) (gateQuat_normSq i)

def G : Finset (SU 2) := Finset.image gateSU Finset.univ

lemma gateSU_mem_G (i : Fin 6) : gateSU i ∈ G :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma gateSU_inv_eq (i : Fin 6) :
    (gateSU i)⁻¹ = match i with
      | 0 => gateSU 1 | 1 => gateSU 0 | 2 => gateSU 3 | 3 => gateSU 2
      | 4 => gateSU 5 | 5 => gateSU 4 := by
  have hconj : ∀ j : Fin 6, quatConj (gateQuat j) = gateQuat (match j with
      | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4) := by
    intro j
    fin_cases j
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · refine Quat.ext rfl (by dsimp only [quatConj, gateQuat]; ring)
        (by dsimp only [quatConj, gateQuat]; ring) (by dsimp only [quatConj, gateQuat]; ring)
    · refine Quat.ext rfl (by dsimp only [quatConj, gateQuat]; ring)
        (by dsimp only [quatConj, gateQuat]; ring) (by dsimp only [quatConj, gateQuat]; ring)
  have hc := (quatNormSq_conj (gateQuat i)).trans (gateQuat_normSq i)
  fin_cases i <;>
    exact (quatSU_inv _ (gateQuat_normSq _) hc).trans (quatSU_congr (hconj _))

lemma circUnitary_cons1 (g : Instr 1) (cs : List (Instr 1)) :
    circUnitary (g :: cs) = circUnitary cs * circUnitary [g] := by
  simp [circUnitary, Circuit.unitary, List.reverse_cons, List.prod_append]

lemma toFin2_circUnitary_nil : toFin2 (circUnitary ([] : List (Instr 1))) = 1 := by
  simp [circUnitary, Circuit.unitary, toFin2_one]

lemma toFin2_circUnitary_cons (g : Instr 1) (cs : List (Instr 1)) :
    toFin2 (circUnitary (g :: cs)) = toFin2 (circUnitary cs) * toFin2 (circUnitary [g]) := by
  rw [circUnitary_cons1, toFin2_mul]

private def h2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ);
     ((Real.sqrt 2 / 2 : ℝ) : ℂ), -((Real.sqrt 2 / 2 : ℝ) : ℂ)]

private def s2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.I]

private def t2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I]

private def x2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

lemma inv_sqrt2_eq : (Real.sqrt 2 : ℂ)⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  symm
  calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 := by push_cast; ring
    _ = 1 := by rw [h2]; norm_num

lemma exp_pi_div_four :
    Complex.exp (Complex.I * Real.pi / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

private lemma range_wire1_univ : ∀ a : Fin 1, a ∈ Set.range (wire1 (0 : Fin 1)) := fun a =>
  ⟨0, Subsingleton.elim _ a⟩

lemma toFin2_h0 : toFin2 (circUnitary [.h 0]) = h2Mat := by
  ext i j
  simp only [toFin2, circUnitary, Circuit.unitary, instrApp, embedOp, Gate.ofMatrix1,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.submatrix_apply, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd (range_wire1_univ a) ha)]
  fin_cases i <;> fin_cases j <;>
    simp [wire1, fqEquiv, bEquiv, q1Equiv, hadamard, h2Mat, inv_sqrt2_eq]

lemma toFin2_s0 : toFin2 (circUnitary [.s 0]) = s2Mat := by
  ext i j
  simp only [toFin2, circUnitary, Circuit.unitary, instrApp, embedOp, Gate.ofMatrix1,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.submatrix_apply, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd (range_wire1_univ a) ha)]
  fin_cases i <;> fin_cases j <;>
    simp [wire1, fqEquiv, bEquiv, q1Equiv, phaseS, s2Mat]

lemma toFin2_t0 : toFin2 (circUnitary [.t 0]) = t2Mat := by
  ext i j
  simp only [toFin2, circUnitary, Circuit.unitary, instrApp, embedOp, Gate.ofMatrix1,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.submatrix_apply, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd (range_wire1_univ a) ha)]
  fin_cases i <;> fin_cases j <;>
    simp [wire1, fqEquiv, bEquiv, q1Equiv, gateT, t2Mat, exp_pi_div_four]

lemma toFin2_x0 : toFin2 (circUnitary [.x 0]) = x2Mat := by
  ext i j
  simp only [toFin2, circUnitary, Circuit.unitary, instrApp, embedOp, Gate.ofMatrix1,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.submatrix_apply, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd (range_wire1_univ a) ha)]
  fin_cases i <;> fin_cases j <;>
    simp [wire1, fqEquiv, bEquiv, q1Equiv, pauliX, x2Mat]

lemma toFin2_circUnitary_cons2 (a b : Instr 1) (cs : List (Instr 1)) :
    toFin2 (circUnitary (a :: b :: cs)) = toFin2 (circUnitary (b :: cs)) * toFin2 (circUnitary [a]) :=
  toFin2_circUnitary_cons a (b :: cs)

private lemma mat2_eq {a b c d e f g h : ℂ}
    (h00 : a = e) (h01 : b = f) (h10 : c = g) (h11 : d = h) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![e, f; g, h] := by
  subst h00 h01 h10 h11; rfl

private lemma c_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma t2Mat_sq : t2Mat * t2Mat = s2Mat := by
  dsimp only [t2Mat, s2Mat]
  rw [mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · ring
  · push_cast; ring_nf; rw [Complex.I_sq, c_sqrt2_sq]; ring

private lemma s2Mat_sq : s2Mat * s2Mat = !![1, 0; 0, -1] := by
  dsimp only [s2Mat]
  rw [mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]

private lemma t2Mat_pow7 :
    t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat =
      !![1, 0; 0, ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I] := by
  have h4 : (t2Mat * t2Mat) * (t2Mat * t2Mat) = !![1, 0; 0, -1] := by
    rw [t2Mat_sq, s2Mat_sq]
  have h1 : t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat =
      ((t2Mat * t2Mat) * (t2Mat * t2Mat)) * (t2Mat * t2Mat) * t2Mat := by
    simp only [Matrix.mul_assoc]
  rw [h1, h4, t2Mat_sq]
  dsimp only [s2Mat, t2Mat]
  rw [mat2_mul, mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

private lemma t2Mat_mul_h2Mat :
    t2Mat * h2Mat = !![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ);
      ((1 : ℂ) + Complex.I) / 2, -(((1 : ℂ) + Complex.I) / 2)] := by
  dsimp only [t2Mat, h2Mat]
  rw [mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · push_cast; ring_nf; rw [c_sqrt2_sq]; ring
  · push_cast; ring_nf; rw [c_sqrt2_sq]; ring

private lemma t2Conj_mul_h2Mat :
    (!![1, 0; 0, ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I] :
        Matrix (Fin 2) (Fin 2) ℂ) * h2Mat =
      !![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ);
        ((1 : ℂ) - Complex.I) / 2, -(((1 : ℂ) - Complex.I) / 2)] := by
  dsimp only [h2Mat]
  rw [mat2_mul]
  apply mat2_eq
  · ring
  · ring
  · push_cast; ring_nf; rw [c_sqrt2_sq]; ring
  · push_cast; ring_nf; rw [c_sqrt2_sq]; ring

private lemma h2Mat_mul_t2Mat_h2Mat :
    h2Mat * (t2Mat * h2Mat) =
      !![(1 / 2 : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2),
         (1 / 2 : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2);
         (1 / 2 : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2),
         (1 / 2 : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) / 2)] := by
  rw [t2Mat_mul_h2Mat]
  dsimp only [h2Mat]
  rw [mat2_mul]
  apply mat2_eq <;> (push_cast; ring_nf; rw [c_sqrt2_sq]; ring)

lemma gateWord_mat (i : Fin 6) : toFin2 (circUnitary (gateWord i)) = quatMat (gateQuat i) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  fin_cases i
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_s0, toFin2_x0, s2Mat, x2Mat]
    repeat rw [mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [hI3]
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_s0, toFin2_x0, s2Mat, x2Mat]
    repeat rw [mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [hI3]
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_s0, toFin2_x0, s2Mat, x2Mat]
    repeat rw [mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [hI3]
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_s0, toFin2_x0, s2Mat, x2Mat]
    repeat rw [mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [hI3]
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_h0, toFin2_t0]
    rw [show t2Mat * h2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * h2Mat =
        (t2Mat * h2Mat) * ((t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat) * h2Mat) by
      simp only [Matrix.mul_assoc]]
    rw [t2Mat_pow7, t2Conj_mul_h2Mat, t2Mat_mul_h2Mat, mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [c_sqrt2_sq]
        first | done | rfl | ring
  · dsimp only [gateWord]
    simp only [toFin2_circUnitary_cons2, toFin2_h0, toFin2_t0]
    rw [show h2Mat * t2Mat * h2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat =
        (h2Mat * (t2Mat * h2Mat)) * (t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat * t2Mat) by
      simp only [Matrix.mul_assoc]]
    rw [t2Mat_pow7, h2Mat_mul_t2Mat_h2Mat, mat2_mul]
    apply mat2_eq_quatMat <;>
      · dsimp only [gateQuat]; push_cast; ring_nf
        try rw [Complex.I_sq]
        try rw [c_sqrt2_sq]
        first | done | rfl | ring


theorem isInstructionSet_G : IsInstructionSet G := by
  refine GL2QFT.Circuits.sk_cliffordT_isInstructionSet G ?_ ?_
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
    rw [gateSU_inv_eq]
    fin_cases i <;> exact gateSU_mem_G _
  · intro i
    refine ⟨gateSU i, gateSU_mem_G i, ?_⟩
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [gateSU, gateQuat, quatSU, quatMat] <;> push_cast <;> ring

end GL2QFT_SK_Sec1

namespace GL2QFT_SK_Sec2

open GL2QFT_SK_Sec1

/-! ### 2.1 Exact ℤ[√2] and ℚ Quaternions -/

abbrev ZS2 := ℤ × ℤ
abbrev Q4S2 := (ZS2 × ZS2) × (ZS2 × ZS2)
abbrev QuatS2 := Q4S2 × ℕ
abbrev Q4Z := (ℤ × ℤ) × (ℤ × ℤ)
abbrev QuatZ := Q4Z × ℕ

def zs2Val (x : ZS2) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2
def zs2Add (a b : ZS2) : ZS2 := (a.1 + b.1, a.2 + b.2)
def zs2Sub (a b : ZS2) : ZS2 := (a.1 - b.1, a.2 - b.2)
def zs2Neg (a : ZS2) : ZS2 := (-a.1, -a.2)
def zs2Mul (a b : ZS2) : ZS2 := (a.1 * b.1 + 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def zs2Scale (c : ℤ) (a : ZS2) : ZS2 := (c * a.1, c * a.2)

@[simp] lemma zs2Val_add (a b : ZS2) : zs2Val (zs2Add a b) = zs2Val a + zs2Val b := by
  simp [zs2Val, zs2Add]; ring

@[simp] lemma zs2Val_sub (a b : ZS2) : zs2Val (zs2Sub a b) = zs2Val a - zs2Val b := by
  simp [zs2Val, zs2Sub]; ring

@[simp] lemma zs2Val_neg (a : ZS2) : zs2Val (zs2Neg a) = -zs2Val a := by
  simp [zs2Val, zs2Neg]; ring

@[simp] lemma zs2Val_mul (a b : ZS2) : zs2Val (zs2Mul a b) = zs2Val a * zs2Val b := by
  simp only [zs2Val, zs2Mul]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  push_cast
  calc ((a.1 : ℝ) * b.1 + 2 * a.2 * b.2) + ((a.1 : ℝ) * b.2 + a.2 * b.1) * Real.sqrt 2
      = a.1 * b.1 + a.2 * b.2 * (Real.sqrt 2 * Real.sqrt 2) + (a.1 * b.2 + a.2 * b.1) * Real.sqrt 2 := by
        rw [h2]; ring
    _ = (a.1 + a.2 * Real.sqrt 2) * (b.1 + b.2 * Real.sqrt 2) := by ring

@[simp] lemma zs2Val_scale (c : ℤ) (a : ZS2) : zs2Val (zs2Scale c a) = (c : ℝ) * zs2Val a := by
  simp [zs2Val, zs2Scale]; ring

def nonnegZS2 (x : ZS2) : Bool :=
  if 0 ≤ x.1 then
    if 0 ≤ x.2 then true else decide (2 * x.2 * x.2 ≤ x.1 * x.1)
  else
    if 0 ≤ x.2 then decide (x.1 * x.1 ≤ 2 * x.2 * x.2) else false

lemma nonnegZS2_iff (x : ZS2) : nonnegZS2 x = true ↔ 0 ≤ zs2Val x := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold nonnegZS2 zs2Val
  rcases x with ⟨a, b⟩
  dsimp only
  split_ifs with ha hb1 hb2
  · have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb1
    simp only [true_iff]; exact add_nonneg haR (mul_nonneg hbR hs.le)
  · have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb1)
    have hmul : (0 : ℝ) ≤ (-b : ℝ) * Real.sqrt 2 := mul_nonneg (by linarith only [hbR]) hs.le
    rw [decide_eq_true_eq]
    constructor
    · intro h
      have hR : 2 * (b : ℝ) * b ≤ (a : ℝ) * a := by exact_mod_cast h
      have hsq : ((-b : ℝ) * Real.sqrt 2) ^ 2 ≤ (a : ℝ) ^ 2 := by
        calc ((-b : ℝ) * Real.sqrt 2) ^ 2 = (b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
          _ = 2 * (b : ℝ) * b := by rw [h2]; ring
          _ ≤ (a : ℝ) ^ 2 := by rwa [← sq] at hR
      linarith only [abs_le_of_sq_le_sq' hsq haR, abs_of_nonneg hmul]
    · intro h
      have hle : (-b : ℝ) * Real.sqrt 2 ≤ a := by linarith only [h]
      have hsq : ((-b : ℝ) * Real.sqrt 2) ^ 2 ≤ (a : ℝ) ^ 2 := sq_le_sq₀ hmul haR |>.mpr hle
      have hR : 2 * (b : ℝ) * b ≤ (a : ℝ) * a := by
        calc 2 * (b : ℝ) * b = ((-b : ℝ) * Real.sqrt 2) ^ 2 := by rw [mul_pow, h2]; ring
          _ ≤ (a : ℝ) ^ 2 := hsq
          _ = (a : ℝ) * a := sq _
      exact_mod_cast hR
  · have haR : (a : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha)
    have hbR : (0 : ℝ) ≤ b := by exact_mod_cast hb2
    have hmul : (0 : ℝ) ≤ (b : ℝ) * Real.sqrt 2 := mul_nonneg hbR hs.le
    rw [decide_eq_true_eq]
    constructor
    · intro h
      have hR : (a : ℝ) * a ≤ 2 * (b : ℝ) * b := by exact_mod_cast h
      have hsq : (-a : ℝ) ^ 2 ≤ ((b : ℝ) * Real.sqrt 2) ^ 2 := by
        calc (-a : ℝ) ^ 2 = (a : ℝ) * a := by ring
          _ ≤ 2 * (b : ℝ) * b := hR
          _ = ((b : ℝ) * Real.sqrt 2) ^ 2 := by rw [mul_pow, h2]; ring
      linarith only [abs_le_of_sq_le_sq' hsq hmul, abs_of_nonneg (show (0 : ℝ) ≤ -a by linarith only [haR])]
    · intro h
      have hle : (-a : ℝ) ≤ (b : ℝ) * Real.sqrt 2 := by linarith only [h]
      have hsq : (-a : ℝ) ^ 2 ≤ ((b : ℝ) * Real.sqrt 2) ^ 2 :=
        sq_le_sq₀ (by linarith only [haR]) hmul |>.mpr hle
      have hR : (a : ℝ) * a ≤ 2 * (b : ℝ) * b := by
        calc (a : ℝ) * a = (-a : ℝ) ^ 2 := by ring
          _ ≤ ((b : ℝ) * Real.sqrt 2) ^ 2 := hsq
          _ = 2 * (b : ℝ) * b := by rw [mul_pow, h2]; ring
      exact_mod_cast hR
  · have haR : (a : ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
    have hbR : (b : ℝ) < 0 := by exact_mod_cast (not_le.mp hb2)
    simp only [false_iff, not_le]
    exact add_neg_of_neg_of_nonpos haR (mul_nonpos_of_nonpos_of_nonneg hbR.le hs.le)

def ltZS2 (x y : ZS2) : Bool := !(nonnegZS2 (zs2Sub x y))

lemma ltZS2_iff (x y : ZS2) : ltZS2 x y = true ↔ zs2Val x < zs2Val y := by
  rw [ltZS2, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, nonnegZS2_iff, zs2Val_sub, not_le, sub_neg]

def q4s2Val (q : Q4S2) (s : ℕ) : Quat :=
  ⟨zs2Val q.1.1 / 2 ^ s, zs2Val q.1.2 / 2 ^ s, zs2Val q.2.1 / 2 ^ s, zs2Val q.2.2 / 2 ^ s⟩

def quatS2Val (q : QuatS2) : Quat := q4s2Val q.1 q.2

def q4s2Mul (a b : Q4S2) : Q4S2 :=
  ((zs2Sub (zs2Sub (zs2Sub (zs2Mul a.1.1 b.1.1) (zs2Mul a.1.2 b.1.2))
      (zs2Mul a.2.1 b.2.1)) (zs2Mul a.2.2 b.2.2),
    zs2Sub (zs2Add (zs2Add (zs2Mul a.1.1 b.1.2) (zs2Mul a.1.2 b.1.1))
      (zs2Mul a.2.1 b.2.2)) (zs2Mul a.2.2 b.2.1)),
   (zs2Add (zs2Add (zs2Sub (zs2Mul a.1.1 b.2.1) (zs2Mul a.1.2 b.2.2))
      (zs2Mul a.2.1 b.1.1)) (zs2Mul a.2.2 b.1.2),
    zs2Add (zs2Sub (zs2Add (zs2Mul a.1.1 b.2.2) (zs2Mul a.1.2 b.2.1))
      (zs2Mul a.2.1 b.1.2)) (zs2Mul a.2.2 b.1.1)))

def quatS2Mul (a b : QuatS2) : QuatS2 := (q4s2Mul a.1 b.1, a.2 + b.2)

lemma quatS2Val_mul (a b : QuatS2) :
    quatS2Val (quatS2Mul a b) = quatMul (quatS2Val a) (quatS2Val b) := by
  have hp : (2 : ℝ) ^ (a.2 + b.2) = (2 : ℝ) ^ a.2 * (2 : ℝ) ^ b.2 := pow_add 2 a.2 b.2
  have ha : (2 : ℝ) ^ a.2 ≠ 0 := by positivity
  have hb : (2 : ℝ) ^ b.2 ≠ 0 := by positivity
  ext <;> simp only [quatS2Val, q4s2Val, quatS2Mul, q4s2Mul, quatMul,
    zs2Val_add, zs2Val_sub, zs2Val_mul, hp] <;> field_simp

def quatS2One : QuatS2 := ((((1, 0), (0, 0)), ((0, 0), (0, 0))), 0)

lemma quatS2Val_one : quatS2Val quatS2One = ⟨1, 0, 0, 0⟩ := by
  simp [quatS2Val, q4s2Val, quatS2One, zs2Val]

def gateQ4S2 : Fin 6 → Q4S2
  | 0 => (((0, 0), (-4, 0)), ((0, 0), (0, 0)))
  | 1 => (((0, 0), (4, 0)), ((0, 0), (0, 0)))
  | 2 => (((0, 0), (0, 0)), ((0, 0), (-4, 0)))
  | 3 => (((0, 0), (0, 0)), ((0, 0), (4, 0)))
  | 4 => (((2, 1), (0, -1)), ((-2, 1), (0, 1)))
  | 5 => (((2, 1), (0, 1)), ((2, -1), (0, -1)))

lemma gateQ4S2_val (i : Fin 6) : q4s2Val (gateQ4S2 i) 2 = gateQuat i := by
  fin_cases i <;> ext <;> simp [q4s2Val, gateQ4S2, gateQuat, zs2Val] <;> ring

def seqQuatS2 (ws : List (Fin 6)) : QuatS2 :=
  (ws.map (fun i => (gateQ4S2 i, 2))).foldl quatS2Mul quatS2One

lemma quatMul_assoc (a b c : Quat) : quatMul (quatMul a b) c = quatMul a (quatMul b c) := by
  ext <;> simp [quatMul] <;> ring

lemma quatMul_one_right (a : Quat) : quatMul a ⟨1, 0, 0, 0⟩ = a := by
  ext <;> simp [quatMul]

lemma quatMul_one_left (a : Quat) : quatMul ⟨1, 0, 0, 0⟩ a = a := by
  ext <;> simp [quatMul]

lemma quatSU_mul (a b : Quat) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1)
    (hab : quatNormSq (quatMul a b) = 1) :
    quatSU a ha * quatSU b hb = quatSU (quatMul a b) hab := by
  ext r c
  change (quatMat a * quatMat b) r c = quatMat (quatMul a b) r c
  rw [quatMat_mul]

lemma quatS2Val_seq (ws : List (Fin 6)) :
    (seqUnitary (ws.map gateSU) : Matrix (Fin 2) (Fin 2) ℂ) =
      quatMat (quatS2Val (seqQuatS2 ws)) := by
  have hfold : ∀ (ls : List (Fin 6)) (acc : QuatS2),
      quatMat (quatS2Val (ls.foldl (fun a i => quatS2Mul a (gateQ4S2 i, 2)) acc)) =
        quatMat (quatS2Val acc) * (seqUnitary (ls.map gateSU) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro ls
    induction ls with
    | nil =>
        intro acc
        simp [seqUnitary]
    | cons i ls ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.map_cons, seqUnitary, List.prod_cons]
        rw [quatS2Val_mul, quatMat_mul, mul_assoc]
        congr 1
        dsimp [quatS2Val]
        rw [gateQ4S2_val i]
        rfl
  dsimp [seqQuatS2]
  rw [List.foldl_map]
  have h1 := hfold ws quatS2One
  rw [quatS2Val_one] at h1
  have hone : quatMat ⟨1, 0, 0, 0⟩ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [quatMat]
  rw [hone, one_mul] at h1
  exact h1.symm

lemma quatNormSq_seqQuatS2 (ws : List (Fin 6)) : quatNormSq (quatS2Val (seqQuatS2 ws)) = 1 := by
  have hU := (seqUnitary (ws.map gateSU)).2.1
  have hdet : Matrix.det (quatMat (quatS2Val (seqQuatS2 ws))) = 1 := by
    rw [← quatS2Val_seq ws]
    exact (Matrix.mem_specialUnitaryGroup_iff.mp (seqUnitary (ws.map gateSU)).2).2
  rw [quatMat_det] at hdet
  exact_mod_cast hdet

/-! ### 2.2 Integer Floor Division and Exact Base-Case Lookup -/

def intFloorDiv (z : ℤ) (q : ℕ) : ℤ :=
  if 0 ≤ z then (z.natAbs / q : ℤ)
  else if z.natAbs % q = 0 then -(z.natAbs / q : ℤ)
  else -((z.natAbs / q : ℤ) + 1)

lemma intFloorDiv_spec (z : ℤ) {q : ℕ} (hq : 0 < q) :
    intFloorDiv z q * (q : ℤ) ≤ z ∧ z < (intFloorDiv z q + 1) * (q : ℤ) := by
  unfold intFloorDiv
  split_ifs with hz hmod
  · have hzeq : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hz).symm
    have h1 : ((z.natAbs / q : ℕ) : ℤ) * q ≤ z.natAbs := by
      exact_mod_cast Nat.div_mul_le_self z.natAbs q
    have h2 : (z.natAbs : ℤ) < ((z.natAbs / q : ℕ) + 1) * q := by
      have hN : z.natAbs < (z.natAbs / q + 1) * q := by
        have := Nat.lt_div_mul_add hq (a := z.natAbs)
        linarith
      exact_mod_cast hN
    conv_lhs => rw [hzeq]
    conv_rhs => rw [hzeq]
    exact ⟨h1, h2⟩
  · have hzeq : z = -(z.natAbs : ℤ) := by omega
    have hdam : (z.natAbs / q : ℤ) * (q : ℤ) = (z.natAbs : ℤ) := by
      exact_mod_cast (by simpa [Nat.mul_comm, hmod] using Nat.div_add_mod z.natAbs q)
    have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr hq
    constructor
    · linarith
    · have : (-(z.natAbs / q : ℤ) + 1) * (q : ℤ) = -((z.natAbs / q : ℤ) * q) + q := by ring
      linarith
  · have hzeq : z = -(z.natAbs : ℤ) := by omega
    have hdiv : (z.natAbs / q : ℤ) * (q : ℤ) + (z.natAbs % q : ℤ) = (z.natAbs : ℤ) := by
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.div_add_mod z.natAbs q)
    have hmod_pos : (1 : ℤ) ≤ (z.natAbs % q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hmod
    have hmod_lt : (z.natAbs % q : ℤ) < q := by exact_mod_cast Nat.mod_lt _ hq
    constructor
    · have : (-((z.natAbs / q : ℤ) + 1)) * (q : ℤ) = -((z.natAbs / q : ℤ) * q) - q := by ring
      linarith
    · have : (-((z.natAbs / q : ℤ) + 1) + 1) * (q : ℤ) = -((z.natAbs / q : ℤ) * q) := by ring
      linarith

def floorZS2Div (x : ZS2) (q : ℕ) : ℤ :=
  let s := Nat.sqrt (2 * x.2.natAbs * x.2.natAbs)
  let z0 : ℤ := if 0 ≤ x.2 then (s : ℤ) else -((s : ℤ) + 1)
  let m0 := intFloorDiv (x.1 + z0) q
  if nonnegZS2 (zs2Sub x ((m0 + 1) * (q : ℤ), 0)) then m0 + 1 else m0

private lemma sqrt2_natAbs_bounds (n : ℕ) :
    let s := Nat.sqrt (2 * n * n)
    (s : ℝ) ≤ (n : ℝ) * Real.sqrt 2 ∧ (n : ℝ) * Real.sqrt 2 < (s : ℝ) + 1 := by
  dsimp only
  have hs_le : Nat.sqrt (2 * n * n) * Nat.sqrt (2 * n * n) ≤ 2 * n * n := Nat.sqrt_le _
  have hs_lt : 2 * n * n < (Nat.sqrt (2 * n * n) + 1) * (Nat.sqrt (2 * n * n) + 1) := Nat.lt_succ_sqrt _
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm : 0 ≤ (n : ℝ) * Real.sqrt 2 := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hs1 : (0 : ℝ) ≤ (Nat.sqrt (2 * n * n) : ℝ) + 1 := by positivity
  have hsq1 : (Nat.sqrt (2 * n * n) : ℝ) ^ 2 ≤ ((n : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, h2, sq]
    have hR : (Nat.sqrt (2 * n * n) : ℝ) * Nat.sqrt (2 * n * n) ≤ 2 * (n : ℝ) * n := by exact_mod_cast hs_le
    linarith only [hR]
  have hsq2 : ((n : ℝ) * Real.sqrt 2) ^ 2 < ((Nat.sqrt (2 * n * n) : ℝ) + 1) ^ 2 := by
    rw [mul_pow, h2]
    have hR : 2 * (n : ℝ) * n < ((Nat.sqrt (2 * n * n) : ℝ) + 1) * ((Nat.sqrt (2 * n * n) : ℝ) + 1) := by
      exact_mod_cast hs_lt
    nlinarith only [hR]
  exact ⟨(sq_le_sq₀ (Nat.cast_nonneg _) hm).mp hsq1, (sq_lt_sq₀ hm hs1).mp hsq2⟩

lemma floorZS2Div_spec (x : ZS2) {q : ℕ} (hq : 0 < q) :
    (floorZS2Div x q : ℝ) * (q : ℝ) ≤ zs2Val x ∧ zs2Val x < ((floorZS2Div x q : ℝ) + 1) * (q : ℝ) := by
  dsimp only [floorZS2Div]
  obtain ⟨s, hs_def⟩ : ∃ s, s = Nat.sqrt (2 * x.2.natAbs * x.2.natAbs) := ⟨_, rfl⟩
  obtain ⟨z0, hz0_def⟩ : ∃ z0 : ℤ, z0 = if 0 ≤ x.2 then (s : ℤ) else -((s : ℤ) + 1) := ⟨_, rfl⟩
  obtain ⟨m0, hm0_def⟩ : ∃ m0, m0 = intFloorDiv (x.1 + z0) q := ⟨_, rfl⟩
  rw [← hs_def, ← hz0_def, ← hm0_def]
  have hsb := hs_def ▸ sqrt2_natAbs_bounds x.2.natAbs
  dsimp only at hsb
  have hz0 : (z0 : ℝ) ≤ (x.2 : ℝ) * Real.sqrt 2 ∧ (x.2 : ℝ) * Real.sqrt 2 ≤ (z0 : ℝ) + 1 := by
    by_cases hx2 : 0 ≤ x.2
    · have hz0_eq : z0 = (s : ℤ) := hz0_def.trans (if_pos hx2)
      have hx2_eq : (x.2 : ℝ) = (x.2.natAbs : ℝ) := by
        have h1 : x.2 = (x.2.natAbs : ℤ) := (Int.natAbs_of_nonneg hx2).symm
        conv_lhs => rw [h1, Int.cast_natCast]
      rw [hz0_eq, hx2_eq]; exact ⟨by exact_mod_cast hsb.1, by exact_mod_cast hsb.2.le⟩
    · have hz0_eq : z0 = -((s : ℤ) + 1) := hz0_def.trans (if_neg hx2)
      have hx2_lt : x.2 < 0 := not_le.mp hx2
      have hx2_eq : (x.2 : ℝ) = -(x.2.natAbs : ℝ) := by
        have h1 : x.2 = -(x.2.natAbs : ℤ) := by omega
        conv_lhs => rw [h1, Int.cast_neg, Int.cast_natCast]
      rw [hz0_eq, hx2_eq]; push_cast
      exact ⟨by linarith only [hsb.2], by linarith only [hsb.1]⟩
  obtain ⟨hm1, hm2⟩ := hm0_def ▸ intFloorDiv_spec (x.1 + z0) hq
  have hm1R : (m0 : ℝ) * q ≤ (x.1 : ℝ) + z0 := by exact_mod_cast hm1
  have hm2R : (x.1 : ℝ) + z0 + 1 ≤ ((m0 : ℝ) + 1) * q := by
    have : x.1 + z0 + 1 ≤ (m0 + 1) * (q : ℤ) := Int.add_one_le_iff.mpr hm2
    exact_mod_cast this
  have hval : zs2Val x = (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 2 := rfl
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  split_ifs with htest
  · have hge : ((m0 : ℝ) + 1) * q ≤ zs2Val x := by
      have hnn := (nonnegZS2_iff _).mp htest
      rw [zs2Val_sub] at hnn
      simp only [zs2Val] at hnn
      push_cast at hnn
      rw [hval]; linarith only [hnn]
    push_cast
    have hstep : ((m0 : ℝ) + 1) * q + 1 ≤ ((m0 : ℝ) + 1 + 1) * q := by
      have hadd := add_le_add_left hq_ge1 (((m0 : ℝ) + 1) * q)
      linarith only [hadd, show ((m0 : ℝ) + 1 + 1) * q = ((m0 : ℝ) + 1) * q + q by ring]
    exact ⟨hge, by linarith only [hval, hz0.2, hm2R, hstep]⟩
  · have hlt : zs2Val x < ((m0 : ℝ) + 1) * q := by
      by_contra hnot
      apply htest
      rw [nonnegZS2_iff, zs2Val_sub]
      simp only [zs2Val]
      push_cast
      linarith only [hnot, hval]
    exact ⟨by linarith only [hval, hz0.1, hm1R], hlt⟩

lemma floorZS2Div_eq_intFloor (x : ZS2) {q : ℕ} (hq : 0 < q) :
    floorZS2Div x q = Int.floor (zs2Val x / (q : ℝ)) := by
  symm
  rw [Int.floor_eq_iff]
  have h := floorZS2Div_spec x hq
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  exact ⟨(le_div_iff₀ hq_pos).mpr h.1, (div_lt_iff₀ hq_pos).mpr h.2⟩

def quatZOne : QuatZ := (((1, 0), (0, 0)), 1)
def quatZConj (q : QuatZ) : QuatZ := (((q.1.1.1, -q.1.1.2), (-q.1.2.1, -q.1.2.2)), q.2)

def quatZVal (q : QuatZ) : Quat :=
  ⟨(q.1.1.1 : ℝ) / q.2, (q.1.1.2 : ℝ) / q.2, (q.1.2.1 : ℝ) / q.2, (q.1.2.2 : ℝ) / q.2⟩

@[simp] lemma quatZVal_one : quatZVal quatZOne = ⟨1, 0, 0, 0⟩ := by
  simp [quatZVal, quatZOne]

@[simp] lemma quatZVal_conj (q : QuatZ) : quatZVal (quatZConj q) = quatConj (quatZVal q) := by
  ext <;> simp [quatZVal, quatZConj, quatConj] <;> ring

def q4s2Conj (q : Q4S2) : Q4S2 := ((q.1.1, zs2Neg q.1.2), (zs2Neg q.2.1, zs2Neg q.2.2))

def quatS2Conj (q : QuatS2) : QuatS2 := (q4s2Conj q.1, q.2)

lemma quatS2Val_conj (q : QuatS2) : quatS2Val (quatS2Conj q) = quatConj (quatS2Val q) := by
  ext <;> simp [quatS2Val, q4s2Val, quatS2Conj, q4s2Conj, quatConj, zs2Val_neg] <;> ring

def q4zToS2 (a : Q4Z) : Q4S2 :=
  (((a.1.1, 0), (a.1.2, 0)), ((a.2.1, 0), (a.2.2, 0)))

def quatZMulS2Inv (a : QuatZ) (b : QuatS2) : Q4S2 × ℕ :=
  (q4s2Mul (q4zToS2 a.1) (q4s2Conj b.1), a.2 * 2 ^ b.2)

lemma quatZMulS2Inv_val (a : QuatZ) (b : QuatS2) :
    quatMul (quatZVal a) (quatConj (quatS2Val b)) =
      let p := quatZMulS2Inv a b
      ⟨zs2Val p.1.1.1 / p.2, zs2Val p.1.1.2 / p.2, zs2Val p.1.2.1 / p.2, zs2Val p.1.2.2 / p.2⟩ := by
  dsimp only [quatZMulS2Inv]
  by_cases ha0 : (a.2 : ℝ) = 0
  · have hp0 : ((a.2 * 2 ^ b.2 : ℕ) : ℝ) = 0 := by push_cast; rw [ha0, zero_mul]
    simp [quatZVal, ha0, hp0, quatMul]
  · have hp : ((a.2 * 2 ^ b.2 : ℕ) : ℝ) = (a.2 : ℝ) * (2 : ℝ) ^ b.2 := by push_cast; rfl
    ext <;>
    · simp only [quatZVal, quatConj, quatMul, quatS2Val, q4s2Val, q4s2Mul, q4zToS2, q4s2Conj, hp]
      simp only [zs2Val_add, zs2Val_sub, zs2Val_mul, zs2Val_neg]
      simp only [zs2Val, Int.cast_zero, zero_mul, add_zero]
      field_simp

lemma recConsts_exists :
    ∃ (c εs : ℝ), 0 < c ∧ 0 < εs ∧
      ∀ (G : Finset (SU 2)), (∀ g ∈ G, g⁻¹ ∈ G) →
        ∀ (ε₀ : ℝ) (l₀ : ℕ), 0 < ε₀ → ε₀ ≤ εs →
          ∀ (basic : SU 2 → List (SU 2)) (gc : ℕ → SU 2 → SU 2 × SU 2),
            (∀ U, (∀ g ∈ basic U, g ∈ G) ∧ (basic U).length ≤ l₀ ∧ opDist U (seqUnitary (basic U)) < ε₀) →
            (∀ k Δ, opDist 1 Δ < epsSeq c ε₀ k →
              opDist ((gc k Δ).1 * (gc k Δ).2 * (gc k Δ).1⁻¹ * (gc k Δ).2⁻¹) Δ <
                200 * epsSeq c ε₀ k ^ ((3 : ℝ) / 2) ∧
              opDist 1 (gc k Δ).1 < 10 * Real.sqrt (epsSeq c ε₀ k) ∧
              opDist 1 (gc k Δ).2 < 10 * Real.sqrt (epsSeq c ε₀ k)) →
            ∀ n U, (∀ g ∈ solovayKitaev basic gc n U, g ∈ G) ∧
              (solovayKitaev basic gc n U).length ≤ 5 ^ n * l₀ ∧
              opDist U (seqUnitary (solovayKitaev basic gc n U)) < epsSeq c ε₀ n :=
  recursion_invariant 2 200 10 (by norm_num) (by norm_num)

def cSK : ℝ := Classical.choose recConsts_exists
def εsSK : ℝ := Classical.choose (Classical.choose_spec recConsts_exists)

lemma cSK_pos : 0 < cSK := (Classical.choose_spec (Classical.choose_spec recConsts_exists)).1
lemma εsSK_pos : 0 < εsSK := (Classical.choose_spec (Classical.choose_spec recConsts_exists)).2.1
lemma rec_inv_spec :
    ∀ (G : Finset (SU 2)), (∀ g ∈ G, g⁻¹ ∈ G) →
      ∀ (ε₀ : ℝ) (l₀ : ℕ), 0 < ε₀ → ε₀ ≤ εsSK →
        ∀ (basic : SU 2 → List (SU 2)) (gc : ℕ → SU 2 → SU 2 × SU 2),
          (∀ U, (∀ g ∈ basic U, g ∈ G) ∧ (basic U).length ≤ l₀ ∧ opDist U (seqUnitary (basic U)) < ε₀) →
          (∀ k Δ, opDist 1 Δ < epsSeq cSK ε₀ k →
            opDist ((gc k Δ).1 * (gc k Δ).2 * (gc k Δ).1⁻¹ * (gc k Δ).2⁻¹) Δ <
              200 * epsSeq cSK ε₀ k ^ ((3 : ℝ) / 2) ∧
            opDist 1 (gc k Δ).1 < 10 * Real.sqrt (epsSeq cSK ε₀ k) ∧
            opDist 1 (gc k Δ).2 < 10 * Real.sqrt (epsSeq cSK ε₀ k)) →
          ∀ n U, (∀ g ∈ solovayKitaev basic gc n U, g ∈ G) ∧
            (solovayKitaev basic gc n U).length ≤ 5 ^ n * l₀ ∧
            opDist U (seqUnitary (solovayKitaev basic gc n U)) < epsSeq cSK ε₀ n :=
  (Classical.choose_spec (Classical.choose_spec recConsts_exists)).2.2

lemma S0_exists : ∃ S₀ : ℕ, 7 ≤ S₀ ∧ (1 / 2 : ℝ) ^ S₀ ≤ min εsSK (min (1 / (2 * cSK ^ 2)) (1 / 100)) := by
  have hmin : 0 < min εsSK (min (1 / (2 * cSK ^ 2)) (1 / 100)) :=
    lt_min εsSK_pos (lt_min (div_pos one_pos (mul_pos two_pos (sq_pos_of_pos cSK_pos))) (by norm_num))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hmin (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max N 7, le_max_right _ _, ?_⟩
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N 7)).trans hN.le

def S₀ : ℕ := Classical.choose S0_exists
def ε₀SK : ℝ := (1 / 2 : ℝ) ^ S₀

lemma S0_ge7 : 7 ≤ S₀ := (Classical.choose_spec S0_exists).1
lemma eps0_pos : 0 < ε₀SK := by dsimp [ε₀SK]; positivity
lemma eps0_le_epsS : ε₀SK ≤ εsSK :=
  (Classical.choose_spec S0_exists).2.trans (min_le_left _ _)
lemma eps0_mul_c_sq_le : ε₀SK * cSK ^ 2 ≤ 1 / 2 := by
  have h := (Classical.choose_spec S0_exists).2.trans ((min_le_right _ _).trans (min_le_left _ _))
  calc ε₀SK * cSK ^ 2 ≤ (1 / (2 * cSK ^ 2)) * cSK ^ 2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = 1 / 2 := by have := cSK_pos.ne'; field_simp
lemma eps0_le_hundredth : ε₀SK ≤ 1 / 100 :=
  (Classical.choose_spec S0_exists).2.trans ((min_le_right _ _).trans (min_le_right _ _))

lemma base_l0_exists :
    ∃ l₀ : ℕ, ∀ U : SU 2, ∃ S : List (SU 2), (∀ g ∈ S, g ∈ G) ∧ S.length ≤ l₀ ∧
      opDist U (seqUnitary S) < ε₀SK / 4 :=
  base_case G isInstructionSet_G (ε₀SK / 4) (by linarith [eps0_pos])

def l₀ : ℕ := Classical.choose base_l0_exists
lemma base_l0_spec :
    ∀ U : SU 2, ∃ S : List (SU 2), (∀ g ∈ S, g ∈ G) ∧ S.length ≤ l₀ ∧
      opDist U (seqUnitary S) < ε₀SK / 4 :=
  Classical.choose_spec base_l0_exists

def allWords : ℕ → List (List (Fin 6))
  | 0 => [[]]
  | n + 1 => allWords n ++ (List.finRange 6).flatMap (fun g => (allWords n).map (fun w => g :: w))

lemma allWords_len_le : ∀ n w, w ∈ allWords n → w.length ≤ n := by
  intro n
  induction n with
  | zero => intro w hw; simp [allWords] at hw; subst hw; simp
  | succ n ih =>
      intro w hw
      simp only [allWords, List.mem_append, List.mem_flatMap, List.mem_map] at hw
      rcases hw with hw | ⟨g, _, w', hw', rfl⟩
      · exact (ih w hw).trans (Nat.le_succ n)
      · simp [ih w' hw']

lemma mem_allWords_of_len_le : ∀ n w, w.length ≤ n → w ∈ allWords n := by
  intro n
  induction n with
  | zero => intro w hw; cases w with | nil => simp [allWords] | cons _ _ => simp at hw
  | succ n ih =>
      intro w hw
      cases w with
      | nil => simp only [allWords, List.mem_append]; exact Or.inl (ih [] (by simp))
      | cons g w' =>
          simp only [allWords, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map,
            true_and]
          right
          exact ⟨g, w', ih w' (by simp at hw; omega), rfl⟩

def T₀ : List (List (Fin 6)) := allWords l₀
def qNet : List (List (Fin 6) × QuatS2) := T₀.map (fun w => (w, seqQuatS2 w))

def basicPredSU (U : SU 2) (e : List (Fin 6) × QuatS2) : Bool :=
  decide (quatNormSq (quatSub (suToQuat U) (quatS2Val e.2)) < (ε₀SK / 2) ^ 2)

def basic (U : SU 2) : List (SU 2) :=
  match qNet.find? (basicPredSU U) with
  | some e => e.1.map gateSU
  | none => []

lemma basic_spec (U : SU 2) :
    (∀ g ∈ basic U, g ∈ G) ∧ (basic U).length ≤ l₀ ∧ opDist U (seqUnitary (basic U)) < ε₀SK := by
  obtain ⟨S, hSG, hSlen, hSdist⟩ := base_l0_spec U
  have hpull : ∀ T : List (SU 2), (∀ g ∈ T, g ∈ G) → ∃ w : List (Fin 6), w.length = T.length ∧ w.map gateSU = T := by
    intro T
    induction T with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons x xs ih =>
        intro hx
        rcases Finset.mem_image.mp (hx x List.mem_cons_self) with ⟨i, _, rfl⟩
        obtain ⟨w, hwl, hwm⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        exact ⟨i :: w, by simp [hwl], by simp [hwm]⟩
  obtain ⟨w0, hw0len, hw0map⟩ := hpull S hSG
  have hw0_T0 : w0 ∈ T₀ := mem_allWords_of_len_le l₀ w0 (by omega)
  have he_qNet : (w0, seqQuatS2 w0) ∈ qNet := List.mem_map.mpr ⟨w0, hw0_T0, rfl⟩
  have hpred0 : basicPredSU U (w0, seqQuatS2 w0) = true := by
    rw [basicPredSU, decide_eq_true_eq]
    have hsu_s : opDist U (seqUnitary S) =
        Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w0)))) := by
      have hm2 := quatS2Val_seq w0
      rw [hw0map] at hm2
      have hSeq : seqUnitary S = quatSU (quatS2Val (seqQuatS2 w0)) (quatNormSq_seqQuatS2 w0) := by
        ext r c; exact congrFun (congrFun hm2 r) c
      have heq := opDist_quatSU (suToQuat U) (quatS2Val (seqQuatS2 w0)) (suToQuat_normSq U) (quatNormSq_seqQuatS2 w0)
      rw [suToQuat_eq U, ← hSeq] at heq
      exact heq
    rw [hsu_s] at hSdist
    have hlt : Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w0)))) < ε₀SK / 2 :=
      hSdist.trans (by linarith [eps0_pos])
    have hsq := sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith [eps0_pos] : (0 : ℝ) ≤ ε₀SK / 2) |>.mpr hlt
    rwa [Real.sq_sqrt (quatNormSq_nonneg _)] at hsq
  have hfound : ∃ e ∈ qNet, qNet.find? (basicPredSU U) = some e ∧ basicPredSU U e = true := by
    cases hf : qNet.find? (basicPredSU U) with
    | none =>
        exfalso
        exact absurd hpred0 (List.find?_eq_none.mp hf (w0, seqQuatS2 w0) he_qNet)
    | some e =>
        exact ⟨e, List.mem_of_find?_eq_some hf, rfl, List.find?_some hf⟩
  obtain ⟨e, he_mem, hfind_eq, hpred_true⟩ := hfound
  rcases List.mem_map.mp he_mem with ⟨w, hwT0, rfl⟩
  dsimp only [basic]
  rw [hfind_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact gateSU_mem_G i
  · simp [allWords_len_le l₀ w hwT0]
  · rw [basicPredSU, decide_eq_true_eq] at hpred_true
    have hsu_eq : opDist U (seqUnitary (w.map gateSU)) =
        Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w)))) := by
      have hm2 := quatS2Val_seq w
      have hSeq : seqUnitary (w.map gateSU) =
          quatSU (quatS2Val (seqQuatS2 w)) (quatNormSq_seqQuatS2 w) := by
        ext r c; exact congrFun (congrFun hm2 r) c
      have heq := opDist_quatSU (suToQuat U) (quatS2Val (seqQuatS2 w)) (suToQuat_normSq U) (quatNormSq_seqQuatS2 w)
      rw [suToQuat_eq U, ← hSeq] at heq
      exact heq
    rw [hsu_eq]
    have hlt := Real.sqrt_lt_sqrt (quatNormSq_nonneg _) hpred_true
    rw [Real.sqrt_sq (by linarith [eps0_pos] : (0 : ℝ) ≤ ε₀SK / 2)] at hlt
    exact hlt.trans (by linarith [eps0_pos])

def basicPredQ (q : QuatZ) (e : List (Fin 6) × QuatS2) : Bool :=
  let s := e.2.2
  let D := q.2
  let p2 := (2 : ℤ) ^ s
  let d1 : ZS2 := zs2Sub (p2 * q.1.1.1, 0) (zs2Scale (D : ℤ) e.2.1.1.1)
  let d2 : ZS2 := zs2Sub (p2 * q.1.1.2, 0) (zs2Scale (D : ℤ) e.2.1.1.2)
  let d3 : ZS2 := zs2Sub (p2 * q.1.2.1, 0) (zs2Scale (D : ℤ) e.2.1.2.1)
  let d4 : ZS2 := zs2Sub (p2 * q.1.2.2, 0) (zs2Scale (D : ℤ) e.2.1.2.2)
  let sumSq := zs2Add (zs2Add (zs2Mul d1 d1) (zs2Mul d2 d2)) (zs2Add (zs2Mul d3 d3) (zs2Mul d4 d4))
  let lhs := zs2Scale ((2 : ℤ) ^ (2 * S₀ + 2)) sumSq
  let den := (D : ℤ) * p2
  ltZS2 lhs (den * den, 0)

lemma basicPredQ_agree (q : QuatZ) (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
    (e : List (Fin 6) × QuatS2) :
    basicPredQ q e = basicPredSU (quatSU (quatZVal q) hqnorm) e := by
  have hsu : suToQuat (quatSU (quatZVal q) hqnorm) = quatZVal q := suToQuat_quatSU _ hqnorm
  have hden_pos : (0 : ℝ) < (q.2 : ℝ) * (2 : ℝ) ^ e.2.2 :=
    mul_pos (Nat.cast_pos.mpr hqD) (by positivity)
  have hden2_pos : 0 < ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := sq_pos_of_pos hden_pos
  have heps_eq : (ε₀SK / 2) ^ 2 = 1 / ((2 : ℝ) ^ (2 * S₀ + 2)) := by
    dsimp [ε₀SK]
    calc (((1 / 2 : ℝ) ^ S₀) / 2) ^ 2
        = ((1 / 2 : ℝ) ^ S₀) ^ 2 / 4 := by rw [div_pow]; norm_num
      _ = 1 / ((2 : ℝ) ^ (S₀ * 2) * 2 ^ 2) := by
          rw [div_pow, one_pow, div_pow, one_pow, div_div, ← pow_mul]; norm_num
      _ = 1 / (2 : ℝ) ^ (2 * S₀ + 2) := by
          rw [← pow_add, show S₀ * 2 + 2 = 2 * S₀ + 2 by ring]
  have hlhs_val : zs2Val (zs2Scale ((2 : ℤ) ^ (2 * S₀ + 2))
      (zs2Add (zs2Add
        (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.1))
                (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.1)))
        (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.2))
                (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.2))))
        (zs2Add
        (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.1))
                (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.1)))
        (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.2))
                (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.2)))))) =
      (2 : ℝ) ^ (2 * S₀ + 2) * (((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 *
        quatNormSq (quatSub (quatZVal q) (quatS2Val e.2))) := by
    simp only [zs2Val_scale, zs2Val_add, zs2Val_mul, zs2Val_sub]
    simp only [zs2Val, Int.cast_zero, zero_mul, add_zero, quatNormSq, quatSub, quatZVal, quatS2Val, q4s2Val]
    have h2S : ((2 : ℤ) ^ (2 * S₀ + 2) : ℝ) = (2 : ℝ) ^ (2 * S₀ + 2) := by norm_cast
    have h2E : ((2 : ℤ) ^ e.2.2 : ℝ) = (2 : ℝ) ^ e.2.2 := by norm_cast
    push_cast
    have hqR : (q.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqD).ne'
    have h2R : (2 : ℝ) ^ e.2.2 ≠ 0 := by positivity
    field_simp
    ring
  have hrhs_val : zs2Val (((q.2 : ℤ) * (2 : ℤ) ^ e.2.2) * ((q.2 : ℤ) * (2 : ℤ) ^ e.2.2), 0) =
      ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := by
    simp [zs2Val]; ring
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ (2 * S₀ + 2) := by positivity
  have hiff :
      ltZS2 (zs2Scale ((2 : ℤ) ^ (2 * S₀ + 2))
        (zs2Add (zs2Add
          (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.1))
                  (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.1)))
          (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.2))
                  (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.1.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.1.2))))
          (zs2Add
          (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.1))
                  (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.1, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.1)))
          (zs2Mul (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.2))
                  (zs2Sub ((2 : ℤ) ^ e.2.2 * q.1.2.2, 0) (zs2Scale (q.2 : ℤ) e.2.1.2.2))))))
        (((q.2 : ℤ) * (2 : ℤ) ^ e.2.2) * ((q.2 : ℤ) * (2 : ℤ) ^ e.2.2), 0) = true ↔
      quatNormSq (quatSub (quatZVal q) (quatS2Val e.2)) < 1 / (2 : ℝ) ^ (2 * S₀ + 2) := by
    rw [ltZS2_iff, hlhs_val, hrhs_val]
    constructor <;> intro h
    · rw [lt_div_iff₀ hpow2]
      have hdiv : (quatNormSq (quatSub (quatZVal q) (quatS2Val e.2)) * (2 : ℝ) ^ (2 * S₀ + 2)) *
          ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 < 1 * ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := by
        linarith
      exact lt_of_mul_lt_mul_right hdiv hden2_pos.le
    · rw [lt_div_iff₀ hpow2] at h
      calc (2 : ℝ) ^ (2 * S₀ + 2) * (((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 *
            quatNormSq (quatSub (quatZVal q) (quatS2Val e.2)))
          = (quatNormSq (quatSub (quatZVal q) (quatS2Val e.2)) * (2 : ℝ) ^ (2 * S₀ + 2)) *
              ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := by ring
        _ < 1 * ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := mul_lt_mul_of_pos_right h hden2_pos
        _ = ((q.2 : ℝ) * (2 : ℝ) ^ e.2.2) ^ 2 := one_mul _
  rw [Bool.eq_iff_iff]
  dsimp only [basicPredQ, basicPredSU]
  rw [hiff, hsu, heps_eq, decide_eq_true_eq]

/-! ### 2.3 Group Commutator Decomposer gc and Recursion Depth n_of_k -/

lemma B0_exists :
    ∃ B₀ : ℕ, 14 ≤ B₀ ∧
      (1 / 2 : ℝ) ^ B₀ ≤ 1 / (10000 * cSK ^ 8 + 1) ∧
      (1 / 2 : ℝ) ^ B₀ ≤ (ε₀SK * cSK ^ 2) ^ 4 := by
  have hmin : 0 < min (1 / (10000 * cSK ^ 8 + 1)) ((ε₀SK * cSK ^ 2) ^ 4) :=
    lt_min (div_pos one_pos (by have := cSK_pos; positivity))
      (pow_pos (mul_pos eps0_pos (sq_pos_of_pos cSK_pos)) 4)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hmin (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max N 14, le_max_right _ _, ?_, ?_⟩
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N 14)).trans
      (hN.le.trans (min_le_left _ _))
  · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left N 14)).trans
      (hN.le.trans (min_le_right _ _))

def B₀ : ℕ := Classical.choose B0_exists
lemma B0_ge14 : 14 ≤ B₀ := (Classical.choose_spec B0_exists).1
lemma B0_le_inv : (1 / 2 : ℝ) ^ B₀ ≤ 1 / (10000 * cSK ^ 8 + 1) := (Classical.choose_spec B0_exists).2.1
lemma B0_le_r4 : (1 / 2 : ℝ) ^ B₀ ≤ (ε₀SK * cSK ^ 2) ^ 4 := (Classical.choose_spec B0_exists).2.2

def M_of_level (k : ℕ) : ℕ := B₀ * (2 ^ k + 1)

lemma epsSeq_pos (k : ℕ) : 0 < epsSeq cSK ε₀SK k := by
  induction k with
  | zero => exact eps0_pos
  | succ k ih =>
      simp only [epsSeq, Function.iterate_succ_apply']
      exact mul_pos cSK_pos (Real.rpow_pos_of_pos ih _)

lemma epsSeq_le_eps0 (k : ℕ) : epsSeq cSK ε₀SK k ≤ ε₀SK := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      simp only [epsSeq, Function.iterate_succ_apply']
      have hpk := epsSeq_pos k
      have hsq : cSK * Real.sqrt (epsSeq cSK ε₀SK k) ≤ 1 := by
        have h1 : cSK ^ 2 * epsSeq cSK ε₀SK k ≤ 1 / 2 := by
          nlinarith [eps0_mul_c_sq_le, sq_nonneg cSK]
        have hsq' : (cSK * Real.sqrt (epsSeq cSK ε₀SK k)) ^ 2 ≤ 1 := by
          rw [mul_pow, Real.sq_sqrt hpk.le]; linarith
        exact (Real.le_sqrt_of_sq_le hsq').trans (by norm_num)
      have hrpow : epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) = epsSeq cSK ε₀SK k * Real.sqrt (epsSeq cSK ε₀SK k) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpk, Real.rpow_one, Real.sqrt_eq_rpow]
      change cSK * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) ≤ ε₀SK
      rw [hrpow]
      calc cSK * (epsSeq cSK ε₀SK k * Real.sqrt (epsSeq cSK ε₀SK k))
          = (cSK * Real.sqrt (epsSeq cSK ε₀SK k)) * epsSeq cSK ε₀SK k := by ring
        _ ≤ 1 * epsSeq cSK ε₀SK k := mul_le_mul_of_nonneg_right hsq hpk.le
        _ ≤ ε₀SK := by linarith

lemma c2_epsSeq_eq (k : ℕ) :
    cSK ^ 2 * epsSeq cSK ε₀SK k = (ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ k) := by
  induction k with
  | zero => simp [epsSeq]; ring
  | succ k ih =>
      have hstep : epsSeq cSK ε₀SK (k + 1) = cSK * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstep]
      have hpk := epsSeq_pos k
      have hc := cSK_pos
      have hr := mul_pos eps0_pos (sq_pos_of_pos hc)
      calc cSK ^ 2 * (cSK * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2))
          = (cSK ^ 2) ^ ((3 : ℝ) / 2) * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) := by
            have hc3 : (cSK ^ 2) ^ ((3 : ℝ) / 2) = cSK ^ 3 := by
              rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (sq_pos_of_pos hc),
                Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq hc.le]
              ring
            rw [hc3]; ring
        _ = (cSK ^ 2 * epsSeq cSK ε₀SK k) ^ ((3 : ℝ) / 2) := by
            rw [← Real.mul_rpow (sq_nonneg cSK) hpk.le]
        _ = ((ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ k)) ^ ((3 : ℝ) / 2) := by rw [ih]
        _ = (ε₀SK * cSK ^ 2) ^ (((3 / 2 : ℝ) ^ k) * ((3 : ℝ) / 2)) := by
            rw [← Real.rpow_mul hr.le]
        _ = (ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ (k + 1)) := by
            rw [pow_succ]; congr 1

lemma pow_M_le_epsSeq4 (k : ℕ) :
    (1 / 2 : ℝ) ^ M_of_level k ≤ 1 / 10000 * epsSeq cSK ε₀SK k ^ 4 := by
  have hc := cSK_pos
  have hc8 : 0 < cSK ^ 8 := pow_pos hc 8
  have hr : 0 < ε₀SK * cSK ^ 2 := mul_pos eps0_pos (sq_pos_of_pos hc)
  have hr1 : ε₀SK * cSK ^ 2 ≤ 1 := eps0_mul_c_sq_le.trans (by norm_num)
  have hpow2 : (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2) k
  have hr_pow : ((ε₀SK * cSK ^ 2) ^ 4) ^ ((2 : ℕ) ^ k) ≤ (cSK ^ 2 * epsSeq cSK ε₀SK k) ^ 4 := by
    rw [c2_epsSeq_eq, ← Real.rpow_natCast ((ε₀SK * cSK ^ 2) ^ 4),
      ← Real.rpow_natCast (ε₀SK * cSK ^ 2) 4, ← Real.rpow_mul hr.le,
      ← Real.rpow_natCast ((ε₀SK * cSK ^ 2) ^ _) 4, ← Real.rpow_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1
    rw [show (((2 : ℕ) ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by norm_cast]
    rw [mul_comm ((3 / 2 : ℝ) ^ k)]
    exact mul_le_mul_of_nonneg_left hpow2 (by norm_num)
  have hB1 := B0_le_inv
  have hB2 := pow_le_pow_left₀ (by positivity) B0_le_r4 ((2 : ℕ) ^ k)
  calc (1 / 2 : ℝ) ^ M_of_level k
      = (1 / 2 : ℝ) ^ B₀ * ((1 / 2 : ℝ) ^ B₀) ^ ((2 : ℕ) ^ k) := by
        dsimp [M_of_level]; rw [mul_add, mul_one, pow_add, pow_mul, mul_comm _ ((1 / 2 : ℝ) ^ B₀)]
    _ ≤ (1 / (10000 * cSK ^ 8 + 1)) * ((ε₀SK * cSK ^ 2) ^ 4) ^ ((2 : ℕ) ^ k) := by
        gcongr
    _ ≤ (1 / (10000 * cSK ^ 8)) * (cSK ^ 2 * epsSeq cSK ε₀SK k) ^ 4 := by
        have hinv : 1 / (10000 * cSK ^ 8 + 1) ≤ 1 / (10000 * cSK ^ 8) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact mul_le_mul hinv hr_pow (by positivity) (by positivity)
    _ = 1 / 10000 * epsSeq cSK ε₀SK k ^ 4 := by
        rw [mul_pow, show (cSK ^ 2) ^ 4 = cSK ^ 8 by ring]
        field_simp


noncomputable def gcCoreFn : ℕ × (ℤ × (ℤ × ℤ)) → QuatZ × QuatZ :=
  Classical.choose GL2QFT.Circuits.sk_gc_poly_spec

noncomputable def gcCoreFn_spec := Classical.choose_spec GL2QFT.Circuits.sk_gc_poly_spec

def gcCore (P : ℕ) (iq1 iq2 iq3 : ℤ) : QuatZ × QuatZ :=
  gcCoreFn (P, (iq1, (iq2, iq3)))

lemma gcCore_denom_pos {P : ℕ} (hP : 0 < P) (iq1 iq2 iq3 : ℤ) :
    0 < (gcCore P iq1 iq2 iq3).1.2 ∧ 0 < (gcCore P iq1 iq2 iq3).2.2 :=
  ⟨(gcCoreFn_spec.2.1 P iq1 iq2 iq3 hP).1, (gcCoreFn_spec.2.1 P iq1 iq2 iq3 hP).2.1⟩

lemma gcCore_normSq {P : ℕ} (hP : 0 < P) (iq1 iq2 iq3 : ℤ) :
    quatNormSq (quatZVal (gcCore P iq1 iq2 iq3).1) = 1 ∧
    quatNormSq (quatZVal (gcCore P iq1 iq2 iq3).2) = 1 :=
  ⟨(gcCoreFn_spec.2.1 P iq1 iq2 iq3 hP).2.2.1, (gcCoreFn_spec.2.1 P iq1 iq2 iq3 hP).2.2.2⟩

def gc (k : ℕ) (Δ : SU 2) : SU 2 × SU 2 :=
  let P : ℕ := 2 ^ M_of_level k
  let q := suToQuat Δ
  let iq1 := Int.floor ((P : ℝ) * q.x)
  let iq2 := Int.floor ((P : ℝ) * q.y)
  let iq3 := Int.floor ((P : ℝ) * q.z)
  let VW := gcCore P iq1 iq2 iq3
  have hnorm := gcCore_normSq (by positivity : 0 < P) iq1 iq2 iq3
  (quatSU (quatZVal VW.1) hnorm.1, quatSU (quatZVal VW.2) hnorm.2)

lemma gc_spec (k : ℕ) (Δ : SU 2) (hΔ : opDist 1 Δ < epsSeq cSK ε₀SK k) :
    opDist ((gc k Δ).1 * (gc k Δ).2 * (gc k Δ).1⁻¹ * (gc k Δ).2⁻¹) Δ <
      200 * epsSeq cSK ε₀SK k ^ ((3 : ℝ) / 2) ∧
    opDist 1 (gc k Δ).1 < 10 * Real.sqrt (epsSeq cSK ε₀SK k) ∧
    opDist 1 (gc k Δ).2 < 10 * Real.sqrt (epsSeq cSK ε₀SK k) := by
  obtain ⟨ε, hε_def⟩ : ∃ ε, ε = epsSeq cSK ε₀SK k := ⟨_, rfl⟩
  rw [← hε_def] at hΔ ⊢
  have hε_pos : 0 < ε := hε_def ▸ epsSeq_pos k
  have hε_le : ε ≤ 1 / 100 := hε_def ▸ ((epsSeq_le_eps0 k).trans eps0_le_hundredth)
  have hM_ge14 : 14 ≤ M_of_level k := by
    dsimp only [M_of_level]
    exact B0_ge14.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hpowM : (1 / 2 : ℝ) ^ M_of_level k ≤ 1 / 10000 * ε ^ 4 := by
    rw [hε_def]; exact pow_M_le_epsSeq4 k
  have hspec := gcCoreFn_spec.2.2.2 (M_of_level k) ε Δ hM_ge14 hε_pos hε_le hpowM hΔ
  dsimp only at hspec
  obtain ⟨V, W, hV, hW, hcomm, hV1, hW1⟩ := hspec
  have hgc1 : (gc k Δ).1 = V := by
    ext r c
    change (quatMat (quatZVal (gcCore (2 ^ M_of_level k)
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).x))
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).y))
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).z))).1)) r c = V.1 r c
    rw [hV]
    rfl
  have hgc2 : (gc k Δ).2 = W := by
    ext r c
    change (quatMat (quatZVal (gcCore (2 ^ M_of_level k)
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).x))
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).y))
      (Int.floor (((2 ^ M_of_level k : ℕ) : ℝ) * (suToQuat Δ).z))).2)) r c = W.1 r c
    rw [hW]
    rfl
  rw [hgc1, hgc2]
  exact ⟨hcomm, hV1, hW1⟩

/-! ### 2.4 Recursion Depth n_of_k and Final SK Bound -/

def C₀ : ℕ := Nat.ceil (1 / cSK ^ 2) + 1

lemma C0_ge1 : 1 ≤ C₀ := by dsimp [C₀]; omega
lemma inv_c2_le_C0 : 1 / cSK ^ 2 ≤ C₀ := by
  dsimp [C₀]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)

def nStep (M : ℕ) (st : ℕ × ℕ × ℕ) (_ : Bool) : ℕ × ℕ × ℕ :=
  if st.2.1 < M * st.2.2 then (st.1 + 1, 3 * st.2.1, 2 * st.2.2) else st

def n_of_k (k : ℕ) : ℕ :=
  let M := k + 4 + C₀
  ((List.replicate (2 * M) true).foldl (nStep M) (0, 1, 1)).1

lemma two_pow3_ge (n : ℕ) : (n + 2) * 2 ^ n ≤ 2 * 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have : (n + 3) * 2 ^ (n + 1) = (2 * n + 6) * 2 ^ n := by rw [pow_succ]; ring
      have h3 : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by rw [pow_succ]; ring
      have hn : (2 * n + 6) * 2 ^ n ≤ 3 * ((n + 2) * 2 ^ n) := by
        have : 2 * n + 6 ≤ 3 * (n + 2) := by omega
        calc (2 * n + 6) * 2 ^ n ≤ (3 * (n + 2)) * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) this
          _ = 3 * ((n + 2) * 2 ^ n) := by ring
      linarith

private lemma foldl_nStep_fixed (M : ℕ) :
    ∀ (L : List Bool) (s : ℕ × ℕ × ℕ), ¬ s.2.1 < M * s.2.2 → L.foldl (nStep M) s = s := by
  intro L
  induction L with
  | nil => intro s _; rfl
  | cons b L ih =>
      intro s hs
      simp only [List.foldl_cons]
      have h1 : nStep M s b = s := by simp [nStep, hs]
      rw [h1]
      exact ih s hs

lemma n_of_k_spec (k : ℕ) :
    let M := k + 4 + C₀
    let n := n_of_k k
    M * 2 ^ n ≤ 3 ^ n ∧
    5 ^ n ≤ 5 * M ^ 4 ∧
    2 ^ n ≤ 5 * M ^ 4 ∧
    epsSeq cSK ε₀SK n < (1 / 2 : ℝ) ^ (k + 4) := by
  set M := k + 4 + C₀
  have hM_pos : 1 ≤ M := by omega
  have hinv : ∀ (L : List Bool) (n : ℕ),
      (∀ m < n, 3 ^ m < M * 2 ^ m) →
      let res := L.foldl (nStep M) (n, 3 ^ n, 2 ^ n)
      res.2.1 = 3 ^ res.1 ∧ res.2.2 = 2 ^ res.1 ∧
      (∀ m < res.1, 3 ^ m < M * 2 ^ m) ∧
      (3 ^ res.1 < M * 2 ^ res.1 → res.1 = n + L.length) := by
    intro L
    induction L with
    | nil =>
        intro n hn
        exact ⟨rfl, rfl, hn, fun _ => by simp⟩
    | cons b L ih =>
        intro n hn
        simp only [List.foldl_cons, List.length_cons]
        by_cases hlt : 3 ^ n < M * 2 ^ n
        · have hs : nStep M (n, 3 ^ n, 2 ^ n) b = (n + 1, 3 ^ (n + 1), 2 ^ (n + 1)) := by
            simp only [nStep, hlt, ↓reduceIte, pow_succ']
          rw [hs]
          have hn' : ∀ m < n + 1, 3 ^ m < M * 2 ^ m := fun m hm => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
            · exact hn m h
            · exact hlt
          obtain ⟨r1, r2, r3, h4⟩ := ih (n + 1) hn'
          refine ⟨r1, r2, r3, fun h => by rw [h4 h]; omega⟩
        · have hs : nStep M (n, 3 ^ n, 2 ^ n) b = (n, 3 ^ n, 2 ^ n) := by
            simp only [nStep, hlt, ↓reduceIte]
          rw [hs]
          obtain ⟨r1, r2, r3, h4⟩ := ih n hn
          refine ⟨r1, r2, r3, fun h => absurd h ?_⟩
          rw [foldl_nStep_fixed M L (n, 3 ^ n, 2 ^ n) hlt]
          exact hlt
  obtain ⟨r1, r2, hmin, hdone⟩ := hinv (List.replicate (2 * M) true) 0 (fun _ h => absurd h (Nat.not_lt_zero _))
  set n := n_of_k k
  have hn_def : n = (List.foldl (nStep M) (0, 3 ^ 0, 2 ^ 0) (List.replicate (2 * M) true)).1 := rfl
  have hge : M * 2 ^ n ≤ 3 ^ n := by
    by_contra hlt
    have hlt' : 3 ^ n < M * 2 ^ n := not_le.mp hlt
    have hdone' := hdone (by rw [← hn_def]; exact hlt')
    have hn_eq : n = 2 * M := by rw [hn_def, hdone']; simp only [Nat.zero_add, List.length_replicate]
    have h2M := two_pow3_ge (2 * M)
    have hge2M : M * 2 ^ (2 * M) ≤ 3 ^ (2 * M) := by
      have hmul : 2 * (M * 2 ^ (2 * M)) ≤ (2 * M + 2) * 2 ^ (2 * M) := by
        have hle : 2 * M ≤ 2 * M + 2 := by omega
        calc 2 * (M * 2 ^ (2 * M)) = (2 * M) * 2 ^ (2 * M) := by ring
          _ ≤ (2 * M + 2) * 2 ^ (2 * M) := Nat.mul_le_mul_right _ hle
      omega
    rw [hn_eq] at hlt'
    omega
  have h5_le : 5 ^ n ≤ 5 * M ^ 4 := by
    cases hn_val : n with
    | zero =>
        have hM4 := Nat.one_le_pow 4 M hM_pos
        simp only [pow_zero]; omega
    | succ m =>
        have hm_lt : 3 ^ m < M * 2 ^ m := hmin m (by rw [← hn_def, hn_val]; exact Nat.lt_succ_self m)
        have h4 : (3 ^ m) ^ 4 < (M * 2 ^ m) ^ 4 := Nat.pow_lt_pow_left hm_lt (by norm_num)
        have h80 : 5 ^ m * (2 ^ m) ^ 4 ≤ (3 ^ m) ^ 4 := by
          calc 5 ^ m * (2 ^ m) ^ 4 = 5 ^ m * (2 ^ 4) ^ m := by rw [← pow_mul, mul_comm m 4, pow_mul]
            _ = (5 * 2 ^ 4) ^ m := (mul_pow 5 (2 ^ 4) m).symm
            _ = 80 ^ m := by norm_num
            _ ≤ 81 ^ m := Nat.pow_le_pow_left (by norm_num) m
            _ = (3 ^ 4) ^ m := by norm_num
            _ = (3 ^ m) ^ 4 := by rw [← pow_mul, mul_comm 4 m, pow_mul]
        have hlt2 : 5 ^ m * (2 ^ m) ^ 4 < M ^ 4 * (2 ^ m) ^ 4 := by
          calc 5 ^ m * (2 ^ m) ^ 4 ≤ (3 ^ m) ^ 4 := h80
            _ < (M * 2 ^ m) ^ 4 := h4
            _ = M ^ 4 * (2 ^ m) ^ 4 := by rw [mul_pow]
        have h5m : 5 ^ m ≤ M ^ 4 := (Nat.lt_of_mul_lt_mul_right hlt2).le
        calc 5 ^ (m + 1) = 5 * 5 ^ m := by rw [pow_succ']
          _ ≤ 5 * M ^ 4 := Nat.mul_le_mul_left 5 h5m
  have h2_le : 2 ^ n ≤ 5 * M ^ 4 := (Nat.pow_le_pow_left (by norm_num) n).trans h5_le
  have herr : epsSeq cSK ε₀SK n < (1 / 2 : ℝ) ^ (k + 4) := by
    have hc2 := c2_epsSeq_eq n
    have hr_le : ε₀SK * cSK ^ 2 ≤ 1 / 2 := eps0_mul_c_sq_le
    have hM_le : (M : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
      have : (M : ℝ) * (2 : ℝ) ^ n ≤ (3 : ℝ) ^ n := by exact_mod_cast hge
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact this
    have hpow_le : (ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ n) ≤ (1 / 2 : ℝ) ^ M := by
      have hr_pos : 0 < ε₀SK * cSK ^ 2 := mul_pos eps0_pos (sq_pos_of_pos cSK_pos)
      calc (ε₀SK * cSK ^ 2) ^ ((3 / 2 : ℝ) ^ n)
          ≤ (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ n) := Real.rpow_le_rpow hr_pos.le hr_le (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hM_le
        _ = (1 / 2 : ℝ) ^ M := Real.rpow_natCast _ M
    have hC0_lt : (C₀ : ℝ) < (2 : ℝ) ^ C₀ := by
      exact_mod_cast Nat.lt_two_pow_self (n := C₀)
    have hstep1 : cSK ^ 2 * epsSeq cSK ε₀SK n ≤ (1 / 2 : ℝ) ^ M := hc2.symm ▸ hpow_le
    calc epsSeq cSK ε₀SK n
        = (1 / cSK ^ 2) * (cSK ^ 2 * epsSeq cSK ε₀SK n) := by have := cSK_pos.ne'; field_simp
      _ ≤ (C₀ : ℝ) * (1 / 2 : ℝ) ^ M :=
          mul_le_mul inv_c2_le_C0 hstep1 (mul_pos (sq_pos_of_pos cSK_pos) (epsSeq_pos n)).le (by positivity)
      _ < (2 : ℝ) ^ C₀ * (1 / 2 : ℝ) ^ (k + 4 + C₀) := by
          exact mul_lt_mul_of_pos_right hC0_lt (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 4) := by
          rw [pow_add, show (1 / 2 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ C₀ = (1 / 2 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ C₀ by rfl]
          calc (2 : ℝ) ^ C₀ * ((1 / 2 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ C₀)
              = (1 / 2 : ℝ) ^ (k + 4) * ((2 : ℝ) ^ C₀ * (1 / 2 : ℝ) ^ C₀) := by ring
            _ = (1 / 2 : ℝ) ^ (k + 4) * ((2 * (1 / 2 : ℝ)) ^ C₀) := by rw [← mul_pow]
            _ = (1 / 2 : ℝ) ^ (k + 4) := by norm_num
  exact ⟨hge, h5_le, h2_le, herr⟩

end GL2QFT_SK_Sec2

namespace GL2QFT_SK_Sec3

open scoped BigOperators
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OAI.MetricKMedian.Binary.Automatic.Poly
open Polynomial

@[fun_prop] theorem int_add : Poly (fun x : ℤ × ℤ => x.1 + x.2) := ⟨PolyProgram.intAdd⟩
@[fun_prop] theorem int_sub : Poly (fun x : ℤ × ℤ => x.1 - x.2) := ⟨PolyProgram.intSub⟩
@[fun_prop] theorem int_mul : Poly (fun x : ℤ × ℤ => x.1 * x.2) := ⟨PolyProgram.intMul⟩
@[fun_prop] theorem int_neg : Poly (fun x : ℤ => -x) := ⟨PolyProgram.intNeg⟩
@[fun_prop] theorem int_abs : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
@[fun_prop] theorem int_ofNat : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
@[fun_prop] theorem int_lt : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := ⟨PolyProgram.intLT⟩
@[fun_prop] theorem int_eq : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := ⟨PolyProgram.intEQ⟩
@[fun_prop] theorem int_lt_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp int_lt (Poly.pair hf hg)
@[fun_prop] theorem int_le_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (int_lt_comp hg hf)
@[fun_prop] theorem int_eq_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp int_eq (Poly.pair hf hg)
@[fun_prop] theorem nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem nat_asList_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩

lemma enc_pair_len {α β : Type} [Coding α] [Coding β] (a : α) (b : β) :
    (enc (a, b)).length = 2 * (enc a).length + 1 + (enc b).length :=
  encodePair_length enc enc (a, b)

lemma enc_bool_len (b : Bool) : (enc b).length = 1 := rfl

lemma enc_nat_len (n : ℕ) : (enc n).length = n.bits.length := rfl

lemma enc_int_len (z : ℤ) : (enc z).length = 3 + z.natAbs.bits.length :=
  Signed.encode_length z

/-! ### splitFun -/

def splitStep (st : ℕ × (List Bool × List Bool)) (b : Bool) : ℕ × (List Bool × List Bool) :=
  if st.1 = 0 then (if b then 3 else 1, st.2)
  else if st.1 = 1 then (if b then (1, (true :: st.2.1, st.2.2)) else (2, (st.2.1, false :: st.2.2)))
  else if st.1 = 2 then (2, (st.2.1, b :: st.2.2))
  else st

@[fun_prop] theorem splitStep_poly :
    Poly (fun x : (ℕ × (List Bool × List Bool)) × Bool => splitStep x.1 x.2) := by
  unfold splitStep
  fun_prop

noncomputable def splitFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (List Bool × List Bool))))
      (enc (α := ℕ × (List Bool × List Bool)))
      (fun x : List Bool × (ℕ × (List Bool × List Bool)) => x.1.foldl splitStep x.2) := by
  refine PolyProgram.listFoldLinear splitStep_poly.program false 10 (fun st a => ?_)
  have henc : ∀ (n : ℕ) (p : List Bool × List Bool),
      (enc (n, p)).length = 2 * n.bits.length + 1 + (2 * (enc p.1).length + 1 + (enc p.2).length) := by
    intro n p; simp only [enc, Coding.encode, encodePair_length]
  rcases st with ⟨ph, ⟨xs, ys⟩⟩
  change (enc (splitStep (ph, (xs, ys)) a)).length ≤
    (enc (ph, (xs, ys))).length + 10 * (2 * (enc a).length + 1)
  have hb : (enc a).length = 1 := rfl
  have h0 : (0 : ℕ).bits.length = 0 := rfl
  have h1 : (1 : ℕ).bits.length = 1 := rfl
  have h2 : (2 : ℕ).bits.length = 2 := rfl
  have h3 : (3 : ℕ).bits.length = 2 := rfl
  have hcon : ∀ (x : Bool) (zs : List Bool), (enc (x :: zs)).length = 2 * 1 + 1 + (enc zs).length :=
    fun x zs => EncodedList.cons_length encodeBool x zs
  by_cases c0 : ph = 0
  · cases a <;> simp [splitStep, c0, henc, h3, hb] <;> try omega
  · by_cases c1 : ph = 1
    · cases a <;> simp [splitStep, c1, henc, h2, hcon, hb] <;> try omega
    · by_cases c2 : ph = 2
      · simp [splitStep, c2, henc, h2, hcon, hb]; omega
      · simp [splitStep, c0, c1, c2]

@[fun_prop] theorem splitFold_poly :
    Poly (fun x : List Bool × (ℕ × (List Bool × List Bool)) => x.1.foldl splitStep x.2) :=
  ⟨splitFoldProg⟩

@[fun_prop] theorem splitFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (List Bool × List Bool)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl splitStep (init x)) :=
  Poly.comp splitFold_poly (Poly.pair hxs hinit)

def splitFun (s : List Bool) : List Bool × List Bool :=
  (s.reverse.foldl splitStep (0, ([], []))).2

@[fun_prop] theorem splitFun_poly : Poly splitFun := by
  unfold splitFun; fun_prop

lemma splitStep_rep_true (k : ℕ) (xs ys : List Bool) :
    (List.replicate k true).foldl splitStep (1, (xs, ys)) = (1, (List.replicate k true ++ xs, ys)) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
      calc (List.replicate (k + 1) true).foldl splitStep (1, (xs, ys))
          = (List.replicate k true).foldl splitStep (1, (true :: xs, ys)) := by
            simp [List.replicate_succ, List.foldl_cons, splitStep]
        _ = (1, (List.replicate k true ++ (true :: xs), ys)) := ih (true :: xs)
        _ = (1, (List.replicate (k + 1) true ++ xs, ys)) := by
            rw [List.replicate_succ', List.append_assoc, List.singleton_append]

lemma splitStep_phase2 (ps xs ys : List Bool) :
    ps.foldl splitStep (2, (xs, ys)) = (2, (xs, ps.reverse ++ ys)) := by
  induction ps generalizing ys with
  | nil => simp
  | cons b ps ih =>
      simp only [List.foldl_cons, splitStep, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        ih, List.reverse_cons, List.append_assoc, List.singleton_append]

lemma encBin_ends_false (m : ℕ) : ∃ p : List Bool, LocalHamiltonian.encBin m = p ++ [false] :=
  ⟨(Nat.bits m).flatMap (fun β => [true, β]) ++ [false], by simp [LocalHamiltonian.encBin, List.append_assoc]⟩

lemma fieldData_encData_ends_false (D : FieldData) : ∃ p : List Bool, D.encData = p ++ [false] := by
  have hr : 0 < D.r := D.hr
  obtain ⟨u, hd⟩ : ∃ u, List.range D.r = u ++ [D.r - 1] :=
    ⟨List.range (D.r - 1), by rw [show D.r = (D.r - 1) + 1 by omega, List.range_succ]; simp⟩
  unfold FieldData.encData
  rw [show List.range 2 = [0, 1] by rfl, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hd]
  simp only [List.flatMap_append, List.flatMap_singleton]
  obtain ⟨q, hq⟩ := encBin_ends_false (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) (D.r - 1))
  rw [hq]
  simp only [← List.append_assoc]
  exact ⟨_, rfl⟩

lemma splitFun_spec (D : FieldData) (k : ℕ) :
    splitFun (D.encData ++ encNat k) = (List.replicate k true, D.encData) := by
  obtain ⟨p, hp⟩ := fieldData_encData_ends_false D
  have hrev : (D.encData ++ encNat k).reverse =
      false :: (List.replicate k true ++ [false] ++ p.reverse) := by
    rw [hp, encNat]
    simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
  unfold splitFun
  rw [hrev, List.foldl_cons]
  have h0 : splitStep (0, ([], [])) false = (1, ([], [])) := by simp [splitStep]
  rw [h0, List.append_assoc, List.foldl_append, splitStep_rep_true, List.append_nil,
    List.singleton_append, List.foldl_cons]
  have h1 : splitStep (1, (List.replicate k true, [])) false = (2, (List.replicate k true, [false])) := by
    simp [splitStep]
  rw [h1, splitStep_phase2, List.reverse_reverse, ← hp]

/-! ### sqrtNat -/

def sqrtStep (st : ℕ × (ℕ × ℕ)) (_ : Bool) : ℕ × (ℕ × ℕ) :=
  if st.2.1 + 1 < st.2.2 then
    let mid := (st.2.1 + st.2.2) / 2
    if mid * mid ≤ st.1 then (st.1, (mid, st.2.2)) else (st.1, (st.2.1, mid))
  else st

@[fun_prop] theorem sqrtStep_poly :
    Poly (fun x : (ℕ × (ℕ × ℕ)) × Bool => sqrtStep x.1 x.2) := by
  unfold sqrtStep
  fun_prop

noncomputable def sqrtFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (ℕ × ℕ))))
      (enc (α := ℕ × (ℕ × ℕ)))
      (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) := by
  refine PolyProgram.listFold sqrtStep_poly.program false (10 * X + 20) (fun as st pre suf _ => ?_)
  have hinv : ∀ (ls : List Bool) (s : ℕ × (ℕ × ℕ)),
      (ls.foldl sqrtStep s).1 = s.1 ∧
      (ls.foldl sqrtStep s).2.1 ≤ max s.2.1 s.2.2 ∧
      (ls.foldl sqrtStep s).2.2 ≤ max s.2.1 s.2.2 := by
    intro ls
    induction ls with
    | nil => intro s; simp
    | cons b ls ih =>
        intro s
        simp only [List.foldl_cons]
        have hstep : (sqrtStep s b).1 = s.1 ∧
            (sqrtStep s b).2.1 ≤ max s.2.1 s.2.2 ∧
            (sqrtStep s b).2.2 ≤ max s.2.1 s.2.2 := by
          dsimp only [sqrtStep]
          split_ifs with h1 h2
          · exact ⟨rfl, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _), le_max_right _ _⟩
          · exact ⟨rfl, le_max_left _ _, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _)⟩
          · exact ⟨rfl, le_max_left _ _, le_max_right _ _⟩
        have hrec := ih (sqrtStep s b)
        refine ⟨hrec.1.trans hstep.1, hrec.2.1.trans (max_le hstep.2.1 hstep.2.2),
          hrec.2.2.trans (max_le hstep.2.1 hstep.2.2)⟩
  rcases st with ⟨k, ⟨lo, hi⟩⟩
  obtain ⟨h1, h2, h3⟩ := hinv pre (k, (lo, hi))
  dsimp only at h1 h2 h3
  change (enc (pre.foldl sqrtStep (k, (lo, hi)))).length ≤
    (10 * X + 20).eval (enc (as, (k, (lo, hi)))).length
  have henc_st : ∀ s : ℕ × (ℕ × ℕ),
      (enc s).length = 2 * s.1.bits.length + 1 + (2 * s.2.1.bits.length + 1 + s.2.2.bits.length) := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  have hm1 := NatBinary.length_mono h2
  have hm2 := NatBinary.length_mono h3
  have hmmax : (max lo hi).bits.length ≤ lo.bits.length + hi.bits.length := by
    rcases le_total lo hi with h | h <;> simp [h]
  rw [henc_st (pre.foldl sqrtStep (k, (lo, hi))), enc_pair_len, henc_st (k, (lo, hi)), h1]
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  omega

@[fun_prop] theorem sqrtFold_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) :=
  ⟨sqrtFoldProg⟩

@[fun_prop] theorem sqrtFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (ℕ × ℕ)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl sqrtStep (init x)) :=
  Poly.comp sqrtFold_poly (Poly.pair hxs hinit)

def sqrtNat (K : ℕ) : ℕ :=
  ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1

@[fun_prop] theorem sqrtNat_poly : Poly sqrtNat := by
  unfold sqrtNat; fun_prop

lemma sqrtNat_eq (K : ℕ) : sqrtNat K = Nat.sqrt K := by
  have hinv : ∀ (ls : List Bool) (lo hi : ℕ),
      lo ^ 2 ≤ K → K < hi ^ 2 → lo < hi →
      let res := ls.foldl sqrtStep (K, (lo, hi))
      res.1 = K ∧ res.2.1 ^ 2 ≤ K ∧ K < res.2.2 ^ 2 ∧ res.2.1 < res.2.2 ∧
        res.2.2 - res.2.1 - 1 ≤ (hi - lo - 1) / 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro lo hi h1 h2 h3; simp [h1, h2, h3]
    | cons b ls ih =>
        intro lo hi h1 h2 h3
        simp only [List.foldl_cons, List.length_cons]
        by_cases hgap : lo + 1 < hi
        · set mid := (lo + hi) / 2
          have hlo_lt_mid : lo < mid := by omega
          have hmid_lt_hi : mid < hi := by omega
          by_cases hsq : mid * mid ≤ K
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (mid, hi)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih mid hi (by simpa [sq] using hsq) h2 hmid_lt_hi
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, mid)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            have hmid_gt : K < mid ^ 2 := by rw [sq]; omega
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo mid h1 hmid_gt hlo_lt_mid
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
        · have heq : hi = lo + 1 := by omega
          have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, hi)) := by simp [sqrtStep, hgap]
          rw [hs]
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo hi h1 h2 h3
          refine ⟨r1, r2, r3, r4, ?_⟩
          have : hi - lo - 1 = 0 := by omega
          rw [this, Nat.zero_div] at r5 ⊢
          exact r5
  obtain ⟨_, h1, h2, h3, h4⟩ := hinv (true :: K.bits) 0 (K + 1) (by simp) (by nlinarith) (by omega)
  simp only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel] at h4
  have hpow : K < 2 ^ (K.size + 1) := (Nat.lt_size_self K).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hzero : K / 2 ^ (K.bits.length + 1) = 0 :=
    Nat.div_eq_of_lt (by simpa only [Nat.size_eq_bits_len] using hpow)
  rw [hzero] at h4
  have hgap : ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.2 =
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1 := by omega
  rw [Nat.eq_sqrt]
  change ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 *
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 ≤ K ∧
    K < (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1) *
      (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1)
  refine ⟨by simpa only [sq] using h1, ?_⟩
  rw [← hgap]
  simpa only [sq] using h2

/-! ### Additional Poly @[fun_prop] helpers & List utilities -/

@[fun_prop] theorem nat_add : Poly (fun x : ℕ × ℕ => x.1 + x.2) := ⟨PolyProgram.natAdd⟩
@[fun_prop] theorem nat_sub : Poly (fun x : ℕ × ℕ => x.1 - x.2) := ⟨PolyProgram.natSub⟩
@[fun_prop] theorem nat_mul : Poly (fun x : ℕ × ℕ => x.1 * x.2) := ⟨PolyProgram.natMul⟩
@[fun_prop] theorem nat_lt : Poly (fun x : ℕ × ℕ => decide (x.1 < x.2)) := ⟨PolyProgram.natLT⟩
@[fun_prop] theorem nat_eq : Poly (fun x : ℕ × ℕ => decide (x.1 = x.2)) := ⟨PolyProgram.natEQ⟩

@[fun_prop] theorem nat_lt_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp nat_lt (Poly.pair hf hg)

@[fun_prop] theorem nat_le_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (nat_lt_comp hg hf)

@[fun_prop] theorem nat_eq_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp nat_eq (Poly.pair hf hg)

@[fun_prop] theorem list_cons {α : Type} [Coding α] :
    Poly (fun x : α × List α => x.1 :: x.2) := ⟨PolyProgram.listCons enc⟩

@[fun_prop] theorem list_headD {α : Type} [Coding α] [Inhabited α] :
    Poly (fun xs : List α => xs.head?.getD default) := ⟨PolyProgram.listHead enc default⟩

@[fun_prop] theorem list_isEmpty {α : Type} [Coding α] :
    Poly (fun xs : List α => xs.isEmpty) := ⟨PolyProgram.listIsEmpty enc⟩

@[fun_prop] theorem bool_and : Poly (fun x : Bool × Bool => x.1 && x.2) := ⟨PolyProgram.boolAnd⟩
@[fun_prop] theorem bool_or : Poly (fun x : Bool × Bool => x.1 || x.2) := ⟨PolyProgram.boolOr⟩

@[fun_prop] theorem list_cons_comp {α β : Type} [Coding α] [Coding β] {a : α → β} {xs : α → List β}
    (ha : Poly a) (hxs : Poly xs) : Poly (fun x => a x :: xs x) :=
  Poly.comp list_cons (Poly.pair ha hxs)

@[fun_prop] theorem list_take_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).take (n x)) :=
  Poly.comp list_take (Poly.pair hxs hn)

@[fun_prop] theorem list_drop_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).drop (n x)) :=
  Poly.comp list_drop (Poly.pair hxs hn)

@[fun_prop] theorem list_reverse_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) :
    Poly (fun x => (xs x).reverse) :=
  Poly.comp list_reverse hxs

@[fun_prop] theorem nat_add_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp nat_add (Poly.pair hf hg)

@[fun_prop] theorem nat_sub_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp nat_sub (Poly.pair hf hg)

@[fun_prop] theorem nat_mul_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp nat_mul (Poly.pair hf hg)

def listGetZero {α : Type} [Inhabited α] (xs : List α) (i : ℕ) : α :=
  (xs.drop i).head?.getD default

@[fun_prop] theorem list_getZero_poly {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => listGetZero x.1 x.2) := by
  unfold listGetZero; fun_prop

@[fun_prop] theorem list_getZero_poly_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {i : α → ℕ} (hxs : Poly xs) (hi : Poly i) :
    Poly (fun x => listGetZero (xs x) (i x)) :=
  Poly.comp list_getZero_poly (Poly.pair hxs hi)

lemma listGetZero_eq_getD {α : Type} [Inhabited α] (xs : List α) (i : ℕ) :
    listGetZero xs i = xs.getD i default := by
  unfold listGetZero
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
      cases i with
      | zero => simp
      | succ i => simp

/-! ### f1 (Re-scaling input k ↦ 4*k+102) -/

def scaleKStep (acc : List Bool) (_ : Bool) : List Bool :=
  true :: true :: true :: true :: acc

@[fun_prop] theorem scaleKStep_poly :
    Poly (fun x : List Bool × Bool => scaleKStep x.1 x.2) := by
  unfold scaleKStep; fun_prop

noncomputable def scaleKFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (encodeList encodeBool))
      (encodeList encodeBool)
      (fun x : List Bool × List Bool => x.1.foldl scaleKStep x.2) := by
  refine PolyProgram.listFoldLinear scaleKStep_poly.program false 10 (fun st a => ?_)
  change (enc (true :: true :: true :: true :: st)).length ≤
    (enc st).length + 10 * (2 * (enc a).length + 1)
  have hcon : ∀ (x : Bool) (zs : List Bool), (enc (x :: zs)).length = 3 + (enc zs).length :=
    fun x zs => EncodedList.cons_length encodeBool x zs
  have hb : (enc a).length = 1 := rfl
  simp only [hcon, hb]
  omega

@[fun_prop] theorem scaleKFold_poly :
    Poly (fun x : List Bool × List Bool => x.1.foldl scaleKStep x.2) :=
  ⟨scaleKFoldProg⟩

@[fun_prop] theorem scaleKFold_poly_comp {α : Type} [Coding α]
    {xs init : α → List Bool} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl scaleKStep (init x)) :=
  Poly.comp scaleKFold_poly (Poly.pair hxs hinit)

def f1List (s : List Bool) : List Bool :=
  let sp := splitFun s
  sp.2 ++ sp.1.foldl scaleKStep (List.replicate 102 true ++ [false])

@[fun_prop] theorem f1List_poly : Poly f1List := by
  unfold f1List; fun_prop

lemma scaleKStep_fold_spec (m : ℕ) (acc : List Bool) :
    (List.replicate m true).foldl scaleKStep acc = List.replicate (4 * m) true ++ acc := by
  induction m generalizing acc with
  | zero => simp
  | succ m ih =>
      calc (List.replicate (m + 1) true).foldl scaleKStep acc
          = (List.replicate m true).foldl scaleKStep (true :: true :: true :: true :: acc) := by
            simp [List.replicate_succ, List.foldl_cons, scaleKStep]
        _ = List.replicate (4 * m) true ++ (true :: true :: true :: true :: acc) := ih _
        _ = List.replicate (4 * m) true ++ (List.replicate 4 true ++ acc) := rfl
        _ = List.replicate (4 * (m + 1)) true ++ acc := by
            rw [← List.append_assoc, ← List.replicate_add, show 4 * m + 4 = 4 * (m + 1) by omega]

lemma f1List_spec (D : FieldData) (k : ℕ) :
    f1List (D.encData ++ encNat k) = D.encData ++ encNat (4 * k + 102) := by
  unfold f1List
  rw [splitFun_spec]
  dsimp only
  rw [scaleKStep_fold_spec, encNat, ← List.append_assoc (List.replicate (4 * k) true), ← List.replicate_add]

/-! ### parseU2 (Parsing encU2Approx in one pass) -/

def parseU2Step (st : ℕ × (Bool × (List Bool × List ℤ))) (b : Bool) :
    ℕ × (Bool × (List Bool × List ℤ)) :=
  if st.1 = 0 then
    if 8 ≤ st.2.2.2.length then st else (1, (b, ([], st.2.2.2)))
  else if st.1 = 1 then
    if b then (2, st.2) else (3, st.2)
  else if st.1 = 2 then
    (1, (st.2.1, (b :: st.2.2.1, st.2.2.2)))
  else if st.1 = 3 then
    let mag := Word.value st.2.2.1.reverse
    let v : ℤ := if st.2.1 then -(mag : ℤ) else (mag : ℤ)
    (0, (false, ([], v :: st.2.2.2)))
  else st

@[fun_prop] theorem parseU2Step_poly :
    Poly (fun x : (ℕ × (Bool × (List Bool × List ℤ))) × Bool => parseU2Step x.1 x.2) := by
  unfold parseU2Step; fun_prop

private lemma word_value_lt_pow (bs : List Bool) : Word.value bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [Word.value_nil]
  | cons b bs ih =>
      rw [Word.value_cons, List.length_cons, pow_succ]
      cases b <;> simp <;> omega

private lemma bits_len_of_lt_pow (m k : ℕ) (h : m < 2 ^ k) : m.bits.length ≤ k := by
  simpa only [← Nat.size_eq_bits_len] using Nat.size_le.mpr h

noncomputable def parseU2FoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (Bool × (List Bool × List ℤ)))))
      (enc (α := ℕ × (Bool × (List Bool × List ℤ))))
      (fun x : List Bool × (ℕ × (Bool × (List Bool × List ℤ))) => x.1.foldl parseU2Step x.2) := by
  refine PolyProgram.listFoldLinear parseU2Step_poly.program false 80 (fun st b => ?_)
  rcases st with ⟨ph, ⟨neg, ⟨bits, vals⟩⟩⟩
  have henc_st : ∀ p : ℕ, ∀ g : Bool, ∀ bs : List Bool, ∀ vs : List ℤ,
      (enc (p, (g, (bs, vs)))).length =
        2 * p.bits.length + 1 + (2 * 1 + 1 + (2 * (enc bs).length + 1 + (enc vs).length)) := by
    intro p g bs vs
    simp only [enc, Coding.encode, encodePair_length]
    rfl
  change (enc (parseU2Step (ph, (neg, (bits, vals))) b)).length ≤
    (enc (ph, (neg, (bits, vals)))).length + 80 * (2 * (enc b).length + 1)
  have hbits_ge : (enc ([] : List Bool)).length ≤ (enc bits).length := by simp [enc, Coding.encode, encodeList]
  have hcon_b : ∀ x : Bool, ∀ bs : List Bool, (enc (x :: bs)).length = 3 + (enc bs).length :=
    fun x bs => EncodedList.cons_length encodeBool x bs
  have hcon_z : ∀ z : ℤ, ∀ vs : List ℤ, (enc (z :: vs)).length = 2 * (3 + z.natAbs.bits.length) + 1 + (enc vs).length := by
    intro z vs
    change (encodeList enc (z :: vs)).length = 2 * (3 + z.natAbs.bits.length) + 1 + (encodeList enc vs).length
    rw [EncodedList.cons_length, enc_int_len]
  have hb : (enc b).length = 1 := rfl
  have h0 : (0 : ℕ).bits.length = 0 := rfl
  have h1 : (1 : ℕ).bits.length = 1 := rfl
  have h2 : (2 : ℕ).bits.length = 2 := rfl
  have h3 : (3 : ℕ).bits.length = 2 := rfl
  by_cases c0 : ph = 0
  · by_cases hlen : 8 ≤ vals.length
    · simp [parseU2Step, c0, hlen]
    · simp [parseU2Step, c0, hlen, henc_st, hb]
      have : (enc ([] : List Bool)).length = 0 := rfl
      omega
  · by_cases c1 : ph = 1
    · cases b <;> simp [parseU2Step, c1, henc_st, h2, h3, hb] <;> omega
    · by_cases c2 : ph = 2
      · simp [parseU2Step, c2, henc_st, h2, hcon_b, hb]; omega
      · by_cases c3 : ph = 3
        · set mag := Word.value bits.reverse
          have hmag_lt : mag < 2 ^ bits.length := by
            simpa [List.length_reverse] using word_value_lt_pow bits.reverse
          have hmag_bits : mag.bits.length ≤ bits.length := bits_len_of_lt_pow mag bits.length hmag_lt
          have henc_bits_len : (enc bits).length = 3 * bits.length := BooleanLists.length bits
          subst c3
          cases neg <;> simp [parseU2Step, henc_st, h3, hcon_z, henc_bits_len, hb] <;>
          · have hnil : (enc ([] : List Bool)).length = 0 := rfl
            rw [hnil]
            dsimp only [mag] at hmag_bits
            omega
        · simp [parseU2Step, c0, c1, c2, c3]

@[fun_prop] theorem parseU2Fold_poly :
    Poly (fun x : List Bool × (ℕ × (Bool × (List Bool × List ℤ))) => x.1.foldl parseU2Step x.2) :=
  ⟨parseU2FoldProg⟩

@[fun_prop] theorem parseU2Fold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (Bool × (List Bool × List ℤ))}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl parseU2Step (init x)) :=
  Poly.comp parseU2Fold_poly (Poly.pair hxs hinit)

def parseU2 (s : List Bool) : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let vs := (s.foldl parseU2Step (0, (false, ([], [])))).2.2.2.reverse
  (((listGetZero vs 0, listGetZero vs 1), (listGetZero vs 2, listGetZero vs 3)),
   ((listGetZero vs 4, listGetZero vs 5), (listGetZero vs 6, listGetZero vs 7)))

@[fun_prop] theorem parseU2_poly : Poly parseU2 := by
  unfold parseU2; fun_prop

lemma parseU2Step_encBin (m : ℕ) (neg : Bool) (bs : List Bool) (vs : List ℤ) :
    ((LocalHamiltonian.encBin m).foldl parseU2Step (1, (neg, (bs, vs)))) =
      (0, (false, ([], (if neg then -(Word.value (bs.reverse ++ m.bits) : ℤ)
          else (Word.value (bs.reverse ++ m.bits) : ℤ)) :: vs))) := by
  have hloop : ∀ ls : List Bool, ∀ bs0 : List Bool,
      ((ls.flatMap (fun β => [true, β])).foldl parseU2Step (1, (neg, (bs0, vs)))) =
        (1, (neg, (ls.reverse ++ bs0, vs))) := by
    intro ls
    induction ls with
    | nil => intro bs0; simp
    | cons β ls ih =>
        intro bs0
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 : parseU2Step (1, (neg, (bs0, vs))) true = (2, (neg, (bs0, vs))) := by simp [parseU2Step]
        have h2 : parseU2Step (2, (neg, (bs0, vs))) β = (1, (neg, (β :: bs0, vs))) := by simp [parseU2Step]
        rw [h1, h2, ih (β :: bs0), List.reverse_cons, List.append_assoc, List.singleton_append]
  unfold LocalHamiltonian.encBin
  rw [List.foldl_append, hloop m.bits bs]
  simp only [List.foldl_cons, List.foldl_nil]
  have h1 : parseU2Step (1, (neg, (m.bits.reverse ++ bs, vs))) false =
      (3, (neg, (m.bits.reverse ++ bs, vs))) := by simp [parseU2Step]
  have h2 : parseU2Step (3, (neg, (m.bits.reverse ++ bs, vs))) false =
      (0, (false, ([], (if neg then -(Word.value (m.bits.reverse ++ bs).reverse : ℤ)
        else (Word.value (m.bits.reverse ++ bs).reverse : ℤ)) :: vs))) := by simp [parseU2Step]
  rw [h1, h2, List.reverse_append, List.reverse_reverse]

lemma parseU2Step_encSignedNat (z : ℤ) (vals : List ℤ) (hv : vals.length < 8) :
    ((encSignedNat z).foldl parseU2Step (0, (false, ([], vals)))) = (0, (false, ([], z :: vals))) := by
  unfold encSignedNat
  have h1 : (if z < 0 then [true] else [false]).foldl parseU2Step (0, (false, ([], vals))) =
      (1, (decide (z < 0), ([], vals))) := by
    by_cases hz : z < 0 <;> simp [hz, parseU2Step, show ¬ 8 ≤ vals.length by omega]
  rw [List.foldl_append, h1, parseU2Step_encBin, List.reverse_nil, List.nil_append, Word.value_bits]
  by_cases hz : z < 0
  · have hna : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz.le
    simp [hz, hna]
  · have hna : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (not_lt.mp hz)
    simp [hz, hna]

lemma parseU2_spec (a00 a01 a10 a11 : ℤ × ℤ) :
    parseU2 (encU2Approx a00 a01 a10 a11) = ((a00, a01), (a10, a11)) := by
  unfold parseU2 encU2Approx encDyadicC
  simp only [List.foldl_append]
  rw [parseU2Step_encSignedNat a00.1 [] (by simp)]
  rw [parseU2Step_encSignedNat a00.2 _ (by simp)]
  rw [parseU2Step_encSignedNat a01.1 _ (by simp)]
  rw [parseU2Step_encSignedNat a01.2 _ (by simp)]
  rw [parseU2Step_encSignedNat a10.1 _ (by simp)]
  rw [parseU2Step_encSignedNat a10.2 _ (by simp)]
  rw [parseU2Step_encSignedNat a11.1 _ (by simp)]
  rw [parseU2Step_encSignedNat a11.2 _ (by simp)]
  simp [listGetZero]

/-! ### pow2Cap & n_of_k -/

def pow2Cap (capList : List Bool) (m : ℕ) : ℕ :=
  (capList.take m).foldl (fun acc _ => 2 * acc) 1

noncomputable def pow2FoldProg :
    PolyProgram (encodePair (encodeList encodeBool) Nat.bits) Nat.bits
      (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) := by
  have hstep : Poly (fun x : ℕ × Bool => 2 * x.1) := by fun_prop
  refine PolyProgram.listFoldLinear hstep.program false 5 (fun n b => ?_)
  change (2 * n).bits.length ≤ n.bits.length + 5 * (2 * (enc b).length + 1)
  have hle : (2 * n).bits.length ≤ n.bits.length + 1 := by
    have : 2 * n = n + n := by omega
    rw [this]; have := NatBinary.add_length n n; omega
  have hb : (enc b).length = 1 := rfl
  omega

@[fun_prop] theorem pow2Fold_poly :
    Poly (fun x : List Bool × ℕ => x.1.foldl (fun acc _ => 2 * acc) x.2) :=
  ⟨pow2FoldProg⟩

@[fun_prop] theorem pow2Fold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (fun acc _ => 2 * acc) (init x)) :=
  Poly.comp pow2Fold_poly (Poly.pair hxs hinit)

@[fun_prop] theorem pow2Cap_poly : Poly (fun x : List Bool × ℕ => pow2Cap x.1 x.2) := by
  unfold pow2Cap; fun_prop

lemma pow2Cap_eq {capList : List Bool} {m : ℕ} (hm : m ≤ capList.length) :
    pow2Cap capList m = 2 ^ m := by
  have hlen : (capList.take m).length = m := List.length_take_of_le hm
  have hfold : ∀ ls : List Bool, ∀ acc : ℕ,
      ls.foldl (fun a _ => 2 * a) acc = acc * 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons _ ls ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, ih, pow_succ']
        ring
  unfold pow2Cap
  rw [hfold, hlen, one_mul]

def nStepFull (st : ℕ × (ℕ × (ℕ × ℕ))) (_ : Bool) : ℕ × (ℕ × (ℕ × ℕ)) :=
  if st.2.2.1 < st.1 * st.2.2.2 then (st.1, (st.2.1 + 1, (3 * st.2.2.1, 2 * st.2.2.2))) else st

@[fun_prop] theorem nStepFull_poly :
    Poly (fun x : (ℕ × (ℕ × (ℕ × ℕ))) × Bool => nStepFull x.1 x.2) := by
  unfold nStepFull; fun_prop

noncomputable def nFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (ℕ × (ℕ × ℕ)))))
      (enc (α := ℕ × (ℕ × (ℕ × ℕ))))
      (fun x : List Bool × (ℕ × (ℕ × (ℕ × ℕ))) => x.1.foldl nStepFull x.2) := by
  refine PolyProgram.listFoldLinear nStepFull_poly.program false 30 (fun st b => ?_)
  rcases st with ⟨M, ⟨n, ⟨p3, p2⟩⟩⟩
  have henc_st : ∀ a0 a1 a2 a3 : ℕ,
      (enc (a0, (a1, (a2, a3)))).length =
        2 * a0.bits.length + 1 + (2 * a1.bits.length + 1 + (2 * a2.bits.length + 1 + a3.bits.length)) := by
    intro a0 a1 a2 a3; simp only [enc, Coding.encode, encodePair_length]
  change (enc (nStepFull (M, (n, (p3, p2))) b)).length ≤
    (enc (M, (n, (p3, p2)))).length + 30 * (2 * (enc b).length + 1)
  have hadd1 := NatBinary.add_length n 1
  have h1len : (1 : ℕ).bits.length = 1 := rfl
  have h3len : (3 * p3).bits.length ≤ p3.bits.length + 2 := by
    have hA := NatBinary.add_length p3 p3
    have hB := NatBinary.add_length (p3 + p3) p3
    have : 3 * p3 = p3 + p3 + p3 := by omega
    rw [this]; omega
  have h2len : (2 * p2).bits.length ≤ p2.bits.length + 1 := by
    have hA := NatBinary.add_length p2 p2
    have : 2 * p2 = p2 + p2 := by omega
    rw [this]; omega
  have hb : (enc b).length = 1 := rfl
  by_cases hlt : p3 < M * p2
  · simp only [nStepFull, hlt, ↓reduceIte, henc_st, hb]
    omega
  · simp only [nStepFull, hlt, ↓reduceIte]; omega

@[fun_prop] theorem nFold_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × (ℕ × ℕ))) => x.1.foldl nStepFull x.2) :=
  ⟨nFoldProg⟩

@[fun_prop] theorem nFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (ℕ × (ℕ × ℕ))} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl nStepFull (init x)) :=
  Poly.comp nFold_poly (Poly.pair hxs hinit)

def nOfM (capList : List Bool) (M : ℕ) : ℕ :=
  ((capList.take (2 * M)).foldl nStepFull (M, (0, (1, 1)))).2.1

@[fun_prop] theorem nOfM_poly : Poly (fun x : List Bool × ℕ => nOfM x.1 x.2) := by
  unfold nOfM; fun_prop

/-! ### Additional _comp @[fun_prop] Combinators -/

@[fun_prop] theorem int_add_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp int_add (Poly.pair hf hg)
@[fun_prop] theorem int_sub_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp int_sub (Poly.pair hf hg)
@[fun_prop] theorem int_mul_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp int_mul (Poly.pair hf hg)
@[fun_prop] theorem int_neg_comp {α : Type} [Coding α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun x => -f x) := Poly.comp int_neg hf
@[fun_prop] theorem int_abs_comp {α : Type} [Coding α] {f : α → ℤ} (hf : Poly f) :
    Poly (fun x => (f x).natAbs) := Poly.comp int_abs hf
@[fun_prop] theorem int_ofNat_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => (f x : ℤ)) := Poly.comp int_ofNat hf
@[fun_prop] theorem nat_div_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) := Poly.comp nat_div (Poly.pair hf hg)
@[fun_prop] theorem nat_mod_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) := Poly.comp nat_mod (Poly.pair hf hg)
@[fun_prop] theorem nat_asList_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => (f x).bits) := Poly.comp nat_asList_poly hf
@[fun_prop] theorem bool_and_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp bool_and (Poly.pair hf hg)
@[fun_prop] theorem bool_or_comp {α : Type} [Coding α] {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp bool_or (Poly.pair hf hg)
@[fun_prop] theorem bool_not_comp {α : Type} [Coding α] {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !(f x)) := Poly.comp Poly.bool_not hf
@[fun_prop] theorem list_tail_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).tail) :=
  Poly.comp (Poly.list_tail (α := β)) hxs
@[fun_prop] theorem list_isEmpty_comp {α β : Type} [Coding α] [Coding β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).isEmpty) :=
  Poly.comp (list_isEmpty (α := β)) hxs
@[fun_prop] theorem list_length_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).length) :=
  Poly.comp (Poly.list_length (α := β)) hxs
@[fun_prop] theorem list_append_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs ys : α → List β} (hxs : Poly xs) (hys : Poly ys) : Poly (fun x => xs x ++ ys x) :=
  Poly.comp (Poly.list_append (α := β)) (Poly.pair hxs hys)
@[fun_prop] theorem list_headD_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) : Poly (fun x => (xs x).head?.getD default) :=
  Poly.comp (list_headD (α := β)) hxs
@[fun_prop] theorem nat_max_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => max (f x) (g x)) := by
  have h : (fun x => max (f x) (g x)) = fun x => if decide (f x ≤ g x) then g x else f x := by
    funext x
    by_cases hle : f x ≤ g x
    · simp [hle]
    · simp [hle, Nat.le_of_not_ge hle]
  rw [h]
  exact Poly.ite (nat_le_comp hf hg) hg hf
@[fun_prop] theorem pow2Cap_poly_comp {α : Type} [Coding α]
    {cs : α → List Bool} {m : α → ℕ} (hcs : Poly cs) (hm : Poly m) :
    Poly (fun x => pow2Cap (cs x) (m x)) := by
  change Poly (fun x => (fun p : List Bool × ℕ => pow2Cap p.1 p.2) (cs x, m x))
  exact Automatic.Poly.comp (f := fun p : List Bool × ℕ => pow2Cap p.1 p.2) pow2Cap_poly (Automatic.Poly.pair hcs hm)
@[fun_prop] theorem nOfM_poly_comp {α : Type} [Coding α]
    {cs : α → List Bool} {m : α → ℕ} (hcs : Poly cs) (hm : Poly m) :
    Poly (fun x => nOfM (cs x) (m x)) := by
  change Poly (fun x => (fun p : List Bool × ℕ => nOfM p.1 p.2) (cs x, m x))
  exact Automatic.Poly.comp (f := fun p : List Bool × ℕ => nOfM p.1 p.2) nOfM_poly (Automatic.Poly.pair hcs hm)
@[fun_prop] theorem sqrtNat_poly_comp {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => sqrtNat (f x)) :=
  Poly.comp sqrtNat_poly hf
@[fun_prop] theorem parseU2_poly_comp {α : Type} [Coding α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun x => parseU2 (f x)) :=
  Poly.comp parseU2_poly hf

/-! ### Exact Quaternion and Z[√2] Poly Ops -/

abbrev ZS2P := ℤ × ℤ
abbrev Q4S2P := (ZS2P × ZS2P) × (ZS2P × ZS2P)
abbrev QuatS2P := Q4S2P × ℕ
abbrev Q4ZP := (ℤ × ℤ) × (ℤ × ℤ)
abbrev QuatZP := Q4ZP × ℕ

def quatS2OneP : QuatS2P := ((((1, 0), (0, 0)), ((0, 0), (0, 0))), 0)
def quatZOneP : QuatZP := (((1, 0), (0, 0)), 1)

def zs2AddP (x : ZS2P × ZS2P) : ZS2P := (x.1.1 + x.2.1, x.1.2 + x.2.2)
def zs2SubP (x : ZS2P × ZS2P) : ZS2P := (x.1.1 - x.2.1, x.1.2 - x.2.2)
def zs2NegP (x : ZS2P) : ZS2P := (-x.1, -x.2)
def zs2ScaleP (x : ℤ × ZS2P) : ZS2P := (x.1 * x.2.1, x.1 * x.2.2)
def zs2MulP (x : ZS2P × ZS2P) : ZS2P :=
  (x.1.1 * x.2.1 + 2 * x.1.2 * x.2.2, x.1.1 * x.2.2 + x.1.2 * x.2.1)

@[fun_prop] theorem zs2AddP_poly : Poly zs2AddP := by unfold zs2AddP; fun_prop
@[fun_prop] theorem zs2SubP_poly : Poly zs2SubP := by unfold zs2SubP; fun_prop
@[fun_prop] theorem zs2NegP_poly : Poly zs2NegP := by unfold zs2NegP; fun_prop
@[fun_prop] theorem zs2ScaleP_poly : Poly zs2ScaleP := by unfold zs2ScaleP; fun_prop
@[fun_prop] theorem zs2MulP_poly : Poly zs2MulP := by unfold zs2MulP; fun_prop

@[fun_prop] theorem zs2AddP_poly_comp {α : Type} [Coding α] {a b : α → ZS2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => zs2AddP (a x, b x)) := Poly.comp zs2AddP_poly (Poly.pair ha hb)
@[fun_prop] theorem zs2SubP_poly_comp {α : Type} [Coding α] {a b : α → ZS2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => zs2SubP (a x, b x)) := Poly.comp zs2SubP_poly (Poly.pair ha hb)
@[fun_prop] theorem zs2NegP_poly_comp {α : Type} [Coding α] {a : α → ZS2P} (ha : Poly a) :
    Poly (fun x => zs2NegP (a x)) := Poly.comp zs2NegP_poly ha
@[fun_prop] theorem zs2ScaleP_poly_comp {α : Type} [Coding α] {c : α → ℤ} {a : α → ZS2P} (hc : Poly c) (ha : Poly a) :
    Poly (fun x => zs2ScaleP (c x, a x)) := Poly.comp zs2ScaleP_poly (Poly.pair hc ha)
@[fun_prop] theorem zs2MulP_poly_comp {α : Type} [Coding α] {a b : α → ZS2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => zs2MulP (a x, b x)) := Poly.comp zs2MulP_poly (Poly.pair ha hb)

def nonnegZS2P (x : ZS2P) : Bool :=
  if 0 ≤ x.1 then
    if 0 ≤ x.2 then true else decide (2 * x.2 * x.2 ≤ x.1 * x.1)
  else
    if 0 ≤ x.2 then decide (x.1 * x.1 ≤ 2 * x.2 * x.2) else false

@[fun_prop] theorem nonnegZS2P_poly : Poly nonnegZS2P := by unfold nonnegZS2P; fun_prop
@[fun_prop] theorem nonnegZS2P_poly_comp {α : Type} [Coding α] {f : α → ZS2P} (hf : Poly f) :
    Poly (fun x => nonnegZS2P (f x)) := Poly.comp nonnegZS2P_poly hf

def ltZS2P (x : ZS2P × ZS2P) : Bool := !(nonnegZS2P (zs2SubP x))

@[fun_prop] theorem ltZS2P_poly : Poly ltZS2P := by unfold ltZS2P; fun_prop
@[fun_prop] theorem ltZS2P_poly_comp {α : Type} [Coding α] {a b : α → ZS2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => ltZS2P (a x, b x)) := Poly.comp ltZS2P_poly (Poly.pair ha hb)

def intFloorDivP (x : ℤ × ℕ) : ℤ :=
  if 0 ≤ x.1 then ((x.1.natAbs / x.2 : ℕ) : ℤ)
  else if x.1.natAbs % x.2 = 0 then -((x.1.natAbs / x.2 : ℕ) : ℤ)
  else -(((x.1.natAbs / x.2 : ℕ) : ℤ) + 1)

@[fun_prop] theorem intFloorDivP_poly : Poly intFloorDivP := by unfold intFloorDivP; fun_prop
@[fun_prop] theorem intFloorDivP_poly_comp {α : Type} [Coding α] {z : α → ℤ} {q : α → ℕ}
    (hz : Poly z) (hq : Poly q) : Poly (fun x => intFloorDivP (z x, q x)) :=
  Poly.comp intFloorDivP_poly (Poly.pair hz hq)

def floorZS2DivP (x : ZS2P × ℕ) : ℤ :=
  let s := sqrtNat (2 * x.1.2.natAbs * x.1.2.natAbs)
  let z0 : ℤ := if 0 ≤ x.1.2 then (s : ℤ) else -((s : ℤ) + 1)
  let m0 := intFloorDivP (x.1.1 + z0, x.2)
  if nonnegZS2P (zs2SubP (x.1, ((m0 + 1) * (x.2 : ℤ), 0))) then m0 + 1 else m0

@[fun_prop] theorem floorZS2DivP_poly : Poly floorZS2DivP := by unfold floorZS2DivP; fun_prop
@[fun_prop] theorem floorZS2DivP_poly_comp {α : Type} [Coding α] {x : α → ZS2P} {q : α → ℕ}
    (hx : Poly x) (hq : Poly q) : Poly (fun a => floorZS2DivP (x a, q a)) :=
  Poly.comp floorZS2DivP_poly (Poly.pair hx hq)

def q4s2ConjP (q : Q4S2P) : Q4S2P := ((q.1.1, zs2NegP q.1.2), (zs2NegP q.2.1, zs2NegP q.2.2))
def q4zToS2P (a : Q4ZP) : Q4S2P := (((a.1.1, 0), (a.1.2, 0)), ((a.2.1, 0), (a.2.2, 0)))

@[fun_prop] theorem q4s2ConjP_poly : Poly q4s2ConjP := by unfold q4s2ConjP; fun_prop
@[fun_prop] theorem q4s2ConjP_poly_comp {α : Type} [Coding α] {q : α → Q4S2P} (hq : Poly q) :
    Poly (fun x => q4s2ConjP (q x)) := Poly.comp q4s2ConjP_poly hq
@[fun_prop] theorem q4zToS2P_poly : Poly q4zToS2P := by unfold q4zToS2P; fun_prop
@[fun_prop] theorem q4zToS2P_poly_comp {α : Type} [Coding α] {a : α → Q4ZP} (ha : Poly a) :
    Poly (fun x => q4zToS2P (a x)) := Poly.comp q4zToS2P_poly ha

def q4s2MulP (x : Q4S2P × Q4S2P) : Q4S2P :=
  let a := x.1
  let b := x.2
  ((zs2SubP (zs2SubP (zs2SubP (zs2MulP (a.1.1, b.1.1), zs2MulP (a.1.2, b.1.2)),
      zs2MulP (a.2.1, b.2.1)), zs2MulP (a.2.2, b.2.2)),
    zs2SubP (zs2AddP (zs2AddP (zs2MulP (a.1.1, b.1.2), zs2MulP (a.1.2, b.1.1)),
      zs2MulP (a.2.1, b.2.2)), zs2MulP (a.2.2, b.2.1))),
   (zs2AddP (zs2AddP (zs2SubP (zs2MulP (a.1.1, b.2.1), zs2MulP (a.1.2, b.2.2)),
      zs2MulP (a.2.1, b.1.1)), zs2MulP (a.2.2, b.1.2)),
    zs2AddP (zs2SubP (zs2AddP (zs2MulP (a.1.1, b.2.2), zs2MulP (a.1.2, b.2.1)),
      zs2MulP (a.2.1, b.1.2)), zs2MulP (a.2.2, b.1.1))))

@[fun_prop] theorem q4s2MulP_poly : Poly q4s2MulP := by unfold q4s2MulP; fun_prop
@[fun_prop] theorem q4s2MulP_poly_comp {α : Type} [Coding α] {a b : α → Q4S2P} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => q4s2MulP (a x, b x)) := Poly.comp q4s2MulP_poly (Poly.pair ha hb)

def quatZMulS2InvCap (x : List Bool × (QuatZP × QuatS2P)) : Q4S2P × ℕ :=
  (q4s2MulP (q4zToS2P x.2.1.1, q4s2ConjP x.2.2.1), x.2.1.2 * pow2Cap x.1 x.2.2.2)

@[fun_prop] theorem quatZMulS2InvCap_poly : Poly quatZMulS2InvCap := by unfold quatZMulS2InvCap; fun_prop
@[fun_prop] theorem quatZMulS2InvCap_poly_comp {α : Type} [Coding α]
    {cs : α → List Bool} {a : α → QuatZP} {b : α → QuatS2P}
    (hcs : Poly cs) (ha : Poly a) (hb : Poly b) :
    Poly (fun x => quatZMulS2InvCap (cs x, (a x, b x))) :=
  Poly.comp quatZMulS2InvCap_poly (Poly.pair hcs (Poly.pair ha hb))

/-! ### seqQuatS2P via PolyProgram.listFold & invSeqP -/

def gateQ4S2P (g : ℕ) : Q4S2P :=
  if g = 0 then (((0, 0), (-4, 0)), ((0, 0), (0, 0)))
  else if g = 1 then (((0, 0), (4, 0)), ((0, 0), (0, 0)))
  else if g = 2 then (((0, 0), (0, 0)), ((0, 0), (-4, 0)))
  else if g = 3 then (((0, 0), (0, 0)), ((0, 0), (4, 0)))
  else if g = 4 then (((2, 1), (0, -1)), ((-2, 1), (0, 1)))
  else (((2, 1), (0, 1)), ((2, -1), (0, -1)))

@[fun_prop] theorem gateQ4S2P_poly : Poly gateQ4S2P := by unfold gateQ4S2P; fun_prop
@[fun_prop] theorem gateQ4S2P_poly_comp {α : Type} [Coding α] {g : α → ℕ} (hg : Poly g) :
    Poly (fun x => gateQ4S2P (g x)) := Poly.comp gateQ4S2P_poly hg

def seqQuatStep (st : QuatS2P) (g : ℕ) : QuatS2P :=
  (q4s2MulP (st.1, gateQ4S2P g), st.2 + 2)

@[fun_prop] theorem seqQuatStep_poly : Poly (fun x : QuatS2P × ℕ => seqQuatStep x.1 x.2) := by
  unfold seqQuatStep; fun_prop

def q4s2Bound (q : Q4S2P) : ℕ :=
  max (max (max q.1.1.1.natAbs q.1.1.2.natAbs) (max q.1.2.1.natAbs q.1.2.2.natAbs))
      (max (max q.2.1.1.natAbs q.2.1.2.natAbs) (max q.2.2.1.natAbs q.2.2.2.natAbs))

private lemma q4s2Bound_gate (g : ℕ) : q4s2Bound (gateQ4S2P g) ≤ 4 := by
  unfold gateQ4S2P q4s2Bound
  split_ifs <;> decide

private lemma natAbs_four_le (a b c d : ℤ) (K : ℕ)
    (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ K) (hc : c.natAbs ≤ K) (hd : d.natAbs ≤ K) :
    (a - b - c - d).natAbs ≤ 4 * K ∧
    (a + b + c - d).natAbs ≤ 4 * K ∧
    (a - b + c + d).natAbs ≤ 4 * K ∧
    (a + b - c + d).natAbs ≤ 4 * K := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := Int.natAbs_sub_le (a - b - c) d
    have h2 := Int.natAbs_sub_le (a - b) c
    have h3 := Int.natAbs_sub_le a b
    omega
  · have h1 := Int.natAbs_sub_le (a + b + c) d
    have h2 := Int.natAbs_add_le (a + b) c
    have h3 := Int.natAbs_add_le a b
    omega
  · have h1 := Int.natAbs_add_le (a - b + c) d
    have h2 := Int.natAbs_add_le (a - b) c
    have h3 := Int.natAbs_sub_le a b
    omega
  · have h1 := Int.natAbs_add_le (a + b - c) d
    have h2 := Int.natAbs_sub_le (a + b) c
    have h3 := Int.natAbs_add_le a b
    omega

private lemma q4s2Bound_mul_le (a b : Q4S2P) (hb : q4s2Bound b ≤ 4) :
    q4s2Bound (q4s2MulP (a, b)) ≤ 64 * q4s2Bound a := by
  set M := q4s2Bound a
  have ha :
      a.1.1.1.natAbs ≤ M ∧ a.1.1.2.natAbs ≤ M ∧
      a.1.2.1.natAbs ≤ M ∧ a.1.2.2.natAbs ≤ M ∧
      a.2.1.1.natAbs ≤ M ∧ a.2.1.2.natAbs ≤ M ∧
      a.2.2.1.natAbs ≤ M ∧ a.2.2.2.natAbs ≤ M := by
    dsimp [M, q4s2Bound]
    exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩ := ha
  have hbm' :
      b.1.1.1.natAbs ≤ q4s2Bound b ∧ b.1.1.2.natAbs ≤ q4s2Bound b ∧
      b.1.2.1.natAbs ≤ q4s2Bound b ∧ b.1.2.2.natAbs ≤ q4s2Bound b ∧
      b.2.1.1.natAbs ≤ q4s2Bound b ∧ b.2.1.2.natAbs ≤ q4s2Bound b ∧
      b.2.2.1.natAbs ≤ q4s2Bound b ∧ b.2.2.2.natAbs ≤ q4s2Bound b := by
    dsimp [q4s2Bound]
    exact ⟨le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hb1 : b.1.1.1.natAbs ≤ 4 := le_trans hbm'.1 hb
  have hb2 : b.1.1.2.natAbs ≤ 4 := le_trans hbm'.2.1 hb
  have hb3 : b.1.2.1.natAbs ≤ 4 := le_trans hbm'.2.2.1 hb
  have hb4 : b.1.2.2.natAbs ≤ 4 := le_trans hbm'.2.2.2.1 hb
  have hb5 : b.2.1.1.natAbs ≤ 4 := le_trans hbm'.2.2.2.2.1 hb
  have hb6 : b.2.1.2.natAbs ≤ 4 := le_trans hbm'.2.2.2.2.2.1 hb
  have hb7 : b.2.2.1.natAbs ≤ 4 := le_trans hbm'.2.2.2.2.2.2.1 hb
  have hb8 : b.2.2.2.natAbs ≤ 4 := le_trans hbm'.2.2.2.2.2.2.2 hb
  have hzm : ∀ x y : ZS2P,
      x.1.natAbs ≤ M → x.2.natAbs ≤ M → y.1.natAbs ≤ 4 → y.2.natAbs ≤ 4 →
      (zs2MulP (x, y)).1.natAbs ≤ 12 * M ∧ (zs2MulP (x, y)).2.natAbs ≤ 8 * M := by
    intro x y hx1 hx2 hy1 hy2
    dsimp [zs2MulP]
    constructor
    · calc (x.1 * y.1 + 2 * x.2 * y.2).natAbs
          ≤ (x.1 * y.1).natAbs + (2 * x.2 * y.2).natAbs := Int.natAbs_add_le _ _
        _ = x.1.natAbs * y.1.natAbs + 2 * x.2.natAbs * y.2.natAbs := by
            simp only [Int.natAbs_mul]; norm_num
        _ ≤ M * 4 + 2 * M * 4 := by gcongr
        _ = 12 * M := by ring
    · calc (x.1 * y.2 + x.2 * y.1).natAbs
          ≤ (x.1 * y.2).natAbs + (x.2 * y.1).natAbs := Int.natAbs_add_le _ _
        _ = x.1.natAbs * y.2.natAbs + x.2.natAbs * y.1.natAbs := by simp only [Int.natAbs_mul]
        _ ≤ M * 4 + M * 4 := by gcongr
        _ = 8 * M := by ring
  have hm1 := hzm a.1.1 b.1.1 ha1 ha2 hb1 hb2
  have hm2 := hzm a.1.2 b.1.2 ha3 ha4 hb3 hb4
  have hm3 := hzm a.2.1 b.2.1 ha5 ha6 hb5 hb6
  have hm4 := hzm a.2.2 b.2.2 ha7 ha8 hb7 hb8
  have hm5 := hzm a.1.1 b.1.2 ha1 ha2 hb3 hb4
  have hm6 := hzm a.1.2 b.1.1 ha3 ha4 hb1 hb2
  have hm7 := hzm a.2.1 b.2.2 ha5 ha6 hb7 hb8
  have hm8 := hzm a.2.2 b.2.1 ha7 ha8 hb5 hb6
  have hm9 := hzm a.1.1 b.2.1 ha1 ha2 hb5 hb6
  have hm10 := hzm a.1.2 b.2.2 ha3 ha4 hb7 hb8
  have hm11 := hzm a.2.1 b.1.1 ha5 ha6 hb1 hb2
  have hm12 := hzm a.2.2 b.1.2 ha7 ha8 hb3 hb4
  have hm13 := hzm a.1.1 b.2.2 ha1 ha2 hb7 hb8
  have hm14 := hzm a.1.2 b.2.1 ha3 ha4 hb5 hb6
  have hm15 := hzm a.2.1 b.1.2 ha5 ha6 hb3 hb4
  have hm16 := hzm a.2.2 b.1.1 ha7 ha8 hb1 hb2
  have c1 := natAbs_four_le _ _ _ _ (12 * M) hm1.1 hm2.1 hm3.1 hm4.1
  have c2 := natAbs_four_le _ _ _ _ (8 * M) hm1.2 hm2.2 hm3.2 hm4.2
  have c3 := natAbs_four_le _ _ _ _ (12 * M) hm5.1 hm6.1 hm7.1 hm8.1
  have c4 := natAbs_four_le _ _ _ _ (8 * M) hm5.2 hm6.2 hm7.2 hm8.2
  have c5 := natAbs_four_le _ _ _ _ (12 * M) hm9.1 hm10.1 hm11.1 hm12.1
  have c6 := natAbs_four_le _ _ _ _ (8 * M) hm9.2 hm10.2 hm11.2 hm12.2
  have c7 := natAbs_four_le _ _ _ _ (12 * M) hm13.1 hm14.1 hm15.1 hm16.1
  have c8 := natAbs_four_le _ _ _ _ (8 * M) hm13.2 hm14.2 hm15.2 hm16.2
  dsimp only [q4s2Bound]
  refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le (max_le ?_ ?_) (max_le ?_ ?_)) <;>
  · dsimp only [q4s2MulP, zs2AddP, zs2SubP]; omega

private lemma nat_lt_two_pow_bits_len (n : ℕ) : n < 2 ^ n.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.lt_size_self n

private lemma bits_len_le_add_self (a b : ℕ) : (a + b).bits.length ≤ a.bits.length + b := by
  have ha : a < 2 ^ a.bits.length := nat_lt_two_pow_bits_len a
  have hb : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have hp1 : 1 ≤ 2 ^ a.bits.length := Nat.one_le_pow _ _ (by decide)
  have hlt : a + b < 2 ^ (a.bits.length + b) := by rw [pow_add]; nlinarith only [ha, hb, hp1]
  exact bits_len_of_lt_pow (a + b) (a.bits.length + b) hlt

private lemma q4s2Bound_entries_le (q : Q4S2P) :
    q.1.1.1.natAbs ≤ q4s2Bound q ∧ q.1.1.2.natAbs ≤ q4s2Bound q ∧
    q.1.2.1.natAbs ≤ q4s2Bound q ∧ q.1.2.2.natAbs ≤ q4s2Bound q ∧
    q.2.1.1.natAbs ≤ q4s2Bound q ∧ q.2.1.2.natAbs ≤ q4s2Bound q ∧
    q.2.2.1.natAbs ≤ q4s2Bound q ∧ q.2.2.2.natAbs ≤ q4s2Bound q := by
  dsimp only [q4s2Bound]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma enc_quats2_of_bits (q : QuatS2P) (B Bs : ℕ)
    (hb1 : q.1.1.1.1.natAbs.bits.length ≤ B) (hb2 : q.1.1.1.2.natAbs.bits.length ≤ B)
    (hb3 : q.1.1.2.1.natAbs.bits.length ≤ B) (hb4 : q.1.1.2.2.natAbs.bits.length ≤ B)
    (hb5 : q.1.2.1.1.natAbs.bits.length ≤ B) (hb6 : q.1.2.1.2.natAbs.bits.length ≤ B)
    (hb7 : q.1.2.2.1.natAbs.bits.length ≤ B) (hb8 : q.1.2.2.2.natAbs.bits.length ≤ B)
    (hs : q.2.bits.length ≤ Bs) :
    (enc q).length ≤ 60 * B + Bs + 200 := by
  have henc_zs2 : ∀ z : ZS2P, (enc z).length = 2 * (3 + z.1.natAbs.bits.length) + 1 + (3 + z.2.natAbs.bits.length) := by
    intro z; simp only [enc, Coding.encode, encodePair_length, Signed.encode_length]
  have henc_q4 : ∀ a : Q4S2P,
      (enc a).length =
        2 * (2 * (enc a.1.1).length + 1 + (enc a.1.2).length) + 1 +
          (2 * (enc a.2.1).length + 1 + (enc a.2.2).length) := by
    intro a; simp only [enc, Coding.encode, encodePair_length]
  have henc_st : (enc q).length = 2 * (enc q.1).length + 1 + q.2.bits.length := by
    simp only [enc, Coding.encode, encodePair_length]
  rw [henc_st, henc_q4, henc_zs2, henc_zs2, henc_zs2, henc_zs2]
  omega

noncomputable def seqQuatFoldProg :
    PolyProgram (encodePair (encodeList Nat.bits) (enc (α := QuatS2P)))
      (enc (α := QuatS2P))
      (fun x : List ℕ × QuatS2P => x.1.foldl seqQuatStep x.2) := by
  refine PolyProgram.listFold seqQuatStep_poly.program 0 (1000 * X + 1000) (fun as st pre _ he => ?_)
  have hfold : ∀ (ls : List ℕ) (s : QuatS2P),
      q4s2Bound (ls.foldl seqQuatStep s).1 ≤ 64 ^ ls.length * q4s2Bound s.1 ∧
      (ls.foldl seqQuatStep s).2 = s.2 + 2 * ls.length := by
    intro ls
    induction ls with
    | nil => intro s; simp
    | cons g ls ih =>
        intro s
        simp only [List.foldl_cons, List.length_cons]
        have hstep : q4s2Bound (seqQuatStep s g).1 ≤ 64 * q4s2Bound s.1 ∧ (seqQuatStep s g).2 = s.2 + 2 := by
          exact ⟨q4s2Bound_mul_le s.1 (gateQ4S2P g) (q4s2Bound_gate g), rfl⟩
        have ih' := ih (seqQuatStep s g)
        constructor
        · calc q4s2Bound (ls.foldl seqQuatStep (seqQuatStep s g)).1
              ≤ 64 ^ ls.length * q4s2Bound (seqQuatStep s g).1 := ih'.1
            _ ≤ 64 ^ ls.length * (64 * q4s2Bound s.1) := Nat.mul_le_mul_left _ hstep.1
            _ = 64 ^ (ls.length + 1) * q4s2Bound s.1 := by rw [pow_succ']; ring
        · omega
  obtain ⟨hb1, hb2⟩ := hfold pre st
  have henc_zs2 : ∀ z : ZS2P, (enc z).length = 2 * (3 + z.1.natAbs.bits.length) + 1 + (3 + z.2.natAbs.bits.length) := by
    intro z; simp only [enc, Coding.encode, encodePair_length, Signed.encode_length]
  have henc_q4 : ∀ q : Q4S2P,
      (enc q).length =
        2 * (2 * (enc q.1.1).length + 1 + (enc q.1.2).length) + 1 +
          (2 * (enc q.2.1).length + 1 + (enc q.2.2).length) := by
    intro q; simp only [enc, Coding.encode, encodePair_length]
  have henc_st : ∀ s : QuatS2P, (enc s).length = 2 * (enc s.1).length + 1 + s.2.bits.length := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  have hL_pre : pre.length ≤ (enc (as, st)).length := by
    have hp : pre.length ≤ (encodeList Nat.bits pre).length := EncodedList.length_le Nat.bits pre
    have ha : (encodeList Nat.bits pre).length ≤ (encodeList Nat.bits as).length := by
      rw [he, EncodedList.append, List.length_append]; omega
    have htop : (encodeList Nat.bits as).length ≤ (enc (as, st)).length := by
      simp only [enc, Coding.encode, encodePair_length]; omega
    omega
  have hL_st : (enc st).length ≤ (enc (as, st)).length := by
    simp only [enc, Coding.encode, encodePair_length]; omega
  have hst_bound : q4s2Bound st.1 < 2 ^ (enc st).length := by
    have h0 : st.1.1.1.1.natAbs.bits.length ≤ (enc st).length ∧
              st.1.1.1.2.natAbs.bits.length ≤ (enc st).length ∧
              st.1.1.2.1.natAbs.bits.length ≤ (enc st).length ∧
              st.1.1.2.2.natAbs.bits.length ≤ (enc st).length ∧
              st.1.2.1.1.natAbs.bits.length ≤ (enc st).length ∧
              st.1.2.1.2.natAbs.bits.length ≤ (enc st).length ∧
              st.1.2.2.1.natAbs.bits.length ≤ (enc st).length ∧
              st.1.2.2.2.natAbs.bits.length ≤ (enc st).length := by
      rw [henc_st, henc_q4, henc_zs2, henc_zs2, henc_zs2, henc_zs2]; omega
    have m0 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.1.1.1.natAbs) (Nat.pow_le_pow_right (by decide) h0.1)
    have m1 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.1.1.2.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.1)
    have m2 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.1.2.1.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.1)
    have m3 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.1.2.2.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.1)
    have m4 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.2.1.1.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.2.1)
    have m5 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.2.1.2.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.2.2.1)
    have m6 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.2.2.1.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.2.2.2.1)
    have m7 := Nat.lt_of_lt_of_le (nat_lt_two_pow_bits_len st.1.2.2.2.natAbs) (Nat.pow_le_pow_right (by decide) h0.2.2.2.2.2.2.2)
    dsimp [q4s2Bound]; omega
  set res := pre.foldl seqQuatStep st
  have hpow64 : 64 ^ pre.length * q4s2Bound st.1 < 2 ^ (6 * pre.length + (enc st).length) := by
    calc 64 ^ pre.length * q4s2Bound st.1
        = (2 ^ 6) ^ pre.length * q4s2Bound st.1 := by norm_num
      _ = 2 ^ (6 * pre.length) * q4s2Bound st.1 := by rw [← pow_mul]
      _ < 2 ^ (6 * pre.length) * 2 ^ (enc st).length := Nat.mul_lt_mul_of_pos_left hst_bound (by positivity)
      _ = 2 ^ (6 * pre.length + (enc st).length) := (pow_add 2 _ _).symm
  have hres_lt : q4s2Bound res.1 < 2 ^ (6 * pre.length + (enc st).length) := lt_of_le_of_lt hb1 hpow64
  have hcomp_bits : ∀ x : ℤ, x.natAbs ≤ q4s2Bound res.1 →
      x.natAbs.bits.length ≤ 6 * pre.length + (enc st).length := fun x hx =>
    bits_len_of_lt_pow x.natAbs _ (lt_of_le_of_lt hx hres_lt)
  have hEs := q4s2Bound_entries_le res.1
  have hs_bits : res.2.bits.length ≤ st.2.bits.length + 2 * pre.length := by
    rw [show res.2 = st.2 + 2 * pre.length from hb2]
    exact bits_len_le_add_self st.2 (2 * pre.length)
  have hst2_le : st.2.bits.length ≤ (enc st).length := by rw [henc_st]; omega
  have hres_enc := enc_quats2_of_bits res (6 * pre.length + (enc st).length) (st.2.bits.length + 2 * pre.length)
    (hcomp_bits _ hEs.1) (hcomp_bits _ hEs.2.1) (hcomp_bits _ hEs.2.2.1) (hcomp_bits _ hEs.2.2.2.1)
    (hcomp_bits _ hEs.2.2.2.2.1) (hcomp_bits _ hEs.2.2.2.2.2.1)
    (hcomp_bits _ hEs.2.2.2.2.2.2.1) (hcomp_bits _ hEs.2.2.2.2.2.2.2) hs_bits
  change (enc res).length ≤ (1000 * X + 1000).eval (enc (as, st)).length
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  omega

@[fun_prop] theorem seqQuatFold_poly :
    Poly (fun x : List ℕ × QuatS2P => x.1.foldl seqQuatStep x.2) :=
  ⟨seqQuatFoldProg⟩

@[fun_prop] theorem seqQuatFold_poly_comp {α : Type} [Coding α]
    {xs : α → List ℕ} {init : α → QuatS2P} (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl seqQuatStep (init x)) :=
  Poly.comp seqQuatFold_poly (Poly.pair hxs hinit)

def seqQuatS2P (ws : List ℕ) : QuatS2P :=
  ws.foldl seqQuatStep quatS2OneP

@[fun_prop] theorem seqQuatS2P_poly : Poly seqQuatS2P := by
  unfold seqQuatS2P; fun_prop
@[fun_prop] theorem seqQuatS2P_poly_comp {α : Type} [Coding α] {ws : α → List ℕ} (hws : Poly ws) :
    Poly (fun x => seqQuatS2P (ws x)) := Poly.comp seqQuatS2P_poly hws

def gateInvN (g : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then 0 else if g = 2 then 3 else if g = 3 then 2 else if g = 4 then 5 else 4

@[fun_prop] theorem gateInvN_poly : Poly gateInvN := by unfold gateInvN; fun_prop

def invSeqP (ws : List ℕ) : List ℕ :=
  ws.reverse.map gateInvN

@[fun_prop] theorem invSeqP_poly : Poly invSeqP := by
  unfold invSeqP
  exact Poly.list_map (Poly.comp gateInvN_poly Poly.snd) (list_reverse_comp Poly.identity)
@[fun_prop] theorem invSeqP_poly_comp {α : Type} [Coding α] {ws : α → List ℕ} (hws : Poly ws) :
    Poly (fun x => invSeqP (ws x)) := Poly.comp invSeqP_poly hws

/-! ### approxToSu2PairP, gcCoreP, basicQP -/


noncomputable def approxToSu2PairP :
    ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) → QuatZP × QuatZP :=
  Classical.choose GL2QFT.Circuits.sk_u2_approx_decomp

noncomputable def approxToSu2PairP_thm_spec := Classical.choose_spec GL2QFT.Circuits.sk_u2_approx_decomp

@[fun_prop] theorem approxToSu2PairP_poly : Poly approxToSu2PairP :=
  approxToSu2PairP_thm_spec.1

@[fun_prop] theorem approxToSu2PairP_poly_comp {α : Type} [Coding α]
    {f : α → ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))} (hf : Poly f) :
    Poly (fun x => approxToSu2PairP (f x)) := OAI.MetricKMedian.Binary.Automatic.Poly.comp approxToSu2PairP_poly hf

noncomputable def gcCoreP (x : ℕ × (ℤ × (ℤ × ℤ))) : QuatZP × QuatZP :=
  GL2QFT_SK_Sec2.gcCoreFn x

@[fun_prop] theorem gcCoreP_poly : Poly gcCoreP := GL2QFT_SK_Sec2.gcCoreFn_spec.1


def gcCoreCap (B0 : ℕ) (x : List Bool × (ℕ × (QuatZP × List ℕ))) : QuatZP × QuatZP :=
  let capList := x.1; let j := x.2.1; let q := x.2.2.1; let uPrev := x.2.2.2
  let uS2 := seqQuatS2P uPrev
  let delta := quatZMulS2InvCap (capList, (q, uS2))
  let Mj := B0 * (pow2Cap capList j + 1)
  let Pj := pow2Cap capList Mj
  let iq1 := floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.1.2), delta.2)
  let iq2 := floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.2.1), delta.2)
  let iq3 := floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.2.2), delta.2)
  gcCoreP (Pj, (iq1, (iq2, iq3)))

@[fun_prop] theorem gcCoreCap_poly (B0 : ℕ) : Poly (gcCoreCap B0) := by
  unfold gcCoreCap; fun_prop

@[fun_prop] theorem gcCoreCap_poly_comp {α : Type} [Coding α] (B0 : ℕ)
    {cs : α → List Bool} {j : α → ℕ} {q : α → QuatZP} {u : α → List ℕ}
    (hcs : Poly cs) (hj : Poly j) (hq : Poly q) (hu : Poly u) :
    Poly (fun x => gcCoreCap B0 (cs x, (j x, (q x, u x)))) :=
  Poly.comp (gcCoreCap_poly B0) (Poly.pair hcs (Poly.pair hj (Poly.pair hq hu)))

def basicPredQP (pow2S0 : ℕ) (x : (List Bool × QuatZP) × (List ℕ × QuatS2P)) : Bool :=
  let capList := x.1.1; let q := x.1.2; let e := x.2
  let p2 : ℤ := (pow2Cap capList e.2.2 : ℤ)
  let d1 := zs2SubP ((p2 * q.1.1.1, 0), zs2ScaleP ((q.2 : ℤ), e.2.1.1.1))
  let d2 := zs2SubP ((p2 * q.1.1.2, 0), zs2ScaleP ((q.2 : ℤ), e.2.1.1.2))
  let d3 := zs2SubP ((p2 * q.1.2.1, 0), zs2ScaleP ((q.2 : ℤ), e.2.1.2.1))
  let d4 := zs2SubP ((p2 * q.1.2.2, 0), zs2ScaleP ((q.2 : ℤ), e.2.1.2.2))
  let sumSq := zs2AddP (zs2AddP (zs2MulP (d1, d1), zs2MulP (d2, d2)),
                       zs2AddP (zs2MulP (d3, d3), zs2MulP (d4, d4)))
  let lhs := zs2ScaleP ((pow2S0 : ℤ), sumSq)
  let den := (q.2 : ℤ) * p2
  ltZS2P (lhs, (den * den, 0))

@[fun_prop] theorem basicPredQP_poly (pow2S0 : ℕ) : Poly (basicPredQP pow2S0) := by
  unfold basicPredQP; fun_prop

def basicQP (pow2S0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (x : List Bool × QuatZP) : List ℕ :=
  ((qNetP.filter (fun e => basicPredQP pow2S0 (x, e))).head?.getD default).1

@[fun_prop] theorem basicQP_poly (pow2S0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (basicQP pow2S0 qNetP) := by
  unfold basicQP
  have hf : Poly (fun x : List Bool × QuatZP => qNetP.filter (fun e => basicPredQP pow2S0 (x, e))) :=
    Poly.list_filter (basicPredQP_poly pow2S0) (Automatic.Poly.const (α := List Bool × QuatZP) qNetP)
  exact Automatic.Poly.comp Poly.fst (Automatic.Poly.comp (list_headD (α := List ℕ × QuatS2P)) hf)

@[fun_prop] theorem basicQP_poly_comp {α : Type} [Coding α] (pow2S0 : ℕ)
    (qNetP : List (List ℕ × QuatS2P)) {cs : α → List Bool} {q : α → QuatZP}
    (hcs : Poly cs) (hq : Poly q) : Poly (fun x => basicQP pow2S0 qNetP (cs x, q x)) :=
  Poly.comp (basicQP_poly pow2S0 qNetP) (Poly.pair hcs hq)

/-! ### SK Stack Machine via PolyProgram.listFold -/

abbrev SKTask := ℕ × (ℕ × QuatZP)
abbrev SKState := List Bool × (List SKTask × List (List ℕ))

def quatZBitsOk (x : ℕ × QuatZP) : Bool :=
  let lim := x.1; let q := x.2
  decide (q.1.1.1.natAbs.bits.length ≤ lim) &&
  decide (q.1.1.2.natAbs.bits.length ≤ lim) &&
  decide (q.1.2.1.natAbs.bits.length ≤ lim) &&
  decide (q.1.2.2.natAbs.bits.length ≤ lim) &&
  decide (q.2.bits.length ≤ lim)

@[fun_prop] theorem quatZBitsOk_poly : Poly quatZBitsOk := by unfold quatZBitsOk; fun_prop

def taskOk (x : (ℕ × ℕ) × SKTask) : Bool :=
  decide (x.2.1 ≤ 2) && decide (x.2.2.1 ≤ x.1.1) && quatZBitsOk (x.1.2, x.2.2.2)

@[fun_prop] theorem taskOk_poly : Poly taskOk := by
  unfold taskOk
  have h1 : Poly (fun x : (ℕ × ℕ) × SKTask => decide (x.2.1 ≤ 2)) := by fun_prop
  have h2 : Poly (fun x : (ℕ × ℕ) × SKTask => decide (x.2.2.1 ≤ x.1.1)) := by fun_prop
  have h3 : Poly (fun x : (ℕ × ℕ) × SKTask => quatZBitsOk (x.1.2, x.2.2.2)) :=
    Poly.comp quatZBitsOk_poly (by fun_prop)
  exact bool_and_comp (bool_and_comp h1 h2) h3

def valItemOk (x : ℕ × List ℕ) : Bool :=
  decide (x.2.length ≤ x.1) && (x.2.filter (fun g => !(decide (g < 6)))).isEmpty

@[fun_prop] theorem valItemOk_poly : Poly valItemOk := by
  unfold valItemOk
  have h1 : Poly (fun x : ℕ × List ℕ => decide (x.2.length ≤ x.1)) := by fun_prop
  have hp : Poly (fun p : (ℕ × List ℕ) × ℕ => !(decide (p.2 < 6))) := by fun_prop
  have hf : Poly (fun x : ℕ × List ℕ => x.2.filter (fun g => !(decide (g < 6)))) :=
    Poly.list_filter hp Poly.snd
  exact bool_and_comp h1 (list_isEmpty_comp hf)

def workOk (x : (ℕ × ℕ) × List SKTask) : Bool :=
  decide (x.2.length ≤ x.1.1) && (x.2.filter (fun t => !(taskOk (x.1, t)))).isEmpty

@[fun_prop] theorem workOk_poly : Poly workOk := by
  unfold workOk
  have h1 : Poly (fun x : (ℕ × ℕ) × List SKTask => decide (x.2.length ≤ x.1.1)) := by fun_prop
  have hp : Poly (fun p : ((ℕ × ℕ) × List SKTask) × SKTask => !(taskOk (p.1.1, p.2))) :=
    bool_not_comp (Poly.comp taskOk_poly (Poly.pair (Poly.comp Poly.fst Poly.fst) Poly.snd))
  have hf : Poly (fun x : (ℕ × ℕ) × List SKTask => x.2.filter (fun t => !(taskOk (x.1, t)))) :=
    Poly.list_filter hp Poly.snd
  exact bool_and_comp h1 (list_isEmpty_comp hf)

def valsOk (x : ℕ × List (List ℕ)) : Bool :=
  decide (x.2.length ≤ x.1) && (x.2.filter (fun w => !(valItemOk (x.1, w)))).isEmpty

@[fun_prop] theorem valsOk_poly : Poly valsOk := by
  unfold valsOk
  have h1 : Poly (fun x : ℕ × List (List ℕ) => decide (x.2.length ≤ x.1)) := by fun_prop
  have hp : Poly (fun p : (ℕ × List (List ℕ)) × List ℕ => !(valItemOk (p.1.1, p.2))) :=
    bool_not_comp (Poly.comp valItemOk_poly (Poly.pair (Poly.comp Poly.fst Poly.fst) Poly.snd))
  have hf : Poly (fun x : ℕ × List (List ℕ) => x.2.filter (fun w => !(valItemOk (x.1, w)))) :=
    Poly.list_filter hp Poly.snd
  exact bool_and_comp h1 (list_isEmpty_comp hf)

def stateOk (st : SKState) : Bool :=
  let cap := st.1.length
  let lim := 10 * cap + 1000
  workOk ((cap, lim), st.2.1) && valsOk (cap, st.2.2)

@[fun_prop] theorem stateOk_poly : Poly stateOk := by
  unfold stateOk
  have hc : Poly (fun st : SKState => st.1.length) := by fun_prop
  have hl : Poly (fun st : SKState => 10 * st.1.length + 1000) := by fun_prop
  have hw : Poly (fun st : SKState => workOk ((st.1.length, 10 * st.1.length + 1000), st.2.1)) :=
    Poly.comp workOk_poly (Poly.pair (Poly.pair hc hl) (by fun_prop))
  have hv : Poly (fun st : SKState => valsOk (st.1.length, st.2.2)) :=
    Poly.comp valsOk_poly (Poly.pair hc (by fun_prop))
  exact bool_and_comp hw hv

def skRawStep (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (st : SKState) : SKState :=
  let top := st.2.1.head?.getD default
  let rest := st.2.1.tail
  let tag := top.1
  let j := top.2.1
  let q := top.2.2
  if tag = 0 then
    if j = 0 then (st.1, (rest, basicQP pow2S0 qNetP (st.1, q) :: st.2.2))
    else let j' := j - 1; (st.1, ((0, (j', q)) :: (1, (j', q)) :: rest, st.2.2))
  else if tag = 1 then
    let uPrev := st.2.2.head?.getD []
    let vw := gcCoreCap B0 (st.1, (j, (q, uPrev)))
    (st.1, ((0, (j, vw.1)) :: (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest, st.2.2))
  else
    let wSeq := st.2.2.head?.getD []
    let t1 := st.2.2.tail
    let vSeq := t1.head?.getD []
    let t2 := t1.tail
    let uPrev := t2.head?.getD []
    let t3 := t2.tail
    let comb := vSeq ++ wSeq ++ invSeqP vSeq ++ invSeqP wSeq ++ uPrev
    (st.1, (rest, comb :: t3))

@[fun_prop] theorem skRawStep_poly (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (skRawStep pow2S0 B0 qNetP) := by
  unfold skRawStep; fun_prop

def skStep (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (st : SKState) (_ : Bool) : SKState :=
  if stateOk st then
    if st.2.1.isEmpty then st
    else
      let nxt := skRawStep pow2S0 B0 qNetP st
      if stateOk nxt then nxt else (st.1, ([], st.2.2))
  else st

@[fun_prop] theorem skStep_poly (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (fun x : SKState × Bool => skStep pow2S0 B0 qNetP x.1 x.2) := by
  unfold skStep
  have h1 : Poly (fun x : SKState × Bool => stateOk x.1) := Poly.comp stateOk_poly Poly.fst
  have h2 : Poly (fun x : SKState × Bool => x.1.2.1.isEmpty) := by fun_prop
  have h3 : Poly (fun x : SKState × Bool => skRawStep pow2S0 B0 qNetP x.1) :=
    Poly.comp (skRawStep_poly pow2S0 B0 qNetP) Poly.fst
  have h4 : Poly (fun x : SKState × Bool => stateOk (skRawStep pow2S0 B0 qNetP x.1)) :=
    Poly.comp stateOk_poly h3
  have h5 : Poly (fun x : SKState × Bool => (x.1.1, (([] : List SKTask), x.1.2.2))) := by fun_prop
  exact Poly.ite h1 (Poly.ite h2 Poly.fst (Poly.ite h4 h3 h5)) Poly.fst

private lemma skRawStep_fst (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (st : SKState) :
    (skRawStep pow2S0 B0 qNetP st).1 = st.1 := by
  dsimp only [skRawStep]; split_ifs <;> rfl

noncomputable def skFoldProg (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := SKState)))
      (enc (α := SKState))
      (fun x : List Bool × SKState => x.1.foldl (skStep pow2S0 B0 qNetP) x.2) := by
  refine PolyProgram.listFold (skStep_poly pow2S0 B0 qNetP).program false
    (20000 * X ^ 2 + 2000000 * X + 20000) (fun as st pre _ _ => ?_)
  have henc_q4z : ∀ q : QuatZP,
      (enc q).length =
        2 * (2 * (2 * (3 + q.1.1.1.natAbs.bits.length) + 1 + (3 + q.1.1.2.natAbs.bits.length)) + 1 +
          (2 * (3 + q.1.2.1.natAbs.bits.length) + 1 + (3 + q.1.2.2.natAbs.bits.length))) + 1 +
            q.2.bits.length := by
    intro q; simp only [enc, Coding.encode, encodePair_length, Signed.encode_length]
  have henc_task : ∀ t : SKTask,
      (enc t).length = 2 * t.1.bits.length + 1 + (2 * t.2.1.bits.length + 1 + (enc t.2.2).length) := by
    intro t; simp only [enc, Coding.encode, encodePair_length]
  have henc_state : ∀ s : SKState,
      (enc s).length =
        2 * (encodeList encodeBool s.1).length + 1 +
          (2 * (encodeList enc s.2.1).length + 1 + (encodeList enc s.2.2).length) := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  by_cases hinit : stateOk st = true
  · have hstep_ok : ∀ s : SKState, ∀ b : Bool, stateOk s = true →
        stateOk (skStep pow2S0 B0 qNetP s b) = true ∧ (skStep pow2S0 B0 qNetP s b).1 = s.1 := by
      intro s b hs
      dsimp only [skStep]
      rw [if_pos hs]
      split_ifs with he hn
      · exact ⟨hs, rfl⟩
      · exact ⟨hn, skRawStep_fst _ _ _ s⟩
      · have hnil : stateOk (s.1, ([], s.2.2)) = true := by
          dsimp only [stateOk] at hs ⊢
          rw [Bool.and_eq_true] at hs ⊢
          refine ⟨?_, hs.2⟩
          dsimp only [workOk]
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (Nat.zero_le _), rfl⟩
        exact ⟨hnil, rfl⟩
    have hfold_ok : ∀ (ls : List Bool) (s : SKState), stateOk s = true →
        stateOk (ls.foldl (skStep pow2S0 B0 qNetP) s) = true ∧ (ls.foldl (skStep pow2S0 B0 qNetP) s).1 = s.1 := by
      intro ls
      induction ls with
      | nil => intro s hs; exact ⟨hs, rfl⟩
      | cons b ls ih =>
          intro s hs
          obtain ⟨h1, h2⟩ := hstep_ok s b hs
          obtain ⟨h3, h4⟩ := ih _ h1
          exact ⟨h3, h4.trans h2⟩
    obtain ⟨hres_ok, hres_c⟩ := hfold_ok pre st hinit
    set res := pre.foldl (skStep pow2S0 B0 qNetP) st
    set L := (enc (as, st)).length
    set cap := st.1.length
    have hcap_le_L : cap ≤ L := by
      have h1 : st.1.length ≤ (encodeList encodeBool st.1).length := EncodedList.length_le encodeBool st.1
      have h2 : (encodeList encodeBool st.1).length ≤ (enc st).length := by
        rw [henc_state]; omega
      have h3 : (enc st).length ≤ L := by
        simp only [L, enc, Coding.encode, encodePair_length]; omega
      omega
    have henc1_le : (encodeList encodeBool res.1).length ≤ L := by
      have : res.1 = st.1 := hres_c
      rw [this]
      have h2 : (encodeList encodeBool st.1).length ≤ (enc st).length := by
        rw [henc_state]; omega
      have h3 : (enc st).length ≤ L := by
        simp only [L, enc, Coding.encode, encodePair_length]; omega
      omega
    dsimp only [stateOk] at hres_ok
    rw [hres_c] at hres_ok
    rw [Bool.and_eq_true] at hres_ok
    have hw_ok := hres_ok.1
    have hv_ok := hres_ok.2
    dsimp only [workOk] at hw_ok
    rw [Bool.and_eq_true] at hw_ok
    have hw_len : res.2.1.length ≤ cap := decide_eq_true_iff.mp hw_ok.1
    have hw_mem : ∀ t ∈ res.2.1, taskOk ((cap, 10 * cap + 1000), t) = true := by
      intro t ht
      have hfil : (res.2.1.filter (fun u => !(taskOk ((cap, 10 * cap + 1000), u)))).isEmpty = true := hw_ok.2
      by_contra hnot
      have htrue : (!(taskOk ((cap, 10 * cap + 1000), t))) = true := by
        rw [Bool.eq_false_iff.mpr hnot]; rfl
      have hmem : t ∈ res.2.1.filter (fun u => !(taskOk ((cap, 10 * cap + 1000), u))) :=
        List.mem_filter.mpr ⟨ht, htrue⟩
      rw [List.isEmpty_iff] at hfil
      rw [hfil] at hmem
      simp at hmem
    have htask_bnd : ∀ t ∈ res.2.1, (enc t).length ≤ 300 * cap + 30000 := by
      intro t ht
      have htok := hw_mem t ht
      dsimp only [taskOk, quatZBitsOk] at htok
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true] at htok
      have ht1 : t.1 ≤ 2 := decide_eq_true_iff.mp htok.1.1
      have ht2 : t.2.1 ≤ cap := decide_eq_true_iff.mp htok.1.2
      have hb1 : t.2.2.1.1.1.natAbs.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.1.1.1.1
      have hb2 : t.2.2.1.1.2.natAbs.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.1.1.1.2
      have hb3 : t.2.2.1.2.1.natAbs.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.1.1.2
      have hb4 : t.2.2.1.2.2.natAbs.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.1.2
      have hb5 : t.2.2.2.bits.length ≤ 10 * cap + 1000 := decide_eq_true_iff.mp htok.2.2
      have hbl1 : t.1.bits.length ≤ 2 := bits_len_of_lt_pow t.1 2 (by omega)
      have hbl2 : t.2.1.bits.length ≤ cap := bits_len_of_lt_pow t.2.1 cap (lt_of_le_of_lt ht2 Nat.lt_two_pow_self)
      rw [henc_task, henc_q4z]
      omega
    have hw_enc_le : (encodeList enc res.2.1).length ≤ cap * (2 * (300 * cap + 30000) + 1) := by
      have h1 := EncodedList.length_bound enc res.2.1 (300 * cap + 30000) htask_bnd
      exact h1.trans (Nat.mul_le_mul_right _ hw_len)
    dsimp only [valsOk] at hv_ok
    rw [Bool.and_eq_true] at hv_ok
    have hv_len : res.2.2.length ≤ cap := decide_eq_true_iff.mp hv_ok.1
    have hv_mem : ∀ w ∈ res.2.2, valItemOk (cap, w) = true := by
      intro w hw
      have hfil : (res.2.2.filter (fun u => !(valItemOk (cap, u)))).isEmpty = true := hv_ok.2
      by_contra hnot
      have htrue : (!(valItemOk (cap, w))) = true := by
        rw [Bool.eq_false_iff.mpr hnot]; rfl
      have hmem : w ∈ res.2.2.filter (fun u => !(valItemOk (cap, u))) := List.mem_filter.mpr ⟨hw, htrue⟩
      rw [List.isEmpty_iff] at hfil
      rw [hfil] at hmem
      simp at hmem
    have hval_bnd : ∀ w ∈ res.2.2, (enc w).length ≤ 7 * cap := by
      intro w hw
      have hvok := hv_mem w hw
      dsimp only [valItemOk] at hvok
      rw [Bool.and_eq_true] at hvok
      have hwlen : w.length ≤ cap := decide_eq_true_iff.mp hvok.1
      have hg_bnd : ∀ g ∈ w, (enc g).length ≤ 3 := by
        intro g hg
        have hfil : (w.filter (fun u => !(decide (u < 6)))).isEmpty = true := hvok.2
        have hlt6 : g < 6 := by
          by_contra hnot
          have htrue : (!(decide (g < 6))) = true := by
            simp [hnot]
          have hmem : g ∈ w.filter (fun u => !(decide (u < 6))) := List.mem_filter.mpr ⟨hg, htrue⟩
          rw [List.isEmpty_iff] at hfil
          rw [hfil] at hmem
          simp at hmem
        exact bits_len_of_lt_pow g 3 (by omega)
      have hwb := EncodedList.length_bound Nat.bits w 3 hg_bnd
      have h7 : w.length * (2 * 3 + 1) ≤ 7 * cap := by omega
      exact hwb.trans h7
    have hv_enc_le : (encodeList enc res.2.2).length ≤ cap * (2 * (7 * cap) + 1) := by
      have h1 := EncodedList.length_bound enc res.2.2 (7 * cap) hval_bnd
      exact h1.trans (Nat.mul_le_mul_right _ hv_len)
    change (enc res).length ≤ (20000 * X ^ 2 + 2000000 * X + 20000).eval L
    rw [henc_state]
    simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
    nlinarith [hcap_le_L, henc1_le, hw_enc_le, hv_enc_le]
  · have hfix : ∀ ls : List Bool, ls.foldl (skStep pow2S0 B0 qNetP) st = st := by
      intro ls
      induction ls with
      | nil => rfl
      | cons b ls ih =>
          simp only [List.foldl_cons]
          have hs : skStep pow2S0 B0 qNetP st b = st := by simp [skStep, hinit]
          rw [hs, ih]
    rw [hfix pre]
    change (enc st).length ≤ (20000 * X ^ 2 + 2000000 * X + 20000).eval (enc (as, st)).length
    have hL : (enc st).length ≤ (enc (as, st)).length := by
      simp only [enc, Coding.encode, encodePair_length]; omega
    simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]
    omega

@[fun_prop] theorem skFold_poly (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (fun x : List Bool × SKState => x.1.foldl (skStep pow2S0 B0 qNetP) x.2) :=
  ⟨skFoldProg pow2S0 B0 qNetP⟩

@[fun_prop] theorem skFold_poly_comp {α : Type} [Coding α] (pow2S0 B0 : ℕ)
    (qNetP : List (List ℕ × QuatS2P)) {xs : α → List Bool} {init : α → SKState}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl (skStep pow2S0 B0 qNetP) (init x)) :=
  Poly.comp (skFold_poly pow2S0 B0 qNetP) (Poly.pair hxs hinit)

def skCompileOne (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P))
    (capList : List Bool) (n : ℕ) (q : QuatZP) : List ℕ :=
  (capList.foldl (skStep pow2S0 B0 qNetP) (capList, ([(0, (n, q))], []))).2.2.head?.getD []

@[fun_prop] theorem skCompileOne_poly (pow2S0 B0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (fun x : List Bool × (ℕ × QuatZP) => skCompileOne pow2S0 B0 qNetP x.1 x.2.1 x.2.2) := by
  unfold skCompileOne; fun_prop

@[fun_prop] theorem skCompileOne_poly_comp {α : Type} [Coding α] (pow2S0 B0 : ℕ)
    (qNetP : List (List ℕ × QuatS2P)) {cs : α → List Bool} {n : α → ℕ} {q : α → QuatZP}
    (hcs : Poly cs) (hn : Poly n) (hq : Poly q) :
    Poly (fun x => skCompileOne pow2S0 B0 qNetP (cs x) (n x) (q x)) :=
  Poly.comp (skCompileOne_poly pow2S0 B0 qNetP) (Poly.pair hcs (Poly.pair hn hq))

/-! ### Circuit Encoding & Complete SK Poly Compiler (f3Fun) -/

def gateWordTags (g : ℕ) : List ℕ :=
  if g = 0 then [1, 3, 1]
  else if g = 1 then [1, 1, 1, 3, 1, 1, 1]
  else if g = 2 then [1, 1, 1, 3, 1, 3]
  else if g = 3 then [1, 3, 1, 1, 1, 3]
  else if g = 4 then [0, 2, 2, 2, 2, 2, 2, 2, 0, 2]
  else [2, 2, 2, 2, 2, 2, 2, 0, 2, 0]

@[fun_prop] theorem gateWordTags_poly : Poly gateWordTags := by unfold gateWordTags; fun_prop

def tagWireEnc (w : ℕ) (t : ℕ) : List Bool :=
  (if t = 0 then [false] else if t = 1 then [true, false] else if t = 2 then [true, true, false]
    else [true, true, true, false]) ++
  (if w = 0 then [false] else [true, false])

@[fun_prop] theorem tagWireEnc_poly : Poly (fun x : ℕ × ℕ => tagWireEnc x.1 x.2) := by
  unfold tagWireEnc; fun_prop

@[fun_prop] theorem tagWireEnc_0_poly : Poly (fun t : ℕ => tagWireEnc 0 t) := by
  change Poly (fun t : ℕ => (fun x : ℕ × ℕ => tagWireEnc x.1 x.2) (0, t))
  exact Poly.comp tagWireEnc_poly (Poly.pair (Automatic.Poly.const 0) Poly.identity)

@[fun_prop] theorem tagWireEnc_1_poly : Poly (fun t : ℕ => tagWireEnc 1 t) := by
  change Poly (fun t : ℕ => (fun x : ℕ × ℕ => tagWireEnc x.1 x.2) (1, t))
  exact Poly.comp tagWireEnc_poly (Poly.pair (Automatic.Poly.const 1) Poly.identity)

def circEncode (ws0 ws1 : List ℕ) : List Bool :=
  let tags0 := ws0.reverse.flatMap (fun g => gateWordTags g)
  let tags1 := ws1.reverse.flatMap (fun g => gateWordTags g)
  let enc0 := tags0.flatMap (fun t => tagWireEnc 0 t)
  let enc1 := tags1.flatMap (fun t => tagWireEnc 1 t)
  let lenU := tags0.map (fun _ => true) ++ tags1.map (fun _ => true) ++ [false]
  [true, true, false] ++ lenU ++ enc0 ++ enc1

@[fun_prop] theorem circEncode_poly : Poly (fun x : List ℕ × List ℕ => circEncode x.1 x.2) := by
  unfold circEncode
  have h1 : Poly (fun x : List ℕ × List ℕ => x.1.reverse.flatMap (fun g => gateWordTags g)) :=
    Poly.list_flatMap (Poly.comp gateWordTags_poly Poly.snd) (list_reverse_comp Poly.fst)
  have h2 : Poly (fun x : List ℕ × List ℕ => x.2.reverse.flatMap (fun g => gateWordTags g)) :=
    Poly.list_flatMap (Poly.comp gateWordTags_poly Poly.snd) (list_reverse_comp Poly.snd)
  have he0 : Poly (fun x : List ℕ × List ℕ => (x.1.reverse.flatMap gateWordTags).flatMap (fun t => tagWireEnc 0 t)) :=
    Poly.list_flatMap (Poly.comp tagWireEnc_0_poly Poly.snd) h1
  have he1 : Poly (fun x : List ℕ × List ℕ => (x.2.reverse.flatMap gateWordTags).flatMap (fun t => tagWireEnc 1 t)) :=
    Poly.list_flatMap (Poly.comp tagWireEnc_1_poly Poly.snd) h2
  have hm0 : Poly (fun x : List ℕ × List ℕ => (x.1.reverse.flatMap gateWordTags).map (fun _ => true)) :=
    Poly.list_map (Automatic.Poly.const true) h1
  have hm1 : Poly (fun x : List ℕ × List ℕ => (x.2.reverse.flatMap gateWordTags).map (fun _ => true)) :=
    Poly.list_map (Automatic.Poly.const true) h2
  have hlen : Poly (fun x : List ℕ × List ℕ =>
      (x.1.reverse.flatMap gateWordTags).map (fun _ => true) ++
      (x.2.reverse.flatMap gateWordTags).map (fun _ => true) ++ [false]) :=
    list_append_comp (list_append_comp hm0 hm1) (Automatic.Poly.const [false])
  exact list_append_comp (list_append_comp (list_append_comp (Automatic.Poly.const [true, true, false]) hlen) he0) he1

def makeCap1 (C0 l0 : ℕ) (s : List Bool) : List Bool :=
  s ++ List.replicate (C0 + l0 + 20) true

@[fun_prop] theorem makeCap1_poly (C0 l0 : ℕ) : Poly (makeCap1 C0 l0) := by
  unfold makeCap1
  exact list_append_comp Poly.identity
    (Automatic.Poly.const (α := List Bool) (List.replicate (C0 + l0 + 20) true))

private def makeCapSq (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  (f s).flatMap (fun _ => f s)

private lemma makeCapSq_poly {f : List Bool → List Bool} (hf : Poly f) : Poly (makeCapSq f) := by
  unfold makeCapSq
  exact Poly.list_flatMap (Automatic.Poly.comp (f := f) hf (Poly.fst (α := List Bool) (β := Bool))) hf

private def repMulList (k : ℕ) (f : List Bool → List Bool) (s : List Bool) : List Bool :=
  (List.replicate k true).flatMap (fun _ => f s)

private lemma repMulList_poly (k : ℕ) {f : List Bool → List Bool} (hf : Poly f) :
    Poly (repMulList k f) := by
  unfold repMulList
  exact Poly.list_flatMap (Automatic.Poly.comp (f := f) hf (Poly.fst (α := List Bool) (β := Bool)))
    (Automatic.Poly.const (α := List Bool) (List.replicate k true))

def makeCap4 (B0 C0 l0 : ℕ) (s : List Bool) : List Bool :=
  repMulList (20 * B0 + 20 * l0 + 1000) (makeCapSq (makeCapSq (makeCap1 C0 l0))) s

@[fun_prop] theorem makeCap4_poly (B0 C0 l0 : ℕ) : Poly (makeCap4 B0 C0 l0) := by
  unfold makeCap4
  exact repMulList_poly _ (makeCapSq_poly (makeCapSq_poly (makeCap1_poly C0 l0)))

abbrev U2ApproxP := ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))

def u2MaxAbs (ap : U2ApproxP) : ℕ :=
  max (max ap.1.1.1.natAbs ap.1.1.2.natAbs) (max ap.1.2.1.natAbs ap.1.2.2.natAbs)

theorem u2MaxAbs_poly : Poly u2MaxAbs := by
  unfold u2MaxAbs
  have h111 : Poly (fun ap : U2ApproxP => ap.1.1.1.natAbs) :=
    int_abs_comp (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst))
  have h112 : Poly (fun ap : U2ApproxP => ap.1.1.2.natAbs) :=
    int_abs_comp (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst))
  have h121 : Poly (fun ap : U2ApproxP => ap.1.2.1.natAbs) :=
    int_abs_comp (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst))
  have h122 : Poly (fun ap : U2ApproxP => ap.1.2.2.natAbs) :=
    int_abs_comp (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))
  exact nat_max_comp (nat_max_comp h111 h112) (nat_max_comp h121 h122)

def u2MLvl (C0 : ℕ) (ap : U2ApproxP) : ℕ :=
  ((u2MaxAbs ap).bits.length - 100) / 4 + 4 + 4 + C0

theorem u2MLvl_poly (C0 : ℕ) : Poly (u2MLvl C0) := by
  unfold u2MLvl
  have hm := u2MaxAbs_poly
  have hk : Poly (fun ap : U2ApproxP => ((u2MaxAbs ap).bits.length - 100) / 4) :=
    nat_div_comp (nat_sub_comp (list_length_comp (nat_asList_comp hm)) (Automatic.Poly.const (α := U2ApproxP) 100))
      (Automatic.Poly.const (α := U2ApproxP) 4)
  exact nat_add_comp (nat_add_comp (nat_add_comp hk (Automatic.Poly.const (α := U2ApproxP) 4))
    (Automatic.Poly.const (α := U2ApproxP) 4)) (Automatic.Poly.const (α := U2ApproxP) C0)

theorem circEncode_comp {α : Type} [Coding α] {f g : α → List ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => circEncode (f x) (g x)) :=
  Automatic.Poly.comp (f := fun p : List ℕ × List ℕ => circEncode p.1 p.2)
    (g := fun x => (f x, g x)) circEncode_poly (Poly.pair hf hg)

def skArm0 (pow2S0 B0 C0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (x : U2ApproxP × List Bool) : List ℕ :=
  skCompileOne pow2S0 B0 qNetP x.2 (nOfM x.2 (u2MLvl C0 x.1)) (approxToSu2PairP x.1).2

theorem skArm0_poly (pow2S0 B0 C0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (skArm0 pow2S0 B0 C0 qNetP) := by
  have hcap : Poly (fun x : U2ApproxP × List Bool => x.2) := Poly.snd
  have hM : Poly (fun x : U2ApproxP × List Bool => u2MLvl C0 x.1) :=
    Automatic.Poly.comp (f := u2MLvl C0) (g := Prod.fst) (u2MLvl_poly C0)
      (Poly.fst (α := U2ApproxP) (β := List Bool))
  have hn : Poly (fun x : U2ApproxP × List Bool => nOfM x.2 (u2MLvl C0 x.1)) :=
    Automatic.Poly.comp (f := fun p : List Bool × ℕ => nOfM p.1 p.2)
      (g := fun x : U2ApproxP × List Bool => (x.2, u2MLvl C0 x.1))
      nOfM_poly (Poly.pair hcap hM)
  have hpq : Poly (fun x : U2ApproxP × List Bool => approxToSu2PairP x.1) :=
    Automatic.Poly.comp (f := approxToSu2PairP) (g := Prod.fst)
      approxToSu2PairP_poly (Poly.fst (α := U2ApproxP) (β := List Bool))
  have hpq2 : Poly (fun x : U2ApproxP × List Bool => (approxToSu2PairP x.1).2) :=
    Automatic.Poly.comp (f := Prod.snd) (g := fun x : U2ApproxP × List Bool => approxToSu2PairP x.1)
      Poly.snd hpq
  have hres : Poly (fun x : U2ApproxP × List Bool =>
      skCompileOne pow2S0 B0 qNetP x.2 (nOfM x.2 (u2MLvl C0 x.1)) (approxToSu2PairP x.1).2) :=
    Automatic.Poly.comp
      (f := fun y : List Bool × (ℕ × QuatZP) => skCompileOne pow2S0 B0 qNetP y.1 y.2.1 y.2.2)
      (g := fun x : U2ApproxP × List Bool =>
        (x.2, (nOfM x.2 (u2MLvl C0 x.1), (approxToSu2PairP x.1).2)))
      (skCompileOne_poly pow2S0 B0 qNetP)
      (Poly.pair hcap (Poly.pair hn hpq2))
  exact hres

def skArm1 (pow2S0 B0 C0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (x : U2ApproxP × List Bool) : List ℕ :=
  skCompileOne pow2S0 B0 qNetP x.2 (nOfM x.2 (u2MLvl C0 x.1)) (approxToSu2PairP x.1).1

theorem skArm1_poly (pow2S0 B0 C0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (skArm1 pow2S0 B0 C0 qNetP) := by
  have hcap : Poly (fun x : U2ApproxP × List Bool => x.2) := Poly.snd
  have hM : Poly (fun x : U2ApproxP × List Bool => u2MLvl C0 x.1) :=
    Automatic.Poly.comp (f := u2MLvl C0) (g := Prod.fst) (u2MLvl_poly C0)
      (Poly.fst (α := U2ApproxP) (β := List Bool))
  have hn : Poly (fun x : U2ApproxP × List Bool => nOfM x.2 (u2MLvl C0 x.1)) :=
    Automatic.Poly.comp (f := fun p : List Bool × ℕ => nOfM p.1 p.2)
      (g := fun x : U2ApproxP × List Bool => (x.2, u2MLvl C0 x.1))
      nOfM_poly (Poly.pair hcap hM)
  have hpq : Poly (fun x : U2ApproxP × List Bool => approxToSu2PairP x.1) :=
    Automatic.Poly.comp (f := approxToSu2PairP) (g := Prod.fst)
      approxToSu2PairP_poly (Poly.fst (α := U2ApproxP) (β := List Bool))
  have hpq1 : Poly (fun x : U2ApproxP × List Bool => (approxToSu2PairP x.1).1) :=
    Automatic.Poly.comp (f := Prod.fst) (g := fun x : U2ApproxP × List Bool => approxToSu2PairP x.1)
      Poly.fst hpq
  have hres : Poly (fun x : U2ApproxP × List Bool =>
      skCompileOne pow2S0 B0 qNetP x.2 (nOfM x.2 (u2MLvl C0 x.1)) (approxToSu2PairP x.1).1) :=
    Automatic.Poly.comp
      (f := fun y : List Bool × (ℕ × QuatZP) => skCompileOne pow2S0 B0 qNetP y.1 y.2.1 y.2.2)
      (g := fun x : U2ApproxP × List Bool =>
        (x.2, (nOfM x.2 (u2MLvl C0 x.1), (approxToSu2PairP x.1).1)))
      (skCompileOne_poly pow2S0 B0 qNetP)
      (Poly.pair hcap (Poly.pair hn hpq1))
  exact hres

def skFromApCap (pow2S0 B0 C0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (x : U2ApproxP × List Bool) : List Bool :=
  circEncode (skArm0 pow2S0 B0 C0 qNetP x) (skArm1 pow2S0 B0 C0 qNetP x)

theorem skFromApCap_poly (pow2S0 B0 C0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (skFromApCap pow2S0 B0 C0 qNetP) := by
  unfold skFromApCap
  exact circEncode_comp (skArm0_poly pow2S0 B0 C0 qNetP) (skArm1_poly pow2S0 B0 C0 qNetP)

theorem skFromApCap_comp {α : Type} [Coding α] (pow2S0 B0 C0 : ℕ)
    (qNetP : List (List ℕ × QuatS2P)) {f : α → U2ApproxP} {g : α → List Bool}
    (hf : Poly f) (hg : Poly g) :
    Poly (fun x => skFromApCap pow2S0 B0 C0 qNetP (f x, g x)) :=
  Automatic.Poly.comp (f := skFromApCap pow2S0 B0 C0 qNetP) (g := fun x => (f x, g x))
    (skFromApCap_poly pow2S0 B0 C0 qNetP) (Poly.pair hf hg)

def skFun (pow2S0 B0 C0 l0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) (s : List Bool) : List Bool :=
  skFromApCap pow2S0 B0 C0 qNetP (parseU2 s, makeCap4 B0 C0 l0 s)

theorem skFun_poly (pow2S0 B0 C0 l0 : ℕ) (qNetP : List (List ℕ × QuatS2P)) :
    Poly (skFun pow2S0 B0 C0 l0 qNetP) := by
  unfold skFun
  exact skFromApCap_comp pow2S0 B0 C0 qNetP parseU2_poly (makeCap4_poly B0 C0 l0)


end GL2QFT_SK_Sec3

namespace GL2QFT_SK_Sec4

open GL2QFT_SK_Sec1 GL2QFT_SK_Sec2 GL2QFT_SK_Sec3

/-! ### 4.1 Bitlength Bounds, Approximation Recovery, Capacity & n_of_k -/

def pow2S0 : ℕ := 2 ^ (2 * S₀ + 2)

def qNetP : List (List ℕ × QuatS2P) := qNet.map (fun e => (e.1.map Fin.val, e.2))

def toFin6 (g : ℕ) : Fin 6 := ⟨g % 6, Nat.mod_lt g (by decide)⟩

def toSUList (ws : List ℕ) : List (SU 2) := ws.map (fun g => gateSU (toFin6 g))

lemma toFin6_val {g : ℕ} (hg : g < 6) : (toFin6 g).val = g := Nat.mod_eq_of_lt hg

lemma toFin6_eq {g : ℕ} (hg : g < 6) : toFin6 g = ⟨g, hg⟩ := Fin.ext (toFin6_val hg)

lemma bits_len_le_of_lt (m K : ℕ) (h : m < 2 ^ K) : m.bits.length ≤ K := by
  have : m.size ≤ K := Nat.size_le.mpr h
  rw [← Nat.size_eq_bits_len] at this
  exact this

lemma lt_two_pow_bits_len (m : ℕ) : m < 2 ^ m.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.lt_size_self m

lemma bits_len_ge_of_pow_lt (m K : ℕ) (h : 2 ^ K < m) : K + 1 ≤ m.bits.length := by
  by_contra hlt
  have h1 : m.bits.length ≤ K := by omega
  have h2 : m < 2 ^ m.bits.length := lt_two_pow_bits_len m
  have h3 : 2 ^ m.bits.length ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) h1
  omega

lemma encBin_length_eq (m : ℕ) : (LocalHamiltonian.encBin m).length = 2 * m.bits.length + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => simp [ih]; omega
  simp [LocalHamiltonian.encBin, hfm]

lemma encSignedNat_length_eq (z : ℤ) :
    (encSignedNat z).length = 2 * z.natAbs.bits.length + 3 := by
  unfold encSignedNat
  have hb : (if z < 0 then [true] else [false]).length = 1 := by split_ifs <;> rfl
  rw [List.length_append, hb, encBin_length_eq]
  omega

private lemma dyadicC_eq (B : ℕ) (a : ℤ × ℤ) :
    dyadicC B a = (((a.1 : ℝ) / 2 ^ B : ℝ) : ℂ) + (((a.2 : ℝ) / 2 ^ B : ℝ) : ℂ) * Complex.I := by
  unfold dyadicC; push_cast; ring

lemma dyadicC_re (B : ℕ) (a : ℤ × ℤ) : (dyadicC B a).re = (a.1 : ℝ) / 2 ^ B := by
  rw [dyadicC_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma dyadicC_im (B : ℕ) (a : ℤ × ℤ) : (dyadicC B a).im = (a.2 : ℝ) / 2 ^ B := by
  rw [dyadicC_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma unitary_row_norm_sq (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ) (r : Qubits 1) :
    ‖U r (fun _ => false)‖ ^ 2 + ‖U r (fun _ => true)‖ ^ 2 = 1 := by
  have hm : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hrr := congrFun (congrFun hm r) r
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hrr
  have hsum : (∑ c : Qubits 1, U r c * star (U r c)) =
      U r (fun _ => true) * star (U r (fun _ => true)) +
      U r (fun _ => false) * star (U r (fun _ => false)) := by
    have h1 : (∑ b : Bool, U r (q1Equiv.symm b) * star (U r (q1Equiv.symm b))) =
        ∑ c : Qubits 1, U r c * star (U r c) :=
      Equiv.sum_comp q1Equiv.symm (fun c => U r c * star (U r c))
    rw [← h1, Fintype.sum_bool]
    rfl
  rw [hsum] at hrr
  have hre := congrArg Complex.re hrr
  have hz : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [Complex.add_re, Complex.one_re, hz] at hre
  linarith

lemma unitary_entry_norm_le_one (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ) (i j : Qubits 1) : ‖U i j‖ ≤ 1 := by
  have hr := unitary_row_norm_sq U hU i
  have hj : j = (fun _ => false) ∨ j = (fun _ => true) := by
    cases h : q1Equiv j
    · left; ext a; fin_cases a; exact h
    · right; ext a; fin_cases a; exact h
  have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
    rcases hj with rfl | rfl <;> nlinarith [norm_nonneg (U i (fun _ => false)), norm_nonneg (U i (fun _ => true))]
  nlinarith [norm_nonneg (U i j)]

private lemma natAbs_le_of_dyadic_err {zℂ : ℂ} {B : ℕ} {a : ℤ × ℤ}
    (hz : ‖zℂ‖ ≤ 1) (herr : ‖zℂ - dyadicC B a‖ ≤ (1 / 2 : ℝ) ^ B) :
    a.1.natAbs ≤ 2 ^ B + 1 ∧ a.2.natAbs ≤ 2 ^ B + 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hre_err : |zℂ.re - (a.1 : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B := by
    rw [← dyadicC_re B a, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans herr
  have him_err : |zℂ.im - (a.2 : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B := by
    rw [← dyadicC_im B a, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans herr
  have hre_le : |zℂ.re| ≤ 1 := (Complex.abs_re_le_norm zℂ).trans hz
  have him_le : |zℂ.im| ≤ 1 := (Complex.abs_im_le_norm zℂ).trans hz
  have ha1 : |(a.1 : ℝ)| ≤ (2 : ℝ) ^ B + 1 := by
    have hdiv : |(a.1 : ℝ)| / (2 : ℝ) ^ B ≤ 1 + (1 / 2 : ℝ) ^ B := by
      rw [← abs_of_pos hpow_pos, ← abs_div]
      have htri := abs_sub_le ((a.1 : ℝ) / 2 ^ B) zℂ.re 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      linarith [abs_le.mp hre_err, abs_le.mp hre_le]
    have hmul := mul_le_mul_of_nonneg_right hdiv hpow_pos.le
    rw [div_mul_cancel₀ _ hpow_pos.ne', add_mul, one_mul, one_div, inv_pow,
      inv_mul_cancel₀ hpow_pos.ne'] at hmul
    exact hmul
  have ha2 : |(a.2 : ℝ)| ≤ (2 : ℝ) ^ B + 1 := by
    have hdiv : |(a.2 : ℝ)| / (2 : ℝ) ^ B ≤ 1 + (1 / 2 : ℝ) ^ B := by
      rw [← abs_of_pos hpow_pos, ← abs_div]
      have htri := abs_sub_le ((a.2 : ℝ) / 2 ^ B) zℂ.im 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      linarith [abs_le.mp him_err, abs_le.mp him_le]
    have hmul := mul_le_mul_of_nonneg_right hdiv hpow_pos.le
    rw [div_mul_cancel₀ _ hpow_pos.ne', add_mul, one_mul, one_div, inv_pow,
      inv_mul_cancel₀ hpow_pos.ne'] at hmul
    exact hmul
  have hn1 : (a.1.natAbs : ℝ) ≤ ((2 ^ B + 1 : ℕ) : ℝ) := by
    push_cast; simpa [← Int.cast_abs] using ha1
  have hn2 : (a.2.natAbs : ℝ) ≤ ((2 ^ B + 1 : ℕ) : ℝ) := by
    push_cast; simpa [← Int.cast_abs] using ha2
  exact ⟨by exact_mod_cast hn1, by exact_mod_cast hn2⟩

private lemma natAbs_gt_pow_of_half {x : ℝ} {z : ℤ} {B : ℕ} (hB : 10 ≤ B)
    (hx : 1 / 2 ≤ |x|) (herr : |x - (z : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B) :
    2 ^ (B - 2) < z.natAbs := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hdiv : 1 / 2 - (1 / 2 : ℝ) ^ B ≤ |(z : ℝ)| / (2 : ℝ) ^ B := by
    rw [← abs_of_pos hpow_pos, ← abs_div]
    have ht := abs_sub_le x ((z : ℝ) / 2 ^ B) 0
    rw [sub_zero, sub_zero] at ht
    linarith [abs_le.mp herr]
  have hmul := mul_le_mul_of_nonneg_right hdiv hpow_pos.le
  rw [div_mul_cancel₀ _ hpow_pos.ne', sub_mul, one_div, inv_pow, inv_mul_cancel₀ hpow_pos.ne'] at hmul
  have hB2 : B = (B - 2) + 2 := by omega
  have h2B : (2 : ℝ) ^ B = 4 * (2 : ℝ) ^ (B - 2) := by
    conv_lhs => rw [hB2, pow_add]
    ring
  rw [h2B] at hmul
  have h2ge : (4 : ℝ) ≤ (2 : ℝ) ^ (B - 2) := by
    have : 2 ^ 2 ≤ 2 ^ (B - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hgt : (2 : ℝ) ^ (B - 2) < |(z : ℝ)| := by linarith
  have hnat : ((2 ^ (B - 2) : ℕ) : ℝ) < (z.natAbs : ℝ) := by
    push_cast; simpa [← Int.cast_abs] using hgt
  exact_mod_cast hnat

lemma u2_approx_recovery (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (k : ℕ) (a : Qubits 1 → Qubits 1 → ℤ × ℤ)
    (ha_err : ∀ i j, ‖U i j - dyadicC (4 * k + 102) (a i j)‖ ≤ (1 / 2 : ℝ) ^ (4 * k + 102)) :
    let B := 4 * k + 102
    let a00 := a (fun _ => false) (fun _ => false)
    let a01 := a (fun _ => false) (fun _ => true)
    let a10 := a (fun _ => true) (fun _ => false)
    let a11 := a (fun _ => true) (fun _ => true)
    let ap : U2ApproxP := ((a00, a01), (a10, a11))
    let s := encU2Approx a00 a01 a10 a11
    let M_lvl := k + 8 + C₀
    let cap := makeCap4 B₀ C₀ l₀ s
    (∀ i j, (a i j).1.natAbs ≤ 2 ^ B + 1 ∧ (a i j).2.natAbs ≤ 2 ^ B + 1) ∧
    2 ^ (B - 2) < u2MaxAbs ap ∧
    u2MaxAbs ap < 2 ^ (B + 1) ∧
    u2MLvl C₀ ap = M_lvl ∧
    8 * k + 205 ≤ s.length ∧
    M_lvl ^ 4 * (20 * B₀ + 20 * l₀ + 1000) ≤ cap.length ∧
    2 * M_lvl ≤ cap.length ∧
    2 * l₀ ≤ cap.length ∧
    B ≤ 10 * cap.length := by
  dsimp only
  obtain ⟨B, hB_eq⟩ : ∃ x : ℕ, x = 4 * k + 102 := ⟨_, rfl⟩
  obtain ⟨a00, ha00⟩ : ∃ x, x = a (fun _ => false) (fun _ => false) := ⟨_, rfl⟩
  obtain ⟨a01, ha01⟩ : ∃ x, x = a (fun _ => false) (fun _ => true) := ⟨_, rfl⟩
  obtain ⟨a10, ha10⟩ : ∃ x, x = a (fun _ => true) (fun _ => false) := ⟨_, rfl⟩
  obtain ⟨a11, ha11⟩ : ∃ x, x = a (fun _ => true) (fun _ => true) := ⟨_, rfl⟩
  obtain ⟨ap, hap⟩ : ∃ x : U2ApproxP, x = ((a00, a01), (a10, a11)) := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ x : List Bool, x = encU2Approx a00 a01 a10 a11 := ⟨_, rfl⟩
  obtain ⟨M_lvl, hM_def⟩ : ∃ x : ℕ, x = k + 8 + C₀ := ⟨_, rfl⟩
  obtain ⟨cap, hcap_def⟩ : ∃ x : List Bool, x = makeCap4 B₀ C₀ l₀ s := ⟨_, rfl⟩
  rw [← hB_eq] at ha_err ⊢
  rw [← ha00, ← ha01, ← ha10, ← ha11]
  rw [← hap, ← hs_def, ← hM_def, ← hcap_def]
  have hle_all : ∀ i j, (a i j).1.natAbs ≤ 2 ^ B + 1 ∧ (a i j).2.natAbs ≤ 2 ^ B + 1 := fun i j =>
    natAbs_le_of_dyadic_err (unitary_entry_norm_le_one U hU i j) (hB_eq ▸ ha_err i j)
  have hB10 : 10 ≤ B := by omega
  have hr0 := unitary_row_norm_sq U hU (fun _ => false)
  obtain ⟨u00, hu00⟩ : ∃ x : ℂ, x = U (fun _ => false) (fun _ => false) := ⟨_, rfl⟩
  obtain ⟨u01, hu01⟩ : ∃ x : ℂ, x = U (fun _ => false) (fun _ => true) := ⟨_, rfl⟩
  rw [← hu00, ← hu01] at hr0
  have hsum4 : u00.re ^ 2 + u00.im ^ 2 + u01.re ^ 2 + u01.im ^ 2 = 1 := by
    have h0 : ‖u00‖ ^ 2 = u00.re ^ 2 + u00.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h1 : ‖u01‖ ^ 2 = u01.re ^ 2 + u01.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith only [hr0, h0, h1]
  have hhalf : 1 / 2 ≤ |u00.re| ∨ 1 / 2 ≤ |u00.im| ∨ 1 / 2 ≤ |u01.re| ∨ 1 / 2 ≤ |u01.im| := by
    by_contra hnot
    push Not at hnot
    have s1 : u00.re ^ 2 < 1 / 4 := by
      have := mul_self_lt_mul_self (abs_nonneg u00.re) hnot.1; rw [← sq, sq_abs] at this; linarith only [this]
    have s2 : u00.im ^ 2 < 1 / 4 := by
      have := mul_self_lt_mul_self (abs_nonneg u00.im) hnot.2.1; rw [← sq, sq_abs] at this; linarith only [this]
    have s3 : u01.re ^ 2 < 1 / 4 := by
      have := mul_self_lt_mul_self (abs_nonneg u01.re) hnot.2.2.1; rw [← sq, sq_abs] at this; linarith only [this]
    have s4 : u01.im ^ 2 < 1 / 4 := by
      have := mul_self_lt_mul_self (abs_nonneg u01.im) hnot.2.2.2; rw [← sq, sq_abs] at this; linarith only [this]
    linarith only [hsum4, s1, s2, s3, s4]
  have herr00 : ‖u00 - dyadicC B a00‖ ≤ (1 / 2 : ℝ) ^ B := by
    rw [hu00, ha00]; exact ha_err _ _
  have herr01 : ‖u01 - dyadicC B a01‖ ≤ (1 / 2 : ℝ) ^ B := by
    rw [hu01, ha01]; exact ha_err _ _
  have hre_e00 : |u00.re - (a00.1 : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B := by
    rw [← dyadicC_re B a00, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans herr00
  have him_e00 : |u00.im - (a00.2 : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B := by
    rw [← dyadicC_im B a00, ← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans herr00
  have hre_e01 : |u01.re - (a01.1 : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B := by
    rw [← dyadicC_re B a01, ← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans herr01
  have him_e01 : |u01.im - (a01.2 : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B := by
    rw [← dyadicC_im B a01, ← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans herr01
  have hgt_pow : 2 ^ (B - 2) < u2MaxAbs ap := by
    rw [hap]
    rcases hhalf with h | h | h | h
    · have := natAbs_gt_pow_of_half hB10 h hre_e00
      exact lt_of_lt_of_le this (le_trans (le_max_left _ _) (le_max_left _ _))
    · have := natAbs_gt_pow_of_half hB10 h him_e00
      exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_left _ _))
    · have := natAbs_gt_pow_of_half hB10 h hre_e01
      exact lt_of_lt_of_le this (le_trans (le_max_left _ _) (le_max_right _ _))
    · have := natAbs_gt_pow_of_half hB10 h him_e01
      exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_right _ _))
  have hpowB_gt1 : 1 < 2 ^ B := Nat.one_lt_pow (by omega) (by norm_num)
  have hlt_pow : u2MaxAbs ap < 2 ^ (B + 1) := by
    have h00 := hle_all (fun _ => false) (fun _ => false)
    have h01 := hle_all (fun _ => false) (fun _ => true)
    rw [← ha00] at h00; rw [← ha01] at h01
    have hle1 : u2MaxAbs ap ≤ 2 ^ B + 1 := by
      rw [hap]; exact max_le (max_le h00.1 h00.2) (max_le h01.1 h01.2)
    have h2 : 2 ^ B + 1 < 2 ^ (B + 1) := by
      calc 2 ^ B + 1 < 2 ^ B + 2 ^ B := Nat.add_lt_add_left hpowB_gt1 _
        _ = 2 ^ (B + 1) := by rw [pow_succ']; ring
    exact lt_of_le_of_lt hle1 h2
  have hbits_lo : B - 1 ≤ (u2MaxAbs ap).bits.length := by
    have h := bits_len_ge_of_pow_lt (u2MaxAbs ap) (B - 2) hgt_pow
    have hB2 : (B - 2) + 1 = B - 1 := by omega
    rwa [hB2] at h
  have hbits_hi : (u2MaxAbs ap).bits.length ≤ B + 1 :=
    bits_len_le_of_lt (u2MaxAbs ap) (B + 1) hlt_pow
  have hk_eq : ((u2MaxAbs ap).bits.length - 100) / 4 = k := by omega
  have hM_eq : u2MLvl C₀ ap = M_lvl := by
    dsimp only [u2MLvl]; rw [hk_eq, hM_def]
  have hs_len : 8 * k + 205 ≤ s.length := by
    have hbits_ge : 4 * k + 101 ≤ (u2MaxAbs ap).bits.length := by omega
    have hlen_u2 : s.length = (encDyadicC a00).length + (encDyadicC a01).length +
        (encDyadicC a10).length + (encDyadicC a11).length := by
      rw [hs_def]; simp only [encU2Approx, List.length_append, add_assoc]
    have hd00 : (encDyadicC a00).length = (encSignedNat a00.1).length + (encSignedNat a00.2).length := by
      simp only [encDyadicC, List.length_append]
    have hd01 : (encDyadicC a01).length = (encSignedNat a01.1).length + (encSignedNat a01.2).length := by
      simp only [encDyadicC, List.length_append]
    have hmax2 : ∀ x y : ℕ, max x y = x ∨ max x y = y := fun x y => by
      rcases le_total x y with h | h
      · exact Or.inr (max_eq_right h)
      · exact Or.inl (max_eq_left h)
    have hlb : u2MaxAbs ap = a00.1.natAbs ∨ u2MaxAbs ap = a00.2.natAbs ∨
        u2MaxAbs ap = a01.1.natAbs ∨ u2MaxAbs ap = a01.2.natAbs := by
      rw [hap]; dsimp only [u2MaxAbs]
      rcases hmax2 (max a00.1.natAbs a00.2.natAbs) (max a01.1.natAbs a01.2.natAbs) with h | h
      · rcases hmax2 a00.1.natAbs a00.2.natAbs with h1 | h1
        · exact Or.inl (h.trans h1)
        · exact Or.inr (Or.inl (h.trans h1))
      · rcases hmax2 a01.1.natAbs a01.2.natAbs with h1 | h1
        · exact Or.inr (Or.inr (Or.inl (h.trans h1)))
        · exact Or.inr (Or.inr (Or.inr (h.trans h1)))
    have hge_len : ∀ z : ℤ, 4 * k + 101 ≤ z.natAbs.bits.length → 8 * k + 205 ≤ (encSignedNat z).length := by
      intro z hz; have := encSignedNat_length_eq z; omega
    rcases hlb with hmn | hmn | hmn | hmn
    · have h1 := hge_len a00.1 (hmn ▸ hbits_ge); omega
    · have h1 := hge_len a00.2 (hmn ▸ hbits_ge); omega
    · have h1 := hge_len a01.1 (hmn ▸ hbits_ge); omega
    · have h1 := hge_len a01.2 (hmn ▸ hbits_ge); omega
  have hcap1_len : M_lvl + l₀ ≤ (makeCap1 C₀ l₀ s).length := by
    dsimp only [makeCap1]; simp only [List.length_append, List.length_replicate]; omega
  have hlen_sq : ∀ (f : List Bool → List Bool) (x : List Bool),
      (makeCapSq f x).length = (f x).length * (f x).length := by
    intro f x
    dsimp only [makeCapSq]
    rw [List.length_flatMap]
    simp
  have hlen_rep : ∀ (c : ℕ) (f : List Bool → List Bool) (x : List Bool),
      (repMulList c f x).length = c * (f x).length := by
    intro c f x
    dsimp only [repMulList]
    rw [List.length_flatMap]
    simp
  have hcap_eq : cap.length = (20 * B₀ + 20 * l₀ + 1000) * ((makeCap1 C₀ l₀ s).length ^ 4) := by
    rw [hcap_def]; dsimp only [makeCap4]
    rw [hlen_rep, hlen_sq, hlen_sq]
    ring
  have hM_le1 : M_lvl ≤ (makeCap1 C₀ l₀ s).length := by
    have hs_pos : M_lvl + l₀ ≤ (makeCap1 C₀ l₀ s).length := hcap1_len
    exact Nat.le_trans (Nat.le_add_right _ l₀) hs_pos
  have hpow4 : M_lvl ^ 4 ≤ (makeCap1 C₀ l₀ s).length ^ 4 := Nat.pow_le_pow_left hM_le1 4
  have hcap_ge : M_lvl ^ 4 * (20 * B₀ + 20 * l₀ + 1000) ≤ cap.length := by
    rw [hcap_eq, Nat.mul_comm (20 * B₀ + 20 * l₀ + 1000)]
    exact Nat.mul_le_mul_right (20 * B₀ + 20 * l₀ + 1000) hpow4
  have hM_ge8 : 8 ≤ M_lvl := by
    rw [hM_def]; exact Nat.le_trans (Nat.le_add_left 8 k) (Nat.le_add_right (k + 8) C₀)
  have hM4_pos : 1 ≤ M_lvl ^ 4 := Nat.one_le_pow 4 M_lvl (Nat.lt_of_lt_of_le (by decide) hM_ge8)
  have hM_le_M4 : M_lvl ≤ M_lvl ^ 4 := by
    have hM3 : 1 ≤ M_lvl ^ 3 := Nat.one_le_pow 3 M_lvl (Nat.lt_of_lt_of_le (by decide) hM_ge8)
    calc M_lvl = M_lvl * 1 := (Nat.mul_one M_lvl).symm
      _ ≤ M_lvl * M_lvl ^ 3 := Nat.mul_le_mul_left M_lvl hM3
      _ = M_lvl ^ 4 := by ring
  have h2M : 2 * M_lvl ≤ cap.length := by
    have h1 : 2 * M_lvl ≤ M_lvl ^ 4 * 1000 := by
      calc 2 * M_lvl ≤ 1000 * M_lvl := Nat.mul_le_mul_right M_lvl (by decide)
        _ = M_lvl * 1000 := Nat.mul_comm _ _
        _ ≤ M_lvl ^ 4 * 1000 := Nat.mul_le_mul_right 1000 hM_le_M4
    have h2 : M_lvl ^ 4 * 1000 ≤ M_lvl ^ 4 * (20 * B₀ + 20 * l₀ + 1000) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left 1000 _)
    exact h1.trans (h2.trans hcap_ge)
  have h2l0 : 2 * l₀ ≤ cap.length := by
    have h1 : 2 * l₀ ≤ 20 * B₀ + 20 * l₀ + 1000 := by
      calc 2 * l₀ ≤ 20 * l₀ := Nat.mul_le_mul_right l₀ (by decide)
        _ ≤ 20 * B₀ + 20 * l₀ := Nat.le_add_left _ _
        _ ≤ 20 * B₀ + 20 * l₀ + 1000 := Nat.le_add_right _ _
    have h2 : 1 * (20 * B₀ + 20 * l₀ + 1000) ≤ M_lvl ^ 4 * (20 * B₀ + 20 * l₀ + 1000) :=
      Nat.mul_le_mul_right _ hM4_pos
    rw [Nat.one_mul] at h2
    exact h1.trans (h2.trans hcap_ge)
  have hB_cap : B ≤ 10 * cap.length := by
    have hB_le_s : B ≤ s.length := by
      calc B = 4 * k + 102 := hB_eq
        _ ≤ 8 * k + 205 := Nat.add_le_add (Nat.mul_le_mul_right k (by decide)) (by decide)
        _ ≤ s.length := hs_len
    have h1 : (makeCap1 C₀ l₀ s).length ≤ (makeCap1 C₀ l₀ s).length ^ 4 := by
      have hpos : 1 ≤ (makeCap1 C₀ l₀ s).length := Nat.le_trans (by decide : 1 ≤ 8) (hM_ge8.trans hM_le1)
      have hp3 : 1 ≤ (makeCap1 C₀ l₀ s).length ^ 3 := Nat.one_le_pow 3 _ hpos
      calc (makeCap1 C₀ l₀ s).length = (makeCap1 C₀ l₀ s).length * 1 := (Nat.mul_one _).symm
        _ ≤ (makeCap1 C₀ l₀ s).length * (makeCap1 C₀ l₀ s).length ^ 3 := Nat.mul_le_mul_left _ hp3
        _ = (makeCap1 C₀ l₀ s).length ^ 4 := by ring
    have h2 : s.length ≤ (makeCap1 C₀ l₀ s).length := by
      dsimp only [makeCap1]; simp only [List.length_append, List.length_replicate]; exact Nat.le_add_right _ _
    have h3 : (makeCap1 C₀ l₀ s).length ^ 4 ≤ cap.length := by
      rw [hcap_eq]
      exact Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 1000 _))
    have h4 : cap.length ≤ 10 * cap.length := Nat.le_mul_of_pos_left _ (by decide)
    exact hB_le_s.trans (h2.trans (h1.trans (h3.trans h4)))
  exact ⟨hle_all, hgt_pow, hlt_pow, hM_eq, hs_len, hcap_ge, h2M, h2l0, hB_cap⟩

lemma nOfM_eq_n_of_k (cap : List Bool) (k : ℕ) (hcap : 2 * (k + 8 + C₀) ≤ cap.length) :
    nOfM cap (k + 8 + C₀) = n_of_k (k + 4) := by
  set M := k + 8 + C₀
  have hbridge : ∀ (L : List Bool) (st : ℕ × ℕ × ℕ),
      (L.foldl nStepFull (M, st)).2 = L.foldl (nStep M) st ∧
      (L.foldl nStepFull (M, st)).1 = M := by
    intro L
    induction L with
    | nil => intro st; exact ⟨rfl, rfl⟩
    | cons b L ih =>
        intro st
        simp only [List.foldl_cons]
        have hstep : nStepFull (M, st) b = (M, nStep M st b) := by
          dsimp [nStepFull, nStep]
          split_ifs <;> rfl
        rw [hstep]
        exact ih (nStep M st b)
  have hrep : ∀ (L1 L2 : List Bool) (st : ℕ × ℕ × ℕ), L1.length = L2.length →
      L1.foldl (nStep M) st = L2.foldl (nStep M) st := by
    intro L1
    induction L1 with
    | nil =>
        intro L2 st hlen
        cases L2 with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons b1 L1 ih =>
        intro L2 st hlen
        cases L2 with
        | nil => simp at hlen
        | cons b2 L2 =>
            simp only [List.foldl_cons]
            have hstep : nStep M st b1 = nStep M st b2 := rfl
            rw [hstep]
            exact ih L2 (nStep M st b2) (by simp at hlen; omega)
  dsimp [nOfM, n_of_k]
  have h1 := (hbridge (cap.take (2 * M)) (0, (1, 1))).1
  have hlen : (cap.take (2 * M)).length = (List.replicate (2 * M) true).length := by
    rw [List.length_take_of_le hcap, List.length_replicate]
  have h2 := hrep (cap.take (2 * M)) (List.replicate (2 * M) true) (0, (1, 1)) hlen
  have hMeq : k + 4 + 4 + C₀ = M := by omega
  rw [show k + 4 + 4 + C₀ = M by omega]
  exact congrArg Prod.fst (h1.trans h2)

/-! ### 4.2 Poly-vs-Math Equivalence and Stack Machine Simulation -/

lemma floorZS2DivP_eq (x : ZS2) (q : ℕ) : floorZS2DivP (x, q) = floorZS2Div x q := by
  dsimp [floorZS2DivP, floorZS2Div]
  rw [sqrtNat_eq]
  rfl

lemma quatZMulS2InvCap_eq (cap : List Bool) (a : QuatZ) (b : QuatS2) (hb : b.2 ≤ cap.length) :
    quatZMulS2InvCap (cap, (a, b)) = quatZMulS2Inv a b := by
  dsimp [quatZMulS2InvCap, quatZMulS2Inv]
  rw [pow2Cap_eq hb]
  rfl

lemma gateQ4S2P_eq {g : ℕ} (hg : g < 6) : gateQ4S2P g = gateQ4S2 ⟨g, hg⟩ := by
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma seqQuatS2P_eq (ws : List ℕ) (hws : ∀ g ∈ ws, g < 6) :
    seqQuatS2P ws = seqQuatS2 (ws.map toFin6) := by
  have hfold : ∀ (ls : List ℕ) (hls : ∀ g ∈ ls, g < 6) (acc : QuatS2),
      ls.foldl seqQuatStep acc = ((ls.map toFin6).map (fun i => (gateQ4S2 i, 2))).foldl quatS2Mul acc := by
    intro ls
    induction ls with
    | nil => intro _ acc; rfl
    | cons g ls ih =>
        intro hls acc
        have hg : g < 6 := hls g List.mem_cons_self
        have hls' : ∀ x ∈ ls, x < 6 := fun x hx => hls x (List.mem_cons_of_mem _ hx)
        simp only [List.foldl_cons, List.map_cons]
        have hs : seqQuatStep acc g = quatS2Mul acc (gateQ4S2 (toFin6 g), 2) := by
          dsimp [seqQuatStep, quatS2Mul]
          rw [gateQ4S2P_eq hg, toFin6_eq hg]
          rfl
        rw [hs]
        exact ih hls' _
  exact hfold ws hws quatS2One

lemma seqQuatS2_snd (ws : List (Fin 6)) : (seqQuatS2 ws).2 = 2 * ws.length := by
  have hfold : ∀ (ls : List (Fin 6)) (acc : QuatS2),
      ((ls.map (fun i => (gateQ4S2 i, 2))).foldl quatS2Mul acc).2 = acc.2 + 2 * ls.length := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons g ls ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, List.length_cons, ih]
        dsimp [quatS2Mul]
        omega
  simpa [seqQuatS2, quatS2One] using hfold ws quatS2One

lemma invSeqP_lt6 (ws : List ℕ) (hws : ∀ g ∈ ws, g < 6) : ∀ g ∈ invSeqP ws, g < 6 := by
  intro g hg
  dsimp [invSeqP] at hg
  rcases List.mem_map.mp hg with ⟨x, _, rfl⟩
  dsimp [gateInvN]
  split_ifs <;> omega

lemma invSeqP_length (ws : List ℕ) : (invSeqP ws).length = ws.length := by
  dsimp [invSeqP]; simp

lemma invSeqP_toSUList (ws : List ℕ) (hws : ∀ g ∈ ws, g < 6) :
    toSUList (invSeqP ws) = invSeq (toSUList ws) := by
  dsimp [toSUList, invSeqP, invSeq]
  rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  have hg6 : g < 6 := hws g hg
  dsimp only [Function.comp_apply]
  rw [gateSU_inv_eq]
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma basicPredQP_eq (cap : List Bool) (q : QuatZ) (e : List (Fin 6) × QuatS2)
    (he : e.2.2 ≤ cap.length) :
    basicPredQP pow2S0 ((cap, q), (e.1.map Fin.val, e.2)) = basicPredQ q e := by
  dsimp [basicPredQP, basicPredQ]
  rw [pow2Cap_eq he]
  rfl

private lemma list_head?_filter_eq_find? {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).head? = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hp : p x <;> simp [List.find?, hp, ih]

private lemma basic_find?_some (U : SU 2) :
    ∃ e ∈ qNet, qNet.find? (basicPredSU U) = some e := by
  obtain ⟨S, hSG, hSlen, hSdist⟩ := base_l0_spec U
  have hpull : ∀ T : List (SU 2), (∀ g ∈ T, g ∈ G) → ∃ w : List (Fin 6), w.length = T.length ∧ w.map gateSU = T := by
    intro T
    induction T with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons x xs ih =>
        intro hx
        rcases Finset.mem_image.mp (hx x List.mem_cons_self) with ⟨i, _, rfl⟩
        obtain ⟨w, hwl, hwm⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        exact ⟨i :: w, by simp [hwl], by simp [hwm]⟩
  obtain ⟨w0, hw0len, hw0map⟩ := hpull S hSG
  have hw0_T0 : w0 ∈ T₀ := mem_allWords_of_len_le l₀ w0 (by omega)
  have he_qNet : (w0, seqQuatS2 w0) ∈ qNet := List.mem_map.mpr ⟨w0, hw0_T0, rfl⟩
  have hpred0 : basicPredSU U (w0, seqQuatS2 w0) = true := by
    rw [basicPredSU, decide_eq_true_eq]
    have hsu_s : opDist U (seqUnitary S) =
        Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w0)))) := by
      have hm2 := quatS2Val_seq w0
      rw [hw0map] at hm2
      have hSeq : seqUnitary S = quatSU (quatS2Val (seqQuatS2 w0)) (quatNormSq_seqQuatS2 w0) := by
        ext r c; exact congrFun (congrFun hm2 r) c
      have heq := opDist_quatSU (suToQuat U) (quatS2Val (seqQuatS2 w0)) (suToQuat_normSq U) (quatNormSq_seqQuatS2 w0)
      rw [suToQuat_eq U, ← hSeq] at heq
      exact heq
    rw [hsu_s] at hSdist
    have hlt : Real.sqrt (quatNormSq (quatSub (suToQuat U) (quatS2Val (seqQuatS2 w0)))) < ε₀SK / 2 :=
      hSdist.trans (by linarith [eps0_pos])
    have hsq := sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith [eps0_pos] : (0 : ℝ) ≤ ε₀SK / 2) |>.mpr hlt
    rwa [Real.sq_sqrt (quatNormSq_nonneg _)] at hsq
  cases hf : qNet.find? (basicPredSU U) with
  | none => exact absurd hpred0 (List.find?_eq_none.mp hf _ he_qNet)
  | some e => exact ⟨e, List.mem_of_find?_eq_some hf, rfl⟩

lemma basicQP_spec (cap : List Bool) (hlen : 2 * l₀ ≤ cap.length) (q : QuatZ)
    (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1) :
    let ws := basicQP pow2S0 qNetP (cap, q)
    ws.length ≤ l₀ ∧ (∀ g ∈ ws, g < 6) ∧
    toSUList ws = basic (quatSU (quatZVal q) hqnorm) := by
  set U := quatSU (quatZVal q) hqnorm
  have hagree : ∀ e ∈ qNet, basicPredQP pow2S0 ((cap, q), (e.1.map Fin.val, e.2)) = basicPredSU U e := by
    intro e he
    rcases List.mem_map.mp he with ⟨w, hwT0, rfl⟩
    have hw_len : w.length ≤ l₀ := allWords_len_le l₀ w hwT0
    have he_len : (seqQuatS2 w).2 ≤ cap.length := by rw [seqQuatS2_snd]; omega
    rw [basicPredQP_eq cap q _ he_len, basicPredQ_agree q hqD hqnorm]
  have hfilter : (qNetP.filter (fun e => basicPredQP pow2S0 ((cap, q), e))) =
      (qNet.filter (basicPredSU U)).map (fun e => (e.1.map Fin.val, e.2)) := by
    dsimp [qNetP]
    suffices hgen : ∀ xs : List (List (Fin 6) × QuatS2),
        (∀ x ∈ xs, basicPredQP pow2S0 ((cap, q), (x.1.map Fin.val, x.2)) = basicPredSU U x) →
        (xs.map (fun e => (e.1.map Fin.val, e.2)) |>.filter (fun e => basicPredQP pow2S0 ((cap, q), e))) =
        (xs.filter (basicPredSU U)).map (fun e => (e.1.map Fin.val, e.2)) from
      hgen qNet hagree
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons e es ih =>
        have hhd := hxs e List.mem_cons_self
        have hes := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.filter_cons]
        rw [hhd]
        cases basicPredSU U e <;> simp [hes]
  obtain ⟨e, he_mem, he_find⟩ := basic_find?_some U
  have hhead : (qNet.filter (basicPredSU U)).head? = some e := by
    rw [list_head?_filter_eq_find?, he_find]
  have hheadP : (qNetP.filter (fun e => basicPredQP pow2S0 ((cap, q), e))).head? =
      some (e.1.map Fin.val, e.2) := by
    rw [hfilter, List.head?_map, hhead]; rfl
  have hws : basicQP pow2S0 qNetP (cap, q) = e.1.map Fin.val := by
    dsimp [basicQP]; rw [hheadP]; rfl
  rcases List.mem_map.mp he_mem with ⟨w, hwT0, rfl⟩
  dsimp only at hws ⊢
  rw [hws]
  refine ⟨?_, ?_, ?_⟩
  · simpa using allWords_len_le l₀ w hwT0
  · intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact i.isLt
  · dsimp [basic, toSUList]
    rw [he_find, List.map_map]
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_apply]
    rw [toFin6_eq i.isLt]


lemma gcCore_bits_bound (P M : ℕ) (hP : P = 2 ^ M) (iq1 iq2 iq3 : ℤ)
    (hiq : iq1.natAbs ≤ P ∧ iq2.natAbs ≤ P ∧ iq3.natAbs ≤ P) :
    quatZBitsOk (4 * M + 12, (gcCore P iq1 iq2 iq3).1) = true ∧
    quatZBitsOk (4 * M + 12, (gcCore P iq1 iq2 iq3).2) = true := by
  have hb := GL2QFT_SK_Sec2.gcCoreFn_spec.2.2.1 P M iq1 iq2 iq3 hP hiq
  dsimp only at hb
  change quatZBitsOk (4 * M + 12, (gcCoreFn (P, (iq1, (iq2, iq3)))).1) = true ∧
         quatZBitsOk (4 * M + 12, (gcCoreFn (P, (iq1, (iq2, iq3)))).2) = true
  simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hb.1.1, hb.1.2.1⟩, hb.1.2.2.1⟩, hb.1.2.2.2.1⟩, hb.1.2.2.2.2⟩,
         ⟨⟨⟨⟨hb.2.1, hb.2.2.1⟩, hb.2.2.2.1⟩, hb.2.2.2.2.1⟩, hb.2.2.2.2.2⟩⟩

private lemma zs2ScaleP_val (c : ℤ) (z : ZS2) :
    zs2Val (zs2ScaleP (c, z)) = (c : ℝ) * zs2Val z := by
  dsimp only [zs2ScaleP, zs2Val]; push_cast; ring

lemma gcCoreCap_eq (cap : List Bool) (j : ℕ) (q : QuatZ) (uPrev : List ℕ)
    (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
    (hu_lt : ∀ g ∈ uPrev, g < 6)
    (hu_cap : 2 * uPrev.length ≤ cap.length)
    (hj_cap : M_of_level j ≤ cap.length) :
    let hU := suToQuat_normSq (quatSU (quatZVal q) hqnorm * (seqUnitary (toSUList uPrev))⁻¹)
    let vw := gcCoreCap B₀ (cap, (j, (q, uPrev)))
    0 < vw.1.2 ∧ 0 < vw.2.2 ∧
    quatNormSq (quatZVal vw.1) = 1 ∧ quatNormSq (quatZVal vw.2) = 1 ∧
    quatZBitsOk (4 * M_of_level j + 12, vw.1) = true ∧
    quatZBitsOk (4 * M_of_level j + 12, vw.2) = true ∧
    (∃ (h1 : quatNormSq (quatZVal vw.1) = 1) (h2 : quatNormSq (quatZVal vw.2) = 1),
      (quatSU (quatZVal vw.1) h1, quatSU (quatZVal vw.2) h2) = gc j (quatSU (quatZVal q) hqnorm * (seqUnitary (toSUList uPrev))⁻¹)) := by
  set U := quatSU (quatZVal q) hqnorm
  set Un := seqUnitary (toSUList uPrev)
  set Δ := U * Un⁻¹
  set qΔ := suToQuat Δ
  set Mj := M_of_level j
  set Pj := 2 ^ Mj
  have hB0 : 14 ≤ B₀ := B0_ge14
  have hj_le_M : j ≤ Mj := by
    have hj_pow : j < 2 ^ j := Nat.lt_two_pow_self
    dsimp only [Mj, M_of_level]
    exact Nat.le_trans (hj_pow.le.trans (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ (by omega))
  have h2j_le_M : 2 ^ j ≤ Mj := by
    dsimp only [Mj, M_of_level]
    have h1 : 1 * 2 ^ j ≤ B₀ * (2 ^ j + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)
    omega
  have huS2_eq : seqQuatS2P uPrev = seqQuatS2 (uPrev.map toFin6) := seqQuatS2P_eq uPrev hu_lt
  set uS2 := seqQuatS2 (uPrev.map toFin6)
  have huS2_snd : uS2.2 = 2 * uPrev.length := by
    dsimp only [uS2]; rw [seqQuatS2_snd, List.length_map]
  have hdelta_eq : quatZMulS2InvCap (cap, (q, seqQuatS2P uPrev)) = quatZMulS2Inv q uS2 := by
    rw [huS2_eq]
    exact quatZMulS2InvCap_eq cap q uS2 (by omega)
  have hMj_eq : B₀ * (pow2Cap cap j + 1) = Mj := by
    rw [pow2Cap_eq (hj_le_M.trans hj_cap)]; rfl
  have hPj_eq : pow2Cap cap Mj = Pj := pow2Cap_eq hj_cap
  have hΔ_mat : quatMat qΔ = quatMat (quatMul (quatZVal q) (quatConj (quatS2Val uS2))) := by
    have hUn_mat : (Un : Matrix (Fin 2) (Fin 2) ℂ) = quatMat (quatS2Val uS2) := by
      dsimp only [Un, toSUList, uS2]
      have hmap : uPrev.map (fun g => gateSU (toFin6 g)) = (uPrev.map toFin6).map gateSU := by
        rw [List.map_map]; rfl
      rw [hmap]
      exact quatS2Val_seq (uPrev.map toFin6)
    have hUn_inv : ((Un⁻¹ : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) = quatMat (quatConj (quatS2Val uS2)) := by
      have hUn_su : Un = quatSU (quatS2Val uS2) (by dsimp only [uS2]; exact quatNormSq_seqQuatS2 _) := by
        ext r c; exact congrFun (congrFun hUn_mat r) c
      rw [hUn_su, quatSU_inv _ _ (by rw [quatNormSq_conj]; dsimp only [uS2]; exact quatNormSq_seqQuatS2 _)]
      rfl
    have hmul : Δ.1 = quatMat (quatZVal q) * quatMat (quatConj (quatS2Val uS2)) := by
      change (U.1 * (Un⁻¹ : SU 2).1) = _
      rw [hUn_inv]; rfl
    rw [suToQuat_mat Δ, hmul, ← quatMat_mul]
  have hqΔ_eq : qΔ = quatMul (quatZVal q) (quatConj (quatS2Val uS2)) := by
    have h00 := congrFun (congrFun hΔ_mat 0) 0
    have h01 := congrFun (congrFun hΔ_mat 0) 1
    simp only [quatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    have hw : qΔ.w = (quatMul (quatZVal q) (quatConj (quatS2Val uS2))).w := by
      have hr := congrArg Complex.re h00
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero] at hr
      linarith only [hr]
    have hz : qΔ.z = (quatMul (quatZVal q) (quatConj (quatS2Val uS2))).z := by
      have hi := congrArg Complex.im h00
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub,
        neg_inj] at hi
      exact hi
    have hy : qΔ.y = (quatMul (quatZVal q) (quatConj (quatS2Val uS2))).y := by
      have hr := congrArg Complex.re h01
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, sub_zero] at hr
      linarith only [hr]
    have hx : qΔ.x = (quatMul (quatZVal q) (quatConj (quatS2Val uS2))).x := by
      have hi := congrArg Complex.im h01
      simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im,
        neg_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
        add_zero, zero_sub, neg_inj] at hi
      exact hi
    exact Quat.ext hw hx hy hz
  have hdelta_val := quatZMulS2Inv_val q uS2
  rw [← hqΔ_eq] at hdelta_val
  set delta := quatZMulS2Inv q uS2
  have hdelta_pos : 0 < delta.2 := by
    dsimp only [delta, quatZMulS2Inv]
    exact Nat.mul_pos hqD (Nat.pow_pos (by decide))
  have hiq1_eq : floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.1.2), delta.2) = Int.floor ((Pj : ℝ) * qΔ.x) := by
    rw [floorZS2DivP_eq, floorZS2Div_eq_intFloor _ hdelta_pos]
    congr 1
    rw [zs2ScaleP_val, congrArg Quat.x hdelta_val]; push_cast; ring
  have hiq2_eq : floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.2.1), delta.2) = Int.floor ((Pj : ℝ) * qΔ.y) := by
    rw [floorZS2DivP_eq, floorZS2Div_eq_intFloor _ hdelta_pos]
    congr 1
    rw [zs2ScaleP_val, congrArg Quat.y hdelta_val]; push_cast; ring
  have hiq3_eq : floorZS2DivP (zs2ScaleP ((Pj : ℤ), delta.1.2.2), delta.2) = Int.floor ((Pj : ℝ) * qΔ.z) := by
    rw [floorZS2DivP_eq, floorZS2Div_eq_intFloor _ hdelta_pos]
    congr 1
    rw [zs2ScaleP_val, congrArg Quat.z hdelta_val]; push_cast; ring
  have hgcCoreP_eq : ∀ P iq1 iq2 iq3, gcCoreP (P, (iq1, (iq2, iq3))) = gcCore P iq1 iq2 iq3 :=
    fun _ _ _ _ => rfl
  have hvw_eq : gcCoreCap B₀ (cap, (j, (q, uPrev))) =
      gcCore Pj (Int.floor ((Pj : ℝ) * qΔ.x)) (Int.floor ((Pj : ℝ) * qΔ.y)) (Int.floor ((Pj : ℝ) * qΔ.z)) := by
    dsimp only [gcCoreCap]
    rw [hdelta_eq, hMj_eq, hPj_eq]
    dsimp only [delta] at hiq1_eq hiq2_eq hiq3_eq
    rw [hiq1_eq, hiq2_eq, hiq3_eq, hgcCoreP_eq]
  have hPj_pos : 0 < Pj := Nat.pow_pos (by decide)
  have hdenom := gcCore_denom_pos hPj_pos (Int.floor ((Pj : ℝ) * qΔ.x)) (Int.floor ((Pj : ℝ) * qΔ.y)) (Int.floor ((Pj : ℝ) * qΔ.z))
  have hnorm := gcCore_normSq hPj_pos (Int.floor ((Pj : ℝ) * qΔ.x)) (Int.floor ((Pj : ℝ) * qΔ.y)) (Int.floor ((Pj : ℝ) * qΔ.z))
  have hqΔ_norm : quatNormSq qΔ = 1 := suToQuat_normSq Δ
  have hcoord_le : |qΔ.x| ≤ 1 ∧ |qΔ.y| ≤ 1 ∧ |qΔ.z| ≤ 1 := by
    rw [quatNormSq] at hqΔ_norm
    have hx : qΔ.x ^ 2 ≤ 1 ^ 2 := by linarith only [hqΔ_norm, sq_nonneg qΔ.w, sq_nonneg qΔ.y, sq_nonneg qΔ.z]
    have hy : qΔ.y ^ 2 ≤ 1 ^ 2 := by linarith only [hqΔ_norm, sq_nonneg qΔ.w, sq_nonneg qΔ.x, sq_nonneg qΔ.z]
    have hz : qΔ.z ^ 2 ≤ 1 ^ 2 := by linarith only [hqΔ_norm, sq_nonneg qΔ.w, sq_nonneg qΔ.x, sq_nonneg qΔ.y]
    exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hx zero_le_one),
      abs_le.mpr (abs_le_of_sq_le_sq' hy zero_le_one),
      abs_le.mpr (abs_le_of_sq_le_sq' hz zero_le_one)⟩
  have hfloor_natAbs : ∀ t : ℝ, |t| ≤ 1 → (Int.floor ((Pj : ℝ) * t)).natAbs ≤ Pj := by
    intro t ht
    have hP0 : (0 : ℝ) ≤ Pj := Nat.cast_nonneg Pj
    have hlo : ((-(Pj : ℤ) : ℝ)) ≤ (Pj : ℝ) * t := by
      have h1 := (abs_le.mp ht).1
      calc ((-(Pj : ℤ) : ℝ)) = (Pj : ℝ) * (-1) := by push_cast; ring
        _ ≤ (Pj : ℝ) * t := mul_le_mul_of_nonneg_left h1 hP0
    have hhi : (Pj : ℝ) * t ≤ ((Pj : ℤ) : ℝ) := by
      have h2 := (abs_le.mp ht).2
      calc (Pj : ℝ) * t ≤ (Pj : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 hP0
        _ = ((Pj : ℤ) : ℝ) := by push_cast; ring
    have hfl_lo : -(Pj : ℤ) ≤ Int.floor ((Pj : ℝ) * t) := Int.le_floor.mpr (by push_cast; exact hlo)
    have hfl_hi : Int.floor ((Pj : ℝ) * t) ≤ (Pj : ℤ) := by
      have hle : ((Int.floor ((Pj : ℝ) * t) : ℤ) : ℝ) ≤ (Pj : ℝ) :=
        le_trans (Int.floor_le _) (by exact_mod_cast hhi)
      have hlt : ((Int.floor ((Pj : ℝ) * t) : ℤ) : ℝ) < ((Pj : ℤ) + 1 : ℤ) := by
        push_cast; linarith only [hle]
      have : Int.floor ((Pj : ℝ) * t) < (Pj : ℤ) + 1 := by exact_mod_cast hlt
      omega
    omega
  have hbits := gcCore_bits_bound Pj Mj rfl
    (Int.floor ((Pj : ℝ) * qΔ.x)) (Int.floor ((Pj : ℝ) * qΔ.y)) (Int.floor ((Pj : ℝ) * qΔ.z))
    ⟨hfloor_natAbs qΔ.x hcoord_le.1, hfloor_natAbs qΔ.y hcoord_le.2.1, hfloor_natAbs qΔ.z hcoord_le.2.2⟩
  rw [hvw_eq]
  refine ⟨hdenom.1, hdenom.2, hnorm.1, hnorm.2, hbits.1, hbits.2, hnorm.1, hnorm.2, ?_⟩
  rfl

def T_steps (j : ℕ) : ℕ := (5 * 3 ^ j - 3) / 2

lemma T_steps_zero : T_steps 0 = 1 := rfl

lemma T_steps_succ (j : ℕ) : T_steps (j + 1) = 1 + T_steps j + 1 + T_steps j + T_steps j + 1 := by
  dsimp [T_steps]
  have hmod3 : ∀ m : ℕ, 3 ^ m % 2 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hpow : 3 ≤ 5 * 3 ^ j := by
    have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
    omega
  have heven : ∃ m, 5 * 3 ^ j - 3 = 2 * m := by
    have hmod : (5 * 3 ^ j) % 2 = 1 := by have := hmod3 j; omega
    exact ⟨(5 * 3 ^ j - 3) / 2, by omega⟩
  rcases heven with ⟨m, hm⟩
  have h3 : 5 * 3 ^ (j + 1) - 3 = 2 * (3 * m + 3) := by
    rw [pow_succ']; omega
  rw [hm, h3]
  omega

lemma T_steps_le (n : ℕ) : T_steps n ≤ 3 * 5 ^ n := by
  dsimp [T_steps]
  have h1 : 3 ^ n ≤ 5 ^ n := Nat.pow_le_pow_left (by decide) n
  omega

private lemma workOk_cons_iff (cap lim : ℕ) (t : SKTask) (ts : List SKTask) :
    workOk ((cap, lim), t :: ts) = true ↔
      (t :: ts).length ≤ cap ∧ taskOk ((cap, lim), t) = true ∧
      (∀ x ∈ ts, taskOk ((cap, lim), x) = true) := by
  dsimp [workOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true']
  constructor
  · intro ⟨hl, hf⟩
    refine ⟨hl, ?_, ?_⟩
    · have := hf t List.mem_cons_self
      cases h : taskOk ((cap, lim), t) <;> simp_all
    · intro x hx
      have := hf x (List.mem_cons_of_mem _ hx)
      cases h : taskOk ((cap, lim), x) <;> simp_all
  · intro ⟨hl, ht, hts⟩
    refine ⟨hl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [ht]
    · simp [hts x hx]

private lemma valsOk_cons_iff (cap : ℕ) (w : List ℕ) (ws : List (List ℕ)) :
    valsOk (cap, w :: ws) = true ↔
      (w :: ws).length ≤ cap ∧ valItemOk (cap, w) = true ∧
      (∀ x ∈ ws, valItemOk (cap, x) = true) := by
  dsimp [valsOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true']
  constructor
  · intro ⟨hl, hf⟩
    refine ⟨hl, ?_, ?_⟩
    · have := hf w List.mem_cons_self
      cases h : valItemOk (cap, w) <;> simp_all
    · intro x hx
      have := hf x (List.mem_cons_of_mem _ hx)
      cases h : valItemOk (cap, x) <;> simp_all
  · intro ⟨hl, hw, hws⟩
    refine ⟨hl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hw]
    · simp [hws x hx]

private lemma valItemOk_iff (cap : ℕ) (w : List ℕ) :
    valItemOk (cap, w) = true ↔ w.length ≤ cap ∧ ∀ g ∈ w, g < 6 := by
  dsimp [valItemOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.not_eq_false]

private lemma list_split_steps (j : ℕ) (L : List Bool) (hL : L.length = T_steps (j + 1)) :
    ∃ (b0 b1 b2 : Bool) (L1 L2 L3 : List Bool),
      L1.length = T_steps j ∧ L2.length = T_steps j ∧ L3.length = T_steps j ∧
      L = b0 :: L1 ++ [b1] ++ L2 ++ L3 ++ [b2] := by
  have heq := T_steps_succ j
  have hm1 : 1 ≤ L.length := by omega
  cases L with
  | nil => simp at hm1
  | cons b0 R0 =>
      simp only [List.length_cons] at hL
      have hlen1 : T_steps j ≤ R0.length := by omega
      obtain ⟨L1, hL1_def⟩ : ∃ L1, L1 = R0.take (T_steps j) := ⟨_, rfl⟩
      obtain ⟨R1, hR1_def⟩ : ∃ R1, R1 = R0.drop (T_steps j) := ⟨_, rfl⟩
      have hR1 : R1.length = 1 + T_steps j + T_steps j + 1 := by
        rw [hR1_def, List.length_drop]; omega
      cases hR1c : R1 with
      | nil => simp [hR1c] at hR1
      | cons b1 R2 =>
          rw [hR1c] at hR1
          simp only [List.length_cons] at hR1
          have hlen2 : T_steps j ≤ R2.length := by omega
          obtain ⟨L2, hL2_def⟩ : ∃ L2, L2 = R2.take (T_steps j) := ⟨_, rfl⟩
          obtain ⟨R3, hR3_def⟩ : ∃ R3, R3 = R2.drop (T_steps j) := ⟨_, rfl⟩
          have hR3 : R3.length = T_steps j + 1 := by
            rw [hR3_def, List.length_drop]; omega
          have hlen3 : T_steps j ≤ R3.length := by omega
          obtain ⟨L3, hL3_def⟩ : ∃ L3, L3 = R3.take (T_steps j) := ⟨_, rfl⟩
          obtain ⟨R4, hR4_def⟩ : ∃ R4, R4 = R3.drop (T_steps j) := ⟨_, rfl⟩
          have hR4 : R4.length = 1 := by rw [hR4_def, List.length_drop]; omega
          cases hR4c : R4 with
          | nil => simp [hR4c] at hR4
          | cons b2 R5 =>
              rw [hR4c] at hR4
              simp only [List.length_cons] at hR4
              have hR5 : R5 = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hR5
              refine ⟨b0, b1, b2, L1, L2, L3, ?_, ?_, ?_, ?_⟩
              · rw [hL1_def]; exact List.length_take_of_le hlen1
              · rw [hL2_def]; exact List.length_take_of_le hlen2
              · rw [hL3_def]; exact List.length_take_of_le hlen3
              · have hA : R0 = L1 ++ (b1 :: R2) := by
                  rw [hL1_def, ← hR1c, hR1_def]; exact (List.take_append_drop (T_steps j) R0).symm
                have hC : R3 = L3 ++ [b2] := by
                  rw [hL3_def, ← hR4c, hR4_def]; exact (List.take_append_drop (T_steps j) R3).symm
                have hB : R2 = L2 ++ (L3 ++ [b2]) := by
                  rw [← hC, hL2_def, hR3_def]; exact (List.take_append_drop (T_steps j) R2).symm
                rw [hB] at hA
                rw [hA]
                simp [List.append_assoc]

private lemma taskOk_mk {L B k d : ℕ} {q : QuatZP} (hk : k ≤ 2) (hd : d ≤ L)
    (hq : quatZBitsOk (B, q) = true) : taskOk ((L, B), (k, (d, q))) = true := by
  dsimp [taskOk]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hk, hd⟩, hq⟩

private lemma workOk_mk {L B : ℕ} {w : List SKTask} (hl : w.length ≤ L)
    (ht : ∀ t ∈ w, taskOk ((L, B), t) = true) : workOk ((L, B), w) = true := by
  dsimp [workOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true']
  exact ⟨hl, fun t htw => by simp [ht t htw]⟩

private lemma valsOk_mk {L : ℕ} {v : List (List ℕ)} (hl : v.length ≤ L)
    (hv : ∀ x ∈ v, valItemOk (L, x) = true) : valsOk (L, v) = true := by
  dsimp [valsOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true']
  exact ⟨hl, fun x hxv => by simp [hv x hxv]⟩

private lemma stateOk_mk {cap : List Bool} {w : List SKTask} {v : List (List ℕ)}
    (hw : workOk ((cap.length, 10 * cap.length + 1000), w) = true)
    (hv : valsOk (cap.length, v) = true) : stateOk (cap, (w, v)) = true := by
  dsimp [stateOk]; rw [Bool.and_eq_true]; exact ⟨hw, hv⟩

private lemma quatZBitsOk_oneP {B : ℕ} (hB : 1 ≤ B) : quatZBitsOk (B, quatZOneP) = true := by
  have h0 : (0 : ℤ).natAbs.bits.length ≤ B := by
    have : (0 : ℕ).bits.length = 0 := rfl; rw [Int.natAbs_zero, this]; exact Nat.zero_le _
  have h1_nat : (1 : ℕ).bits.length ≤ B := by
    have : (1 : ℕ).bits.length = 1 := rfl; rw [this]; exact hB
  have h1 : (1 : ℤ).natAbs.bits.length ≤ B := by rw [Int.natAbs_one]; exact h1_nat
  simp only [quatZBitsOk, quatZOneP, Bool.and_eq_true]
  exact ⟨⟨⟨⟨decide_eq_true h1, decide_eq_true h0⟩, decide_eq_true h0⟩, decide_eq_true h0⟩, decide_eq_true h1_nat⟩

lemma sk_sim_step (cap : List Bool) (n_max : ℕ)
    (hn_cap : n_max ≤ cap.length)
    (h5n_cap : 5 ^ n_max * l₀ ≤ cap.length)
    (hl0_cap : 2 * l₀ ≤ cap.length)
    (hMj_cap : M_of_level n_max ≤ cap.length)
    (hbits_cap : 4 * M_of_level n_max + 12 ≤ 10 * cap.length + 1000) :
    ∀ j : ℕ, j ≤ n_max →
      ∀ (L : List Bool) (q : QuatZP) (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
        (hqbits : quatZBitsOk (10 * cap.length + 1000, q) = true)
        (rest : List SKTask) (vals0 : List (List ℕ)),
        L.length = T_steps j →
        rest.length + (2 * j + 1) ≤ cap.length →
        vals0.length + (2 * j + 1) ≤ cap.length →
        (∀ t ∈ rest, taskOk ((cap.length, 10 * cap.length + 1000), t) = true) →
        (∀ w ∈ vals0, valItemOk (cap.length, w) = true) →
        ∃ (ws : List ℕ),
          L.foldl (skStep pow2S0 B₀ qNetP) (cap, ((0, (j, q)) :: rest, vals0)) = (cap, (rest, ws :: vals0)) ∧
          ws.length ≤ 5 ^ j * l₀ ∧
          (∀ g ∈ ws, g < 6) ∧
          toSUList ws = solovayKitaev basic gc j (quatSU (quatZVal q) hqnorm) := by
  intro j
  induction j with
  | zero =>
      intro hj L q hqD hqnorm hqbits rest vals0 hLlen hrest_len hvals_len hrest_ok hvals_ok
      rw [T_steps_zero] at hLlen
      cases L with
      | nil => simp at hLlen
      | cons b L' =>
          have hL' : L' = [] := List.eq_nil_of_length_eq_zero (by simpa using hLlen)
          subst hL'
          have hst_ok : stateOk (cap, ((0, (0, q)) :: rest, vals0)) = true :=
            stateOk_mk
              (workOk_mk (by simp; omega) fun t ht => by
                rcases List.mem_cons.mp ht with rfl | ht
                · exact taskOk_mk (by decide) (Nat.zero_le _) hqbits
                · exact hrest_ok t ht)
              (valsOk_mk (by omega) hvals_ok)
          obtain ⟨hw_len, hw_lt6, hw_su⟩ := basicQP_spec cap hl0_cap q hqD hqnorm
          set ws := basicQP pow2S0 qNetP (cap, q)
          have hn_eq : skRawStep pow2S0 B₀ qNetP (cap, ((0, (0, q)) :: rest, vals0)) =
              (cap, (rest, ws :: vals0)) := rfl
          have hl0_cap' : l₀ ≤ cap.length :=
            le_trans (Nat.le_mul_of_pos_left l₀ (Nat.pow_pos (by decide))) h5n_cap
          have hnxt_ok : stateOk (cap, (rest, ws :: vals0)) = true :=
            stateOk_mk (workOk_mk (by omega) hrest_ok)
              (valsOk_mk (by simp; omega) fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact (valItemOk_iff cap.length ws).mpr ⟨hw_len.trans hl0_cap', hw_lt6⟩
                · exact hvals_ok w hw)
          refine ⟨ws, ?_, by simpa using hw_len, hw_lt6, hw_su⟩
          simp only [List.foldl_cons, List.foldl_nil, skStep, hst_ok, ↓reduceIte,
            List.isEmpty_cons, Bool.false_eq_true, hn_eq, hnxt_ok]
  | succ j ih =>
      intro hj L q hqD hqnorm hqbits rest vals0 hLlen hrest_len hvals_len hrest_ok hvals_ok
      have hj_le : j ≤ n_max := by omega
      obtain ⟨b0, b1, b2, L1, L2, L3, hL1, hL2, hL3, rfl⟩ := list_split_steps j L hLlen
      have htask1 : taskOk ((cap.length, 10 * cap.length + 1000), (1, (j, q))) = true :=
        taskOk_mk (by decide) (by omega) hqbits
      have htask0 : taskOk ((cap.length, 10 * cap.length + 1000), (0, (j, q))) = true :=
        taskOk_mk (by decide) (by omega) hqbits
      have hst0_ok : stateOk (cap, ((0, (j + 1, q)) :: rest, vals0)) = true :=
        stateOk_mk
          (workOk_mk (by simp; omega) fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact taskOk_mk (by decide) (by omega) hqbits
            · exact hrest_ok t ht)
          (valsOk_mk (by omega) hvals_ok)
      have hn0_eq : skRawStep pow2S0 B₀ qNetP (cap, ((0, (j + 1, q)) :: rest, vals0)) =
          (cap, ((0, (j, q)) :: (1, (j, q)) :: rest, vals0)) := rfl
      have hrest1_ok : ∀ t ∈ (1, (j, q)) :: rest, taskOk ((cap.length, 10 * cap.length + 1000), t) = true := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact htask1
        · exact hrest_ok t ht
      have hst1_ok : stateOk (cap, ((0, (j, q)) :: (1, (j, q)) :: rest, vals0)) = true :=
        stateOk_mk
          (workOk_mk (by simp; omega) fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact htask0
            · exact hrest1_ok t ht)
          (valsOk_mk (by omega) hvals_ok)
      have hstep0 : skStep pow2S0 B₀ qNetP (cap, ((0, (j + 1, q)) :: rest, vals0)) b0 =
          (cap, ((0, (j, q)) :: (1, (j, q)) :: rest, vals0)) := by
        simp only [skStep, hst0_ok, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, hn0_eq, hst1_ok]
      obtain ⟨un, hun_fold, hun_len, hun_lt6, hun_su⟩ :=
        ih hj_le L1 q hqD hqnorm hqbits ((1, (j, q)) :: rest) vals0 hL1
          (by simp; omega) (by omega) hrest1_ok hvals_ok
      have h5j_le : 5 ^ j * l₀ ≤ cap.length :=
        le_trans (Nat.mul_le_mul_right l₀ (Nat.pow_le_pow_right (by decide) hj_le)) h5n_cap
      have hun_item_ok : valItemOk (cap.length, un) = true :=
        (valItemOk_iff cap.length un).mpr ⟨hun_len.trans h5j_le, hun_lt6⟩
      have hun_cap : 2 * un.length ≤ cap.length := by
        by_cases hj0 : j = 0
        · subst hj0; simp at hun_len; omega
        · have hp5 : 5 ^ j ≤ 5 ^ (n_max - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have h5n_eq : 5 ^ n_max = 5 * 5 ^ (n_max - 1) := by
            conv_lhs => rw [show n_max = (n_max - 1) + 1 by omega, pow_succ']
          have : 5 ^ j * l₀ ≤ 5 ^ (n_max - 1) * l₀ := Nat.mul_le_mul_right l₀ hp5
          have h3 : 5 * (5 ^ (n_max - 1) * l₀) = 5 ^ n_max * l₀ := by rw [h5n_eq]; ring
          omega
      have hM_le : M_of_level j ≤ M_of_level n_max := by
        dsimp [M_of_level]
        exact Nat.mul_le_mul_left B₀ (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hj_le) 1)
      have hMj_le : M_of_level j ≤ cap.length := hM_le.trans hMj_cap
      have h4Mj_le : 4 * M_of_level j + 12 ≤ 10 * cap.length + 1000 := by omega
      obtain ⟨hV_pos, hW_pos, hV_norm, hW_norm, hV_bits, hW_bits, hV_su_norm, hW_su_norm, hvw_gc⟩ :=
        gcCoreCap_eq cap j q un hqD hqnorm hun_lt6 hun_cap hMj_le
      set vw := gcCoreCap B₀ (cap, (j, (q, un)))
      have hbits_mono : ∀ {a b : ℕ} {z : QuatZP}, a ≤ b → quatZBitsOk (a, z) = true → quatZBitsOk (b, z) = true := by
        intro a b z hab hz
        simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
        omega
      have hV_bits' : quatZBitsOk (10 * cap.length + 1000, vw.1) = true := hbits_mono h4Mj_le hV_bits
      have hW_bits' : quatZBitsOk (10 * cap.length + 1000, vw.2) = true := hbits_mono h4Mj_le hW_bits
      have hQ1_bits : quatZBitsOk (10 * cap.length + 1000, quatZOneP) = true :=
        quatZBitsOk_oneP (by omega)
      have htask2 : taskOk ((cap.length, 10 * cap.length + 1000), (2, (0, quatZOneP))) = true :=
        taskOk_mk (by decide) (Nat.zero_le _) hQ1_bits
      have htaskW : taskOk ((cap.length, 10 * cap.length + 1000), (0, (j, vw.2))) = true :=
        taskOk_mk (by decide) (by omega) hW_bits'
      have htaskV : taskOk ((cap.length, 10 * cap.length + 1000), (0, (j, vw.1))) = true :=
        taskOk_mk (by decide) (by omega) hV_bits'
      have hvals_un_ok : ∀ w ∈ un :: vals0, valItemOk (cap.length, w) = true := by
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact hun_item_ok
        · exact hvals_ok w hw
      have hst2_ok : stateOk (cap, ((1, (j, q)) :: rest, un :: vals0)) = true :=
        stateOk_mk (workOk_mk (by simp; omega) hrest1_ok) (valsOk_mk (by simp; omega) hvals_un_ok)
      have hn1_eq : skRawStep pow2S0 B₀ qNetP (cap, ((1, (j, q)) :: rest, un :: vals0)) =
          (cap, ((0, (j, vw.1)) :: (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest, un :: vals0)) := rfl
      have hrest3_ok : ∀ t ∈ (2, (0, quatZOneP)) :: rest,
          taskOk ((cap.length, 10 * cap.length + 1000), t) = true := by
        intro t ht; rcases List.mem_cons.mp ht with rfl | ht
        · exact htask2
        · exact hrest_ok t ht
      have hrest2_ok : ∀ t ∈ (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest,
          taskOk ((cap.length, 10 * cap.length + 1000), t) = true := by
        intro t ht; rcases List.mem_cons.mp ht with rfl | ht
        · exact htaskW
        · exact hrest3_ok t ht
      have hst3_ok : stateOk (cap, ((0, (j, vw.1)) :: (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest, un :: vals0)) = true :=
        stateOk_mk
          (workOk_mk (by simp; omega) fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact htaskV
            · exact hrest2_ok t ht)
          (valsOk_mk (by simp; omega) hvals_un_ok)
      have hstep1 : skStep pow2S0 B₀ qNetP (cap, ((1, (j, q)) :: rest, un :: vals0)) b1 =
          (cap, ((0, (j, vw.1)) :: (0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest, un :: vals0)) := by
        simp only [skStep, hst2_ok, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, hn1_eq, hst3_ok]
      obtain ⟨vn, hvn_fold, hvn_len, hvn_lt6, hvn_su⟩ :=
        ih hj_le L2 vw.1 hV_pos hV_norm hV_bits' ((0, (j, vw.2)) :: (2, (0, quatZOneP)) :: rest) (un :: vals0) hL2
          (by simp; omega) (by simp; omega) hrest2_ok hvals_un_ok
      have hvn_item_ok : valItemOk (cap.length, vn) = true :=
        (valItemOk_iff cap.length vn).mpr ⟨hvn_len.trans h5j_le, hvn_lt6⟩
      have hvals_vn_ok : ∀ w ∈ vn :: un :: vals0, valItemOk (cap.length, w) = true := by
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact hvn_item_ok
        · exact hvals_un_ok w hw
      obtain ⟨wn, hwn_fold, hwn_len, hwn_lt6, hwn_su⟩ :=
        ih hj_le L3 vw.2 hW_pos hW_norm hW_bits' ((2, (0, quatZOneP)) :: rest) (vn :: un :: vals0) hL3
          (by simp; omega) (by simp; omega) hrest3_ok hvals_vn_ok
      have hwn_item_ok : valItemOk (cap.length, wn) = true :=
        (valItemOk_iff cap.length wn).mpr ⟨hwn_len.trans h5j_le, hwn_lt6⟩
      have hvals_wn_ok : ∀ w ∈ wn :: vn :: un :: vals0, valItemOk (cap.length, w) = true := by
        intro w hw; rcases List.mem_cons.mp hw with rfl | hw
        · exact hwn_item_ok
        · exact hvals_vn_ok w hw
      have hst4_ok : stateOk (cap, ((2, (0, quatZOneP)) :: rest, wn :: vn :: un :: vals0)) = true :=
        stateOk_mk (workOk_mk (by simp; omega) hrest3_ok) (valsOk_mk (by simp; omega) hvals_wn_ok)
      set comb := vn ++ wn ++ invSeqP vn ++ invSeqP wn ++ un
      have hcomb_len : comb.length ≤ 5 ^ (j + 1) * l₀ := by
        dsimp [comb]
        simp only [List.length_append, invSeqP_length]
        rw [pow_succ', mul_assoc]
        omega
      have hcomb_lt6 : ∀ g ∈ comb, g < 6 := by
        intro g hg
        dsimp [comb] at hg
        simp only [List.mem_append] at hg
        rcases hg with (((hg | hg) | hg) | hg) | hg
        · exact hvn_lt6 g hg
        · exact hwn_lt6 g hg
        · exact invSeqP_lt6 vn hvn_lt6 g hg
        · exact invSeqP_lt6 wn hwn_lt6 g hg
        · exact hun_lt6 g hg
      have h5j1_le : 5 ^ (j + 1) * l₀ ≤ cap.length :=
        le_trans (Nat.mul_le_mul_right l₀ (Nat.pow_le_pow_right (by decide) hj)) h5n_cap
      have hcomb_item_ok : valItemOk (cap.length, comb) = true :=
        (valItemOk_iff cap.length comb).mpr ⟨hcomb_len.trans h5j1_le, hcomb_lt6⟩
      have hn2_eq : skRawStep pow2S0 B₀ qNetP (cap, ((2, (0, quatZOneP)) :: rest, wn :: vn :: un :: vals0)) =
          (cap, (rest, comb :: vals0)) := rfl
      have hst5_ok : stateOk (cap, (rest, comb :: vals0)) = true :=
        stateOk_mk (workOk_mk (by omega) hrest_ok)
          (valsOk_mk (by simp; omega) fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hcomb_item_ok
            · exact hvals_ok w hw)
      have hstep2 : skStep pow2S0 B₀ qNetP (cap, ((2, (0, quatZOneP)) :: rest, wn :: vn :: un :: vals0)) b2 =
          (cap, (rest, comb :: vals0)) := by
        simp only [skStep, hst4_ok, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, hn2_eq, hst5_ok]
      have hfold_eq : (b0 :: L1 ++ [b1] ++ L2 ++ L3 ++ [b2]).foldl (skStep pow2S0 B₀ qNetP)
          (cap, ((0, (j + 1, q)) :: rest, vals0)) = (cap, (rest, comb :: vals0)) := by
        rw [show b0 :: L1 ++ [b1] ++ L2 ++ L3 ++ [b2] = b0 :: (L1 ++ (b1 :: (L2 ++ (L3 ++ [b2])))) by
          simp [List.append_assoc]]
        rw [List.foldl_cons, hstep0, List.foldl_append, hun_fold, List.foldl_cons, hstep1,
          List.foldl_append, hvn_fold, List.foldl_append, hwn_fold, List.foldl_cons, List.foldl_nil, hstep2]
      have hcomb_su : toSUList comb = solovayKitaev basic gc (j + 1) (quatSU (quatZVal q) hqnorm) := by
        dsimp [solovayKitaev]
        have hvn_eq' : toSUList vn = solovayKitaev basic gc j (quatSU (quatZVal vw.1) hV_su_norm) := hvn_su
        have hwn_eq' : toSUList wn = solovayKitaev basic gc j (quatSU (quatZVal vw.2) hW_su_norm) := hwn_su
        have hU_eq : seqUnitary (toSUList un) = seqUnitary (solovayKitaev basic gc j (quatSU (quatZVal q) hqnorm)) := by
          rw [hun_su]
        have hV_eq : quatSU (quatZVal vw.1) hV_su_norm = (gc j (quatSU (quatZVal q) hqnorm * (seqUnitary (toSUList un))⁻¹)).1 := by
          exact congrArg Prod.fst hvw_gc
        have hW_eq : quatSU (quatZVal vw.2) hW_su_norm = (gc j (quatSU (quatZVal q) hqnorm * (seqUnitary (toSUList un))⁻¹)).2 := by
          exact congrArg Prod.snd hvw_gc
        dsimp [comb, toSUList]
        simp only [List.map_append]
        rw [show (invSeqP vn).map (fun g => gateSU (toFin6 g)) = invSeq (toSUList vn) from invSeqP_toSUList vn hvn_lt6]
        rw [show (invSeqP wn).map (fun g => gateSU (toFin6 g)) = invSeq (toSUList wn) from invSeqP_toSUList wn hwn_lt6]
        change toSUList vn ++ toSUList wn ++ invSeq (toSUList vn) ++ invSeq (toSUList wn) ++ toSUList un = _
        rw [hun_su, hvn_eq', hwn_eq', hV_eq, hW_eq, hun_su]
      exact ⟨comb, hfold_eq, hcomb_len, hcomb_lt6, hcomb_su⟩

private lemma cap_margin_bounds (M_lvl n b0 l0 capLen pow5 pow2 : ℕ)
    (hM4_pos : 1 ≤ M_lvl ^ 4)
    (hcap : M_lvl ^ 4 * (20 * b0 + 20 * l0 + 1000) ≤ capLen)
    (hn_le : n ≤ 5 * M_lvl ^ 4)
    (h5n : pow5 ≤ 5 * M_lvl ^ 4)
    (h2n : pow2 ≤ 5 * M_lvl ^ 4) :
    n ≤ capLen ∧
    pow5 * l0 ≤ capLen ∧
    b0 * (pow2 + 1) ≤ capLen ∧
    4 * (b0 * (pow2 + 1)) + 12 ≤ 10 * capLen + 1000 ∧
    3 * pow5 ≤ capLen ∧
    2 * n + 1 ≤ capLen := by
  set M4 := M_lvl ^ 4
  have h1 : n ≤ capLen := by
    have h5 : 5 ≤ 20 * b0 + 20 * l0 + 1000 := by omega
    exact hn_le.trans ((Nat.mul_comm 5 M4).trans_le ((Nat.mul_le_mul_left M4 h5).trans hcap))
  have h2 : pow5 * l0 ≤ capLen := by
    calc pow5 * l0 ≤ (5 * M4) * l0 := Nat.mul_le_mul_right l0 h5n
      _ = M4 * (5 * l0) := by ring
      _ ≤ M4 * (20 * b0 + 20 * l0 + 1000) := Nat.mul_le_mul_left M4 (by omega)
      _ ≤ capLen := hcap
  have h3 : b0 * (pow2 + 1) ≤ capLen := by
    calc b0 * (pow2 + 1) ≤ b0 * (5 * M4 + 1) := Nat.mul_le_mul_left b0 (by omega)
      _ ≤ b0 * (6 * M4) := Nat.mul_le_mul_left b0 (by omega)
      _ = M4 * (6 * b0) := by ring
      _ ≤ M4 * (20 * b0 + 20 * l0 + 1000) := Nat.mul_le_mul_left M4 (by omega)
      _ ≤ capLen := hcap
  have h4 : 4 * (b0 * (pow2 + 1)) + 12 ≤ 10 * capLen + 1000 := by
    calc 4 * (b0 * (pow2 + 1)) + 12 ≤ 4 * capLen + 12 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 h3) 12
      _ ≤ 10 * capLen + 1000 := by omega
  have h5 : 3 * pow5 ≤ capLen := by
    calc 3 * pow5 ≤ 15 * M4 := by omega
      _ = M4 * 15 := by ring
      _ ≤ M4 * (20 * b0 + 20 * l0 + 1000) := Nat.mul_le_mul_left M4 (by omega)
      _ ≤ capLen := hcap
  have h6 : 2 * n + 1 ≤ capLen := by
    calc 2 * n + 1 ≤ 10 * M4 + 1 := by omega
      _ ≤ 11 * M4 := by omega
      _ = M4 * 11 := by ring
      _ ≤ M4 * (20 * b0 + 20 * l0 + 1000) := Nat.mul_le_mul_left M4 (by omega)
      _ ≤ capLen := hcap
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma skCompileOne_spec (cap : List Bool) (k : ℕ) (q : QuatZP)
    (hcap_ge : (k + 8 + C₀) ^ 4 * (20 * B₀ + 20 * l₀ + 1000) ≤ cap.length)
    (h2l0_cap : 2 * l₀ ≤ cap.length)
    (hqD : 0 < q.2) (hqnorm : quatNormSq (quatZVal q) = 1)
    (hqbits : quatZBitsOk (10 * cap.length + 1000, q) = true) :
    let n := n_of_k (k + 4)
    let ws := skCompileOne pow2S0 B₀ qNetP cap n q
    ws.length ≤ 5 ^ n * l₀ ∧
    (∀ g ∈ ws, g < 6) ∧
    opDist (quatSU (quatZVal q) hqnorm) (seqUnitary (toSUList ws)) < (1 / 2 : ℝ) ^ (k + 8) := by
  set M_lvl := k + 8 + C₀
  set n := n_of_k (k + 4)
  have hspec := n_of_k_spec (k + 4)
  dsimp only at hspec
  rw [show k + 4 + 4 + C₀ = M_lvl by omega] at hspec
  obtain ⟨_, h5n, h2n, heps⟩ := hspec
  have hM_ge8 : 8 ≤ M_lvl := Nat.le_trans (Nat.le_add_left 8 k) (Nat.le_add_right (k + 8) C₀)
  have hM4_pos : 1 ≤ M_lvl ^ 4 := Nat.one_le_pow 4 M_lvl (Nat.lt_of_lt_of_le (by decide) hM_ge8)
  have hn_le : n ≤ 5 * M_lvl ^ 4 := Nat.le_trans Nat.lt_two_pow_self.le h2n
  obtain ⟨hn_cap, h5n_cap, hMj_cap, hbits_cap, h35_cap, h2n_cap⟩ :=
    cap_margin_bounds M_lvl n B₀ l₀ cap.length (5 ^ n) (2 ^ n) hM4_pos hcap_ge hn_le h5n h2n
  have hT_cap : T_steps n ≤ cap.length := (T_steps_le n).trans h35_cap
  have hcap_split : cap = cap.take (T_steps n) ++ cap.drop (T_steps n) :=
    (List.take_append_drop (T_steps n) cap).symm
  have htake_len : (cap.take (T_steps n)).length = T_steps n := List.length_take_of_le hT_cap
  obtain ⟨ws, hfold_take, hws_len, hws_lt6, hws_su⟩ :=
    sk_sim_step cap n hn_cap h5n_cap h2l0_cap hMj_cap hbits_cap n le_rfl
      (cap.take (T_steps n)) q hqD hqnorm hqbits [] [] htake_len
      (by simp [h2n_cap]) (by simp [h2n_cap])
      (fun _ h => by simp at h) (fun _ h => by simp at h)
  have hfixed : ∀ (L : List Bool) (st : SKState), st.2.1 = [] →
      L.foldl (skStep pow2S0 B₀ qNetP) st = st := by
    intro L
    induction L with
    | nil => intro st _; rfl
    | cons b L ih =>
        intro st hst
        simp only [List.foldl_cons]
        have hs : skStep pow2S0 B₀ qNetP st b = st := by
          dsimp [skStep]
          rw [show st.2.1.isEmpty = true by simp [hst]]
          split_ifs <;> first | rfl | simp at *
        rw [hs]; exact ih st hst
  have hfold_full : cap.foldl (skStep pow2S0 B₀ qNetP) (cap, ([(0, (n, q))], [])) = (cap, ([], [ws])) := by
    have hrew : cap.foldl (skStep pow2S0 B₀ qNetP) (cap, ([(0, (n, q))], [])) =
        (cap.take (T_steps n) ++ cap.drop (T_steps n)).foldl (skStep pow2S0 B₀ qNetP) (cap, ([(0, (n, q))], [])) :=
      congrArg (fun l => l.foldl (skStep pow2S0 B₀ qNetP) (cap, ([(0, (n, q))], []))) hcap_split
    rw [hrew, List.foldl_append, hfold_take]
    exact hfixed (cap.drop (T_steps n)) (cap, ([], [ws])) rfl
  have hws_eq : skCompileOne pow2S0 B₀ qNetP cap n q = ws := by
    dsimp [skCompileOne]; rw [hfold_full]; rfl
  dsimp only
  rw [hws_eq]
  refine ⟨hws_len, hws_lt6, ?_⟩
  rw [hws_su]
  have hrec := (rec_inv_spec G isInstructionSet_G.1 ε₀SK l₀ eps0_pos eps0_le_epsS basic gc basic_spec gc_spec
    n (quatSU (quatZVal q) hqnorm)).2.2
  exact hrec.trans heps


private lemma toFin2_conjTranspose (M : Matrix (Qubits 1) (Qubits 1) ℂ) :
    toFin2 (Mᴴ) = (toFin2 M)ᴴ := by
  ext i j; rfl

private lemma quatZBitsOk_mono {L1 L2 : ℕ} (hL : L1 ≤ L2) (q : QuatZP)
    (hq : quatZBitsOk (L1, q) = true) : quatZBitsOk (L2, q) = true := by
  simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
  exact ⟨⟨⟨⟨hq.1.1.1.1.trans hL, hq.1.1.1.2.trans hL⟩, hq.1.1.2.trans hL⟩, hq.1.2.trans hL⟩, hq.2.trans hL⟩

private lemma cap_bits_ge_ten_B_gen (k c0 b0 l0 capLen : ℕ)
    (hcap_ge : (k + 8 + c0) ^ 4 * (20 * b0 + 20 * l0 + 1000) ≤ capLen) :
    10 * (4 * k + 102) + 41 ≤ 10 * capLen + 1000 := by
  have hM_ge8 : 8 ≤ k + 8 + c0 := by omega
  have hM4_ge_512M : 512 * (k + 8 + c0) ≤ (k + 8 + c0) ^ 4 := by
    have hM3 : 512 ≤ (k + 8 + c0) ^ 3 := by
      have : 8 ^ 3 ≤ (k + 8 + c0) ^ 3 := Nat.pow_le_pow_left hM_ge8 3
      omega
    calc 512 * (k + 8 + c0) ≤ (k + 8 + c0) ^ 3 * (k + 8 + c0) := Nat.mul_le_mul_right _ hM3
      _ = (k + 8 + c0) ^ 4 := by ring
  have hcap_ge_big : 512000 * (k + 8 + c0) ≤ capLen := by
    have h1 : (k + 8 + c0) ^ 4 * 1000 ≤ (k + 8 + c0) ^ 4 * (20 * b0 + 20 * l0 + 1000) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left 1000 _)
    have h2 : 512000 * (k + 8 + c0) = (512 * (k + 8 + c0)) * 1000 := by ring
    have h3 : (512 * (k + 8 + c0)) * 1000 ≤ (k + 8 + c0) ^ 4 * 1000 := Nat.mul_le_mul_right 1000 hM4_ge_512M
    exact (Nat.le_of_eq h2).trans (h3.trans (h1.trans hcap_ge))
  omega

private lemma toFin2_eq_submatrix (U : Matrix (Qubits 1) (Qubits 1) ℂ) :
    toFin2 U = U.submatrix (fun (r : Fin 2) (_ : Fin 1) => r == 1) (fun (c : Fin 2) (_ : Fin 1) => c == 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma approxToSu2PairP_spec (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (k : ℕ) (a : Qubits 1 → Qubits 1 → ℤ × ℤ)
    (ha_err : ∀ i j, ‖U i j - dyadicC (4 * k + 102) (a i j)‖ ≤ (1 / 2 : ℝ) ^ (4 * k + 102)) :
    let B := 4 * k + 102
    let a00 := a (fun _ => false) (fun _ => false)
    let a01 := a (fun _ => false) (fun _ => true)
    let a10 := a (fun _ => true) (fun _ => false)
    let a11 := a (fun _ => true) (fun _ => true)
    let ap : U2ApproxP := ((a00, a01), (a10, a11))
    let s := encU2Approx a00 a01 a10 a11
    let cap := makeCap4 B₀ C₀ l₀ s
    let qp := approxToSu2PairP ap
    0 < qp.1.2 ∧ 0 < qp.2.2 ∧
    quatNormSq (quatZVal qp.1) = 1 ∧ quatNormSq (quatZVal qp.2) = 1 ∧
    quatZBitsOk (10 * cap.length + 1000, qp.1) = true ∧
    quatZBitsOk (10 * cap.length + 1000, qp.2) = true ∧
    (∃ (h2 : quatNormSq (quatZVal qp.2) = 1),
      ∀ i j : Fin 2, ‖(((quatMat (quatZVal qp.1)) 0 0) • quatMat (quatZVal qp.2) - toFin2 U) i j‖ <
        (1 / 2 : ℝ) ^ (k + 12)) := by
  dsimp only
  have hrec := u2_approx_recovery U hU k a ha_err
  dsimp only at hrec
  obtain ⟨_, _, _, _, _, hcap_ge, _, _, _⟩ := hrec
  have hspec := GL2QFT_SK_Sec3.approxToSu2PairP_thm_spec.2.2 U hU k a ha_err
  dsimp only at hspec
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hspec
  set ap0 : U2ApproxP := ((a (fun _ => false) (fun _ => false), a (fun _ => false) (fun _ => true)),
    (a (fun _ => true) (fun _ => false), a (fun _ => true) (fun _ => true)))
  have hb1 : quatZBitsOk (10 * (4 * k + 102) + 41, (approxToSu2PairP ap0).1) = true := by
    simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨h5.1, h5.2.1⟩, h5.2.2.1⟩, h5.2.2.2.1⟩, h5.2.2.2.2⟩
  have hb2 : quatZBitsOk (10 * (4 * k + 102) + 41, (approxToSu2PairP ap0).2) = true := by
    simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨h6.1, h6.2.1⟩, h6.2.2.1⟩, h6.2.2.2.1⟩, h6.2.2.2.2⟩
  have hL := cap_bits_ge_ten_B_gen k C₀ B₀ l₀ _ hcap_ge
  refine ⟨h1, h2, h3, h4, quatZBitsOk_mono hL _ hb1, quatZBitsOk_mono hL _ hb2, h4, ?_⟩
  intro i j
  rw [toFin2_eq_submatrix]
  exact h7 i j

lemma approxToSu2PairP_phase_offdiag (ap : U2ApproxP) :
    (quatMat (quatZVal (approxToSu2PairP ap).1)) 1 0 = 0 := by
  obtain ⟨h1, h2⟩ := GL2QFT_SK_Sec3.approxToSu2PairP_thm_spec.2.1 ap
  change (approxToSu2PairP ap).1.1.1.2 = 0 at h1
  change (approxToSu2PairP ap).1.1.2.1 = 0 at h2
  change (((((approxToSu2PairP ap).1.1.2.1 : ℝ) / ((approxToSu2PairP ap).1.2 : ℝ) : ℝ) : ℂ) -
    ((((approxToSu2PairP ap).1.1.1.2 : ℝ) / ((approxToSu2PairP ap).1.2 : ℝ) : ℝ) : ℂ) * Complex.I) = 0
  rw [h1, h2]
  simp

/-! ### 4.4 PolyTimeComputable Compiler, 2-Qubit Tensor Implements, Length Bound & Main Theorem -/

section Sec44
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

lemma polyTimeComputable_of_poly {fn : Str → Str} (h : OAI.MetricKMedian.Binary.Automatic.Poly fn) :
    PolyTimeComputable fn := by
  refine QuantumMaxCutEnergy.tm2_of_polyprogram ?_
  exact (BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram

def lift0 : Instr 1 → Instr 2
  | .h _ => .h 0
  | .s _ => .s 0
  | .t _ => .t 0
  | .x _ => .x 0
  | .cnot i j h => absurd (Subsingleton.elim i j) h

def lift1 : Instr 1 → Instr 2
  | .h _ => .h 1
  | .s _ => .s 1
  | .t _ => .t 1
  | .x _ => .x 1
  | .cnot i j h => absurd (Subsingleton.elim i j) h

def wordToCirc (ws : List ℕ) : List (Instr 1) :=
  ws.reverse.flatMap (fun g => gateWord (toFin6 g))

private lemma gateWord_tags_len (i : Fin 6) : (gateWord i).length = (gateWordTags i.val).length := by
  fin_cases i <;> rfl

private lemma gateWord_len_le (i : Fin 6) : (gateWord i).length ≤ 10 := by
  fin_cases i <;> decide

private lemma gateWord_enc_0 (i : Fin 6) :
    ((gateWord i).map (fun x => encInstr (lift0 x))).flatten =
      (gateWordTags i.val).flatMap (tagWireEnc 0) := by
  fin_cases i <;> decide

private lemma gateWord_enc_1 (i : Fin 6) :
    ((gateWord i).map (fun x => encInstr (lift1 x))).flatten =
      (gateWordTags i.val).flatMap (tagWireEnc 1) := by
  fin_cases i <;> decide

lemma wordToCirc_len_le (ws : List ℕ) : (wordToCirc ws).length ≤ 10 * ws.length := by
  have h : ∀ l : List ℕ, (l.flatMap (fun g => gateWord (toFin6 g))).length ≤ 10 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hg := gateWord_len_le (toFin6 g)
        omega
  simpa [wordToCirc] using h ws.reverse

private lemma flatMap_tags_len (l : List ℕ) (hl : ∀ g ∈ l, g < 6) :
    (l.flatMap (fun g => gateWord (toFin6 g))).length = (l.flatMap gateWordTags).length := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
      have hg : g < 6 := hl g (by simp)
      have hgs : ∀ x ∈ gs, x < 6 := fun x hx => hl x (by simp [hx])
      simp only [List.flatMap_cons, List.length_append, ih hgs]
      congr 1
      simpa [toFin6_val hg] using gateWord_tags_len (toFin6 g)

private lemma flatMap_enc_0 (l : List ℕ) (hl : ∀ g ∈ l, g < 6) :
    ((l.flatMap (fun g => gateWord (toFin6 g))).map (fun x => encInstr (lift0 x))).flatten =
      (l.flatMap gateWordTags).flatMap (tagWireEnc 0) := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
      have hg : g < 6 := hl g (by simp)
      have hgs : ∀ x ∈ gs, x < 6 := fun x hx => hl x (by simp [hx])
      simp only [List.flatMap_cons, List.map_append, List.flatten_append, List.flatMap_append, ih hgs]
      congr 1
      simpa [toFin6_val hg] using gateWord_enc_0 (toFin6 g)

private lemma flatMap_enc_1 (l : List ℕ) (hl : ∀ g ∈ l, g < 6) :
    ((l.flatMap (fun g => gateWord (toFin6 g))).map (fun x => encInstr (lift1 x))).flatten =
      (l.flatMap gateWordTags).flatMap (tagWireEnc 1) := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
      have hg : g < 6 := hl g (by simp)
      have hgs : ∀ x ∈ gs, x < 6 := fun x hx => hl x (by simp [hx])
      simp only [List.flatMap_cons, List.map_append, List.flatten_append, List.flatMap_append, ih hgs]
      congr 1
      simpa [toFin6_val hg] using gateWord_enc_1 (toFin6 g)

lemma circEncode_eq_encLayer (ws0 ws1 : List ℕ)
    (h0 : ∀ g ∈ ws0, g < 6) (h1 : ∀ g ∈ ws1, g < 6) :
    circEncode ws0 ws1 =
      encNat 2 ++ encLayer ((wordToCirc ws0).map lift0 ++ (wordToCirc ws1).map lift1) := by
  have hl0 := flatMap_tags_len ws0.reverse (fun g hg => h0 g (List.mem_reverse.mp hg))
  have hl1 := flatMap_tags_len ws1.reverse (fun g hg => h1 g (List.mem_reverse.mp hg))
  have he0 := flatMap_enc_0 ws0.reverse (fun g hg => h0 g (List.mem_reverse.mp hg))
  have he1 := flatMap_enc_1 ws1.reverse (fun g hg => h1 g (List.mem_reverse.mp hg))
  have hlenU :
      ((ws0.reverse.flatMap gateWordTags).map (fun _ => true) ++
        ((ws1.reverse.flatMap gateWordTags).map (fun _ => true) ++ [false])) =
      encNat ((wordToCirc ws0).length + (wordToCirc ws1).length) := by
    dsimp [wordToCirc]
    rw [hl0, hl1, List.map_const', List.map_const', encNat, ← List.append_assoc, ← List.replicate_add]
  have hflat :
      (((wordToCirc ws0).map lift0 ++ (wordToCirc ws1).map lift1).map encInstr).flatten =
        (ws0.reverse.flatMap gateWordTags).flatMap (tagWireEnc 0) ++
        (ws1.reverse.flatMap gateWordTags).flatMap (tagWireEnc 1) := by
    rw [List.map_append, List.map_map, List.map_map, List.flatten_append]
    exact congrArg₂ (· ++ ·) he0 he1
  have h_lhs : circEncode ws0 ws1 =
      [true, true, false] ++
        (((ws0.reverse.flatMap gateWordTags).map (fun _ => true) ++
          ((ws1.reverse.flatMap gateWordTags).map (fun _ => true) ++ [false])) ++
        ((ws0.reverse.flatMap gateWordTags).flatMap (tagWireEnc 0) ++
          (ws1.reverse.flatMap gateWordTags).flatMap (tagWireEnc 1))) := by
    dsimp [circEncode]; simp only [List.append_assoc]
  have h2 : ([true, true, false] : List Bool) = encNat 2 := rfl
  rw [h_lhs, hlenU, h2]
  dsimp [encLayer, encStr]
  rw [List.length_map, List.length_append, List.length_map, List.length_map, hflat]

def q2Equiv : Qubits 2 ≃ Qubits 1 × Qubits 1 where
  toFun w := (fun _ => w 0, fun _ => w 1)
  invFun p i := if i = 0 then p.1 0 else p.2 0
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv p := by ext i <;> fin_cases i <;> rfl

private lemma q1_eta (x : Qubits 1) : (fun _ : Fin 1 => q1Equiv x) = x := by
  ext i; fin_cases i; rfl

def wireTensor (U0 U1 : Matrix (Qubits 1) (Qubits 1) ℂ) : Matrix (Qubits 2) (Qubits 2) ℂ :=
  Matrix.of fun y z => U0 (fun _ => y 0) (fun _ => z 0) * U1 (fun _ => y 1) (fun _ => z 1)

lemma wireTensor_one : wireTensor 1 1 = 1 := by
  ext y z
  simp only [wireTensor, Matrix.of_apply, Matrix.one_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    have hne : (fun _ : Fin 1 => y 0) ≠ (fun _ => z 0) ∨ (fun _ : Fin 1 => y 1) ≠ (fun _ => z 1) := by
      by_contra h
      push Not at h
      apply hyz; ext i; fin_cases i
      · exact congrFun h.1 0
      · exact congrFun h.2 0
    rcases hne with h | h <;> simp [h]

lemma wireTensor_mul (A0 B0 A1 B1 : Matrix (Qubits 1) (Qubits 1) ℂ) :
    wireTensor (A0 * B0) (A1 * B1) = wireTensor A0 A1 * wireTensor B0 B1 := by
  ext y z
  simp only [wireTensor, Matrix.of_apply, Matrix.mul_apply]
  symm
  calc ∑ w : Qubits 2, (A0 (fun _ => y 0) (fun _ => w 0) * A1 (fun _ => y 1) (fun _ => w 1)) *
        (B0 (fun _ => w 0) (fun _ => z 0) * B1 (fun _ => w 1) (fun _ => z 1))
      = ∑ p : Qubits 1 × Qubits 1,
          (A0 (fun _ => y 0) (fun _ => q2Equiv.symm p 0) * A1 (fun _ => y 1) (fun _ => q2Equiv.symm p 1)) *
          (B0 (fun _ => q2Equiv.symm p 0) (fun _ => z 0) * B1 (fun _ => q2Equiv.symm p 1) (fun _ => z 1)) :=
        (Fintype.sum_equiv q2Equiv.symm _ _ (fun _ => rfl)).symm
    _ = ∑ w0 : Qubits 1, ∑ w1 : Qubits 1,
          (A0 (fun _ => y 0) w0 * B0 w0 (fun _ => z 0)) * (A1 (fun _ => y 1) w1 * B1 w1 (fun _ => z 1)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun w1 _ => ?_
        have hw0 : (fun _ : Fin 1 => q2Equiv.symm (w0, w1) 0) = w0 := by
          ext i; fin_cases i; rfl
        have hw1 : (fun _ : Fin 1 => q2Equiv.symm (w0, w1) 1) = w1 := by
          ext i; fin_cases i; rfl
        rw [hw0, hw1]; ring
    _ = (∑ w0 : Qubits 1, A0 (fun _ => y 0) w0 * B0 w0 (fun _ => z 0)) *
        (∑ w1 : Qubits 1, A1 (fun _ => y 1) w1 * B1 w1 (fun _ => z 1)) :=
        (Finset.sum_mul_sum _ _ _ _).symm

lemma circUnitary_append {n : ℕ} (c1 c2 : List (Instr n)) :
    circUnitary (c1 ++ c2) = circUnitary c2 * circUnitary c1 := by
  simp [circUnitary, Circuit.unitary, List.reverse_append, List.prod_append]

private lemma embedOp_wire1_0 (M : Matrix (Qubits 1) (Qubits 1) ℂ) (i : Fin 1) :
    embedOp M (wire1 (0 : Fin 2)) = wireTensor (embedOp M (wire1 i)) 1 := by
  ext y z
  simp only [embedOp, wireTensor, Matrix.of_apply, Matrix.one_apply]
  have hr2 : (∀ a : Fin 2, a ∉ Set.range (wire1 (0 : Fin 2)) → y a = z a) ↔ y 1 = z 1 := by
    constructor
    · intro h; exact h 1 (fun ⟨b, hb⟩ => by fin_cases b; exact absurd hb (by decide))
    · intro hyz a ha; fin_cases a
      · exfalso; exact ha ⟨0, rfl⟩
      · exact hyz
  have hr1 : ∀ a : Fin 1, a ∉ Set.range (wire1 i) → (fun _ : Fin 1 => y 0) a = (fun _ => z 0) a :=
    fun a ha => absurd ⟨0, Subsingleton.elim _ _⟩ ha
  have heq1 : (fun _ : Fin 1 => y 1) = (fun _ : Fin 1 => z 1) ↔ y 1 = z 1 :=
    ⟨fun h => congrFun h 0, fun h => by funext _; exact h⟩
  have hcy : (y ∘ wire1 (0 : Fin 2)) = (fun _ : Fin 1 => y 0) ∘ wire1 i := rfl
  have hcz : (z ∘ wire1 (0 : Fin 2)) = (fun _ : Fin 1 => z 0) ∘ wire1 i := rfl
  by_cases hy1 : y 1 = z 1
  · rw [if_pos (hr2.mpr hy1), if_pos hr1, if_pos (heq1.mpr hy1), hcy, hcz, mul_one]
  · rw [if_neg (fun h => hy1 (hr2.mp h)), if_neg (fun h => hy1 (heq1.mp h)), mul_zero]

private lemma embedOp_wire1_1 (M : Matrix (Qubits 1) (Qubits 1) ℂ) (i : Fin 1) :
    embedOp M (wire1 (1 : Fin 2)) = wireTensor 1 (embedOp M (wire1 i)) := by
  ext y z
  simp only [embedOp, wireTensor, Matrix.of_apply, Matrix.one_apply]
  have hr2 : (∀ a : Fin 2, a ∉ Set.range (wire1 (1 : Fin 2)) → y a = z a) ↔ y 0 = z 0 := by
    constructor
    · intro h; exact h 0 (fun ⟨b, hb⟩ => by fin_cases b; exact absurd hb (by decide))
    · intro hyz a ha; fin_cases a
      · exact hyz
      · exfalso; exact ha ⟨0, rfl⟩
  have hr1 : ∀ a : Fin 1, a ∉ Set.range (wire1 i) → (fun _ : Fin 1 => y 1) a = (fun _ => z 1) a :=
    fun a ha => absurd ⟨0, Subsingleton.elim _ _⟩ ha
  have heq0 : (fun _ : Fin 1 => y 0) = (fun _ : Fin 1 => z 0) ↔ y 0 = z 0 :=
    ⟨fun h => congrFun h 0, fun h => by funext _; exact h⟩
  have hcy : (y ∘ wire1 (1 : Fin 2)) = (fun _ : Fin 1 => y 1) ∘ wire1 i := rfl
  have hcz : (z ∘ wire1 (1 : Fin 2)) = (fun _ : Fin 1 => z 1) ∘ wire1 i := rfl
  by_cases hy0 : y 0 = z 0
  · rw [if_pos (hr2.mpr hy0), if_pos hr1, if_pos (heq0.mpr hy0), hcy, hcz, one_mul]
  · rw [if_neg (fun h => hy0 (hr2.mp h)), if_neg (fun h => hy0 (heq0.mp h)), zero_mul]

private lemma circUnitary_singleton_lift0 (g : Instr 1) :
    circUnitary [lift0 g] = wireTensor (circUnitary [g]) 1 := by
  cases g with
  | h i =>
      change embedOp (Gate.ofMatrix1 hadamard).mat (wire1 0) * 1 =
        wireTensor (embedOp (Gate.ofMatrix1 hadamard).mat (wire1 i) * 1) 1
      rw [Matrix.mul_one, Matrix.mul_one]; exact embedOp_wire1_0 _ i
  | s i =>
      change embedOp (Gate.ofMatrix1 phaseS).mat (wire1 0) * 1 =
        wireTensor (embedOp (Gate.ofMatrix1 phaseS).mat (wire1 i) * 1) 1
      rw [Matrix.mul_one, Matrix.mul_one]; exact embedOp_wire1_0 _ i
  | t i =>
      change embedOp (Gate.ofMatrix1 gateT).mat (wire1 0) * 1 =
        wireTensor (embedOp (Gate.ofMatrix1 gateT).mat (wire1 i) * 1) 1
      rw [Matrix.mul_one, Matrix.mul_one]; exact embedOp_wire1_0 _ i
  | x i =>
      change embedOp (Gate.ofMatrix1 pauliX).mat (wire1 0) * 1 =
        wireTensor (embedOp (Gate.ofMatrix1 pauliX).mat (wire1 i) * 1) 1
      rw [Matrix.mul_one, Matrix.mul_one]; exact embedOp_wire1_0 _ i
  | cnot i j h => exact absurd (Subsingleton.elim i j) h

private lemma circUnitary_singleton_lift1 (g : Instr 1) :
    circUnitary [lift1 g] = wireTensor 1 (circUnitary [g]) := by
  cases g with
  | h i =>
      change embedOp (Gate.ofMatrix1 hadamard).mat (wire1 1) * 1 =
        wireTensor 1 (embedOp (Gate.ofMatrix1 hadamard).mat (wire1 i) * 1)
      rw [Matrix.mul_one, Matrix.mul_one]; exact embedOp_wire1_1 _ i
  | s i =>
      change embedOp (Gate.ofMatrix1 phaseS).mat (wire1 1) * 1 =
        wireTensor 1 (embedOp (Gate.ofMatrix1 phaseS).mat (wire1 i) * 1)
      rw [Matrix.mul_one, Matrix.mul_one]; exact embedOp_wire1_1 _ i
  | t i =>
      change embedOp (Gate.ofMatrix1 gateT).mat (wire1 1) * 1 =
        wireTensor 1 (embedOp (Gate.ofMatrix1 gateT).mat (wire1 i) * 1)
      rw [Matrix.mul_one, Matrix.mul_one]; exact embedOp_wire1_1 _ i
  | x i =>
      change embedOp (Gate.ofMatrix1 pauliX).mat (wire1 1) * 1 =
        wireTensor 1 (embedOp (Gate.ofMatrix1 pauliX).mat (wire1 i) * 1)
      rw [Matrix.mul_one, Matrix.mul_one]; exact embedOp_wire1_1 _ i
  | cnot i j h => exact absurd (Subsingleton.elim i j) h

lemma circUnitary_lift0_eq (cs : List (Instr 1)) :
    circUnitary (cs.map lift0) = wireTensor (circUnitary cs) 1 := by
  induction cs with
  | nil => simp [circUnitary, Circuit.unitary, wireTensor_one]
  | cons g gs ih =>
      rw [List.map_cons, show lift0 g :: gs.map lift0 = [lift0 g] ++ gs.map lift0 from rfl,
        circUnitary_append, ih, circUnitary_singleton_lift0, ← wireTensor_mul, Matrix.mul_one,
        ← circUnitary_cons1]

lemma circUnitary_lift1_eq (cs : List (Instr 1)) :
    circUnitary (cs.map lift1) = wireTensor 1 (circUnitary cs) := by
  induction cs with
  | nil => simp [circUnitary, Circuit.unitary, wireTensor_one]
  | cons g gs ih =>
      rw [List.map_cons, show lift1 g :: gs.map lift1 = [lift1 g] ++ gs.map lift1 from rfl,
        circUnitary_append, ih, circUnitary_singleton_lift1, ← wireTensor_mul, Matrix.mul_one,
        ← circUnitary_cons1]

lemma circUnitary_tensor (cs0 cs1 : List (Instr 1)) :
    circUnitary (cs0.map lift0 ++ cs1.map lift1) = wireTensor (circUnitary cs0) (circUnitary cs1) := by
  rw [circUnitary_append, circUnitary_lift0_eq, circUnitary_lift1_eq, ← wireTensor_mul,
    Matrix.one_mul, Matrix.mul_one]

lemma seqUnitary_toSUList_eq (ws : List ℕ) :
    toFin2 (circUnitary (wordToCirc ws)) = (seqUnitary (toSUList ws)).1 := by
  induction ws with
  | nil => simp [wordToCirc, toFin2_circUnitary_nil, toSUList, seqUnitary]
  | cons g gs ih =>
      have hw : wordToCirc (g :: gs) = wordToCirc gs ++ gateWord (toFin6 g) := by
        simp [wordToCirc, List.reverse_cons]
      rw [hw, circUnitary_append, toFin2_mul, gateWord_mat, ih]
      simp [toSUList, seqUnitary, gateSU, quatSU]

private lemma mem_unitaryGroup_of_toFin2 {A : Matrix (Qubits 1) (Qubits 1) ℂ}
    (hA : toFin2 A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    A ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hmul : toFin2 (A * Aᴴ) = toFin2 (1 : Matrix (Qubits 1) (Qubits 1) ℂ) := by
    rw [toFin2_mul, toFin2_conjTranspose, toFin2_one]
    exact Matrix.mem_unitaryGroup_iff.mp hA
  ext y z
  have h := congrFun (congrFun hmul (fqEquiv.symm y)) (fqEquiv.symm z)
  simp only [toFin2, Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_symm_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Matrix.one_apply] using h

private lemma entry_norm_le_specNorm (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖A i j‖ ≤ specNorm A := by
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun k => if k = j then (1 : ℂ) else 0)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      simp only [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases j <;> simp
    rw [← Real.sqrt_sq (norm_nonneg v), hsq, Real.sqrt_one]
  have hAv_i : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A v) i = A i j := by
    change (A.mulVec (WithLp.ofLp v)) i = A i j
    simp [v, Matrix.mulVec, dotProduct]
  calc ‖A i j‖ = ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A v) i‖ := by rw [hAv_i]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A v‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = specNorm A := by rw [hv_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM]; rfl

private lemma act_norm_le_two_entry (E : Matrix (Qubits 1) (Qubits 1) ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hE : ∀ i j, ‖E i j‖ ≤ η) (ψ : EuclideanSpace ℂ (Qubits 1)) :
    ‖act E ψ‖ ≤ 2 * η * ‖ψ‖ := by
  set x0 : ℂ := ψ (fun _ => false)
  set x1 : ℂ := ψ (fun _ => true)
  have hψ_sq : ‖ψ‖ ^ 2 = ‖x0‖ ^ 2 + ‖x1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_equiv q1Equiv (fun b : Qubits 1 => ‖ψ b‖ ^ 2)
      (fun b : Bool => ‖ψ (fun _ => b)‖ ^ 2) (fun b => by rw [q1_eta b])]
    rw [Fintype.sum_bool, add_comm]
  have hcoord : ∀ i : Qubits 1, ‖(act E ψ) i‖ ≤ η * (‖x0‖ + ‖x1‖) := by
    intro i
    have heq : (act E ψ) i = E i (fun _ => false) * x0 + E i (fun _ => true) * x1 := by
      change (E.mulVec (WithLp.ofLp ψ)) i = _
      rw [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_equiv q1Equiv (fun j : Qubits 1 => E i j * ψ j)
        (fun b : Bool => E i (fun _ => b) * ψ (fun _ => b)) (fun j => by rw [q1_eta j])]
      rw [Fintype.sum_bool, add_comm]
    rw [heq]
    calc ‖E i (fun _ => false) * x0 + E i (fun _ => true) * x1‖
        ≤ ‖E i (fun _ => false) * x0‖ + ‖E i (fun _ => true) * x1‖ := norm_add_le _ _
      _ = ‖E i (fun _ => false)‖ * ‖x0‖ + ‖E i (fun _ => true)‖ * ‖x1‖ := by rw [norm_mul, norm_mul]
      _ ≤ η * ‖x0‖ + η * ‖x1‖ := add_le_add
          (mul_le_mul_of_nonneg_right (hE _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hE _ _) (norm_nonneg _))
      _ = η * (‖x0‖ + ‖x1‖) := by ring
  have hcoord_sq : ∀ i : Qubits 1, ‖(act E ψ) i‖ ^ 2 ≤ 2 * η ^ 2 * ‖ψ‖ ^ 2 := by
    intro i
    have hc1 := hcoord i
    have h2 : ‖(act E ψ) i‖ ^ 2 ≤ (η * (‖x0‖ + ‖x1‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc1 2
    have hcs : (‖x0‖ + ‖x1‖) ^ 2 ≤ 2 * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x0‖ - ‖x1‖)]
    have hmul : η ^ 2 * (‖x0‖ + ‖x1‖) ^ 2 ≤ η ^ 2 * (2 * ‖ψ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hcs.trans_eq (by rw [← hψ_sq])) (sq_nonneg η)
    linarith [h2, hmul, show (η * (‖x0‖ + ‖x1‖)) ^ 2 = η ^ 2 * (‖x0‖ + ‖x1‖) ^ 2 by ring,
      show η ^ 2 * (2 * ‖ψ‖ ^ 2) = 2 * η ^ 2 * ‖ψ‖ ^ 2 by ring]
  have hact_sq : ‖act E ψ‖ ^ 2 ≤ (2 * η * ‖ψ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_equiv q1Equiv (fun i : Qubits 1 => ‖(act E ψ) i‖ ^ 2)
      (fun b : Bool => ‖(act E ψ) (fun _ => b)‖ ^ 2) (fun i => by rw [q1_eta i])]
    rw [Fintype.sum_bool]
    have h0 := hcoord_sq (fun _ => true)
    have h1 := hcoord_sq (fun _ => false)
    linarith [show 2 * η ^ 2 * ‖ψ‖ ^ 2 + 2 * η ^ 2 * ‖ψ‖ ^ 2 = (2 * η * ‖ψ‖) ^ 2 by ring]
  exact le_of_sq_le_sq hact_sq (by positivity)

private lemma padTo2_eq_iff (x : Qubits 1) (y : Qubits 2) :
    padTo 2 x = y ↔ y 1 = false ∧ x = fun _ => y 0 := by
  constructor
  · intro h; subst h
    refine ⟨rfl, ?_⟩
    ext i; fin_cases i; rfl
  · rintro ⟨hy1, hx⟩
    ext i; fin_cases i
    · simp [padTo, hx]
    · simp [padTo, hy1]

private lemma embedVec_padTo2_eq (φ : EuclideanSpace ℂ (Qubits 1)) (y : Qubits 2) :
    embedVec (padTo 2) φ y = if y 1 = false then φ (fun _ => y 0) else 0 := by
  simp only [embedVec, WithLp.ofLp_toLp]
  by_cases hy1 : y 1 = false
  · rw [if_pos hy1]
    have huniq : (∑ x : Qubits 1, if padTo 2 x = y then φ x else 0) =
        ∑ x : Qubits 1, if x = (fun _ => y 0) then φ x else 0 :=
      Finset.sum_congr rfl fun x _ => by simp [padTo2_eq_iff, hy1]
    rw [huniq]
    simp
  · rw [if_neg hy1]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg (fun h => hy1 ((padTo2_eq_iff x y).mp h).1)]

private lemma act_wireTensor_padTo2 (V0 V1 : Matrix (Qubits 1) (Qubits 1) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits 1)) (y : Qubits 2) :
    (act (wireTensor V0 V1) (embedVec (padTo 2) ψ)) y =
      V1 (fun _ => y 1) (fun _ => false) * (act V0 ψ) (fun _ => y 0) := by
  change (∑ z : Qubits 2, wireTensor V0 V1 y z * embedVec (padTo 2) ψ z) = _
  calc ∑ z : Qubits 2, wireTensor V0 V1 y z * embedVec (padTo 2) ψ z
      = ∑ p : Qubits 1 × Qubits 1,
          wireTensor V0 V1 y (q2Equiv.symm p) * embedVec (padTo 2) ψ (q2Equiv.symm p) :=
        (Fintype.sum_equiv q2Equiv.symm _ _ (fun _ => rfl)).symm
    _ = ∑ z0 : Qubits 1, ∑ z1 : Qubits 1,
          wireTensor V0 V1 y (q2Equiv.symm (z0, z1)) * embedVec (padTo 2) ψ (q2Equiv.symm (z0, z1)) :=
        Fintype.sum_prod_type _
    _ = V1 (fun _ => y 1) (fun _ => false) * (act V0 ψ) (fun _ => y 0) := by
        have hterm : ∀ z0 z1 : Qubits 1,
            wireTensor V0 V1 y (q2Equiv.symm (z0, z1)) * embedVec (padTo 2) ψ (q2Equiv.symm (z0, z1)) =
            if z1 = (fun _ => false) then
              V1 (fun _ => y 1) (fun _ => false) * (V0 (fun _ => y 0) z0 * ψ z0)
            else 0 := by
          intro z0 z1
          have hz0 : (fun _ : Fin 1 => q2Equiv.symm (z0, z1) 0) = z0 := by ext i; fin_cases i; rfl
          have hz1 : (fun _ : Fin 1 => q2Equiv.symm (z0, z1) 1) = z1 := by ext i; fin_cases i; rfl
          have hq1_false : q2Equiv.symm (z0, z1) 1 = false ↔ z1 = (fun _ => false) := by
            constructor
            · intro h; ext i; fin_cases i; exact h
            · intro h; exact congrFun h 0
          simp only [embedVec_padTo2_eq, hq1_false]
          dsimp [wireTensor]
          rw [hz0, hz1]
          split_ifs with h
          · subst h; ring
          · simp
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (Finset.mul_sum Finset.univ (fun z0 => V0 (fun _ => y 0) z0 * ψ.ofLp z0)
          (V1 (fun _ => y 1) (fun _ => false))).symm

private lemma wireTensor_implements_bound (V0 V1 U_target : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hV0_unit : V0 ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (v0 v1 wC : ℂ) (hv0 : v0 = V1 (fun _ => false) (fun _ => false))
    (hv1 : v1 = V1 (fun _ => true) (fun _ => false)) (hwC_norm : ‖wC‖ ≤ 1)
    (U0 : Matrix (Qubits 1) (Qubits 1) ℂ) (k : ℕ)
    (hw_diff : ‖v0 - wC‖ ≤ (1 / 2 : ℝ) ^ (k + 8))
    (hv1_norm : ‖v1‖ ≤ (1 / 2 : ℝ) ^ (k + 8))
    (hV0_U0 : ∀ i j : Qubits 1, ‖(V0 - U0) i j‖ ≤ (1 / 2 : ℝ) ^ (k + 8))
    (hU0_Ut : ∀ i j : Qubits 1, ‖(wC • U0 - U_target) i j‖ ≤ (1 / 2 : ℝ) ^ (k + 12)) :
    Implements (wireTensor V0 V1) (fun x => padTo 2 x) (fun y => padTo 2 y) U_target ((1 / 2 : ℝ) ^ k) := by
  intro ψ
  set ε : ℝ := (1 / 2 : ℝ) ^ (k + 8)
  have hε_nonneg : 0 ≤ ε := pow_nonneg (by norm_num) _
  have hnorm_V0 : ‖act V0 ψ‖ = ‖ψ‖ := act_norm_of_mem_unitaryGroup hV0_unit ψ
  have hmain_err : ‖v0 • act V0 ψ - act U_target ψ‖ ≤ 4 * ε * ‖ψ‖ := by
    have hsplit : v0 • act V0 ψ - act U_target ψ =
        (v0 - wC) • act V0 ψ + wC • act (V0 - U0) ψ + act (wC • U0 - U_target) ψ := by
      apply PiLp.ext
      intro i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change v0 * (∑ x, V0 i x * ψ x) - ∑ x, U_target i x * ψ x =
        (v0 - wC) * (∑ x, V0 i x * ψ x) + wC * (∑ x, (V0 i x - U0 i x) * ψ x) +
          ∑ x, (wC * U0 i x - U_target i x) * ψ x
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h1 : ‖(v0 - wC) • act V0 ψ‖ ≤ ε * ‖ψ‖ := by
      rw [norm_smul, hnorm_V0]
      exact mul_le_mul_of_nonneg_right hw_diff (norm_nonneg _)
    have h2 : ‖wC • act (V0 - U0) ψ‖ ≤ 2 * ε * ‖ψ‖ := by
      rw [norm_smul]
      have hact2 := act_norm_le_two_entry (V0 - U0) ε hε_nonneg hV0_U0 ψ
      calc ‖wC‖ * ‖act (V0 - U0) ψ‖ ≤ 1 * (2 * ε * ‖ψ‖) :=
            mul_le_mul hwC_norm hact2 (norm_nonneg _) (by norm_num)
        _ = 2 * ε * ‖ψ‖ := one_mul _
    have h3 : ‖act (wC • U0 - U_target) ψ‖ ≤ ε * ‖ψ‖ := by
      have hact3 := act_norm_le_two_entry (wC • U0 - U_target) ((1 / 2 : ℝ) ^ (k + 12)) (pow_nonneg (by norm_num) _) hU0_Ut ψ
      have hk12 : 2 * ((1 / 2 : ℝ) ^ (k + 12)) ≤ ε := by
        dsimp only [ε]
        rw [show k + 12 = (k + 8) + 4 by omega, pow_add]
        calc 2 * ((1 / 2 : ℝ) ^ (k + 8) * (1 / 2 : ℝ) ^ 4)
            = (2 / 16 : ℝ) * (1 / 2 : ℝ) ^ (k + 8) := by norm_num; ring
          _ ≤ 1 * (1 / 2 : ℝ) ^ (k + 8) := mul_le_mul_of_nonneg_right (by norm_num) hε_nonneg
          _ = (1 / 2 : ℝ) ^ (k + 8) := one_mul _
      exact hact3.trans (mul_le_mul_of_nonneg_right hk12 (norm_nonneg _))
    rw [hsplit]
    calc ‖(v0 - wC) • act V0 ψ + wC • act (V0 - U0) ψ + act (wC • U0 - U_target) ψ‖
        ≤ ‖(v0 - wC) • act V0 ψ + wC • act (V0 - U0) ψ‖ + ‖act (wC • U0 - U_target) ψ‖ :=
          norm_add_le _ _
      _ ≤ (‖(v0 - wC) • act V0 ψ‖ + ‖wC • act (V0 - U0) ψ‖) + ‖act (wC • U0 - U_target) ψ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (ε * ‖ψ‖ + 2 * ε * ‖ψ‖) + ε * ‖ψ‖ := add_le_add (add_le_add h1 h2) h3
      _ = 4 * ε * ‖ψ‖ := by ring
  have hv1_err : ‖v1 • act V0 ψ‖ ≤ ε * ‖ψ‖ := by
    rw [norm_smul, hnorm_V0]
    exact mul_le_mul_of_nonneg_right hv1_norm (norm_nonneg _)
  set Δ : EuclideanSpace ℂ (Qubits 2) :=
    act (wireTensor V0 V1) (embedVec (padTo 2) ψ) -
      embedVec (padTo 2) (WithLp.toLp 2 (U_target.mulVec (WithLp.ofLp ψ)))
  have hΔ_sq : ‖Δ‖ ^ 2 = ‖v0 • act V0 ψ - act U_target ψ‖ ^ 2 + ‖v1 • act V0 ψ‖ ^ 2 := by
    have hΔ_false : ∀ y0 : Qubits 1,
        Δ (q2Equiv.symm (y0, fun _ => false)) = (v0 • act V0 ψ - act U_target ψ) y0 := by
      intro y0
      have h0 : (fun _ : Fin 1 => q2Equiv.symm (y0, fun _ : Fin 1 => false) 0) = y0 := by
        ext i; fin_cases i; rfl
      have h1 : (fun _ : Fin 1 => q2Equiv.symm (y0, fun _ : Fin 1 => false) 1) = (fun _ => false) := by
        ext i; fin_cases i; rfl
      have hy1 : q2Equiv.symm (y0, fun _ : Fin 1 => false) 1 = false := rfl
      have hsub : Δ (q2Equiv.symm (y0, fun _ : Fin 1 => false)) =
          (act (wireTensor V0 V1) (embedVec (padTo 2) ψ)) (q2Equiv.symm (y0, fun _ : Fin 1 => false)) -
            (embedVec (padTo 2) (WithLp.toLp 2 (U_target.mulVec (WithLp.ofLp ψ)))) (q2Equiv.symm (y0, fun _ : Fin 1 => false)) := rfl
      rw [hsub, act_wireTensor_padTo2, embedVec_padTo2_eq, if_pos hy1, h0, h1, ← hv0]
      rfl
    have hΔ_true : ∀ y0 : Qubits 1,
        Δ (q2Equiv.symm (y0, fun _ => true)) = (v1 • act V0 ψ) y0 := by
      intro y0
      have h0 : (fun _ : Fin 1 => q2Equiv.symm (y0, fun _ : Fin 1 => true) 0) = y0 := by
        ext i; fin_cases i; rfl
      have h1 : (fun _ : Fin 1 => q2Equiv.symm (y0, fun _ : Fin 1 => true) 1) = (fun _ => true) := by
        ext i; fin_cases i; rfl
      have hy1 : q2Equiv.symm (y0, fun _ : Fin 1 => true) 1 ≠ false := by simp [q2Equiv]
      have hsub : Δ (q2Equiv.symm (y0, fun _ => true)) =
          (act (wireTensor V0 V1) (embedVec (padTo 2) ψ)) (q2Equiv.symm (y0, fun _ : Fin 1 => true)) -
            (embedVec (padTo 2) (WithLp.toLp 2 (U_target.mulVec (WithLp.ofLp ψ)))) (q2Equiv.symm (y0, fun _ : Fin 1 => true)) := rfl
      rw [hsub, act_wireTensor_padTo2, embedVec_padTo2_eq, if_neg hy1, sub_zero, h0, h1, ← hv1]
      rfl
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ y : Qubits 2, ‖Δ y‖ ^ 2
        = ∑ p : Qubits 1 × Qubits 1, ‖Δ (q2Equiv.symm p)‖ ^ 2 :=
          (Fintype.sum_equiv q2Equiv.symm _ _ (fun _ => rfl)).symm
      _ = ∑ y0 : Qubits 1, ∑ y1 : Qubits 1, ‖Δ (q2Equiv.symm (y0, y1))‖ ^ 2 := Fintype.sum_prod_type _
      _ = ∑ y0 : Qubits 1, (‖(v0 • act V0 ψ - act U_target ψ) y0‖ ^ 2 + ‖(v1 • act V0 ψ) y0‖ ^ 2) := by
          refine Finset.sum_congr rfl fun y0 _ => ?_
          rw [Fintype.sum_equiv q1Equiv (fun y1 : Qubits 1 => ‖Δ (q2Equiv.symm (y0, y1))‖ ^ 2)
            (fun b : Bool => ‖Δ (q2Equiv.symm (y0, fun _ => b))‖ ^ 2) (fun y1 => by rw [q1_eta y1])]
          rw [Fintype.sum_bool, hΔ_false y0, hΔ_true y0, add_comm]
      _ = ‖v0 • act V0 ψ - act U_target ψ‖ ^ 2 + ‖v1 • act V0 ψ‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq]
  have hsq1 : ‖v0 • act V0 ψ - act U_target ψ‖ ^ 2 ≤ (4 * ε * ‖ψ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmain_err 2
  have hsq2 : ‖v1 • act V0 ψ‖ ^ 2 ≤ (ε * ‖ψ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv1_err 2
  have hΔ_le : ‖Δ‖ ≤ (1 / 2 : ℝ) ^ k * ‖ψ‖ := by
    have hpow : 5 * ε ≤ (1 / 2 : ℝ) ^ k := by
      dsimp [ε]
      rw [pow_add]
      have hpos : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      have h8 : (1 / 2 : ℝ) ^ 8 = (1 / 256 : ℝ) := by norm_num
      linarith [show 5 * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 8) ≤ 1 * (1 / 2 : ℝ) ^ k by
        rw [h8]; linarith]
    have h5sq : ‖Δ‖ ^ 2 ≤ (5 * ε * ‖ψ‖) ^ 2 := by
      rw [hΔ_sq]
      linarith [hsq1, hsq2, show (4 * ε * ‖ψ‖) ^ 2 + (ε * ‖ψ‖) ^ 2 = 17 * (ε * ‖ψ‖) ^ 2 by ring,
        show (5 * ε * ‖ψ‖) ^ 2 = 25 * (ε * ‖ψ‖) ^ 2 by ring, sq_nonneg (ε * ‖ψ‖)]
    have h5 : ‖Δ‖ ≤ 5 * ε * ‖ψ‖ := le_of_sq_le_sq h5sq (by positivity)
    exact h5.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  exact hΔ_le

def skWordsOfStr (s : List Bool) : List ℕ × List ℕ :=
  (skArm0 pow2S0 B₀ C₀ qNetP (parseU2 s, makeCap4 B₀ C₀ l₀ s),
   skArm1 pow2S0 B₀ C₀ qNetP (parseU2 s, makeCap4 B₀ C₀ l₀ s))

def circOfStr (s : List Bool) : List (Instr 2) :=
  let p := skWordsOfStr s
  (wordToCirc p.1).map lift0 ++ (wordToCirc p.2).map lift1

private lemma skWordsOfStr_spec (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (k : ℕ) (a : Qubits 1 → Qubits 1 → ℤ × ℤ)
    (ha_err : ∀ i j, ‖U i j - dyadicC (4 * k + 102) (a i j)‖ ≤ (1 / 2 : ℝ) ^ (4 * k + 102))
    (s : List Bool)
    (hs : s = encU2Approx
      (a (fun _ => false) (fun _ => false)) (a (fun _ => false) (fun _ => true))
      (a (fun _ => true) (fun _ => false)) (a (fun _ => true) (fun _ => true))) :
    (skWordsOfStr s).1.length ≤ 5 ^ (n_of_k (k + 4)) * l₀ ∧
    (skWordsOfStr s).2.length ≤ 5 ^ (n_of_k (k + 4)) * l₀ ∧
    (∀ g ∈ (skWordsOfStr s).1, g < 6) ∧
    (∀ g ∈ (skWordsOfStr s).2, g < 6) ∧
    ∃ (h1 : quatNormSq (quatZVal (approxToSu2PairP (parseU2 s)).1) = 1)
      (h2 : quatNormSq (quatZVal (approxToSu2PairP (parseU2 s)).2) = 1),
      opDist (quatSU (quatZVal (approxToSu2PairP (parseU2 s)).1) h1)
        (seqUnitary (toSUList (skWordsOfStr s).2)) < (1 / 2 : ℝ) ^ (k + 8) ∧
      opDist (quatSU (quatZVal (approxToSu2PairP (parseU2 s)).2) h2)
        (seqUnitary (toSUList (skWordsOfStr s).1)) < (1 / 2 : ℝ) ^ (k + 8) ∧
      (∀ i j : Fin 2, ‖(((quatMat (quatZVal (approxToSu2PairP (parseU2 s)).1)) 0 0) •
        quatMat (quatZVal (approxToSu2PairP (parseU2 s)).2) - toFin2 U) i j‖ <
        (1 / 2 : ℝ) ^ (k + 12)) := by
  subst hs
  set a00 := a (fun _ => false) (fun _ => false)
  set a01 := a (fun _ => false) (fun _ => true)
  set a10 := a (fun _ => true) (fun _ => false)
  set a11 := a (fun _ => true) (fun _ => true)
  set s0 := encU2Approx a00 a01 a10 a11
  set ap := parseU2 s0
  set cap := makeCap4 B₀ C₀ l₀ s0
  set n := nOfM cap (u2MLvl C₀ ap)
  set qp := approxToSu2PairP ap
  have hap : ap = ((a00, a01), (a10, a11)) := parseU2_spec a00 a01 a10 a11
  have hrec := u2_approx_recovery U hU k a ha_err
  dsimp only at hrec
  obtain ⟨_, _, _, hMlvl, _, hcap_ge, h2M, h2l0, _⟩ := hrec
  have hn_eq : n = n_of_k (k + 4) := by
    dsimp [n, cap]; rw [hap, hMlvl]; exact nOfM_eq_n_of_k _ k h2M
  have hqp := approxToSu2PairP_spec U hU k a ha_err
  dsimp only at hqp
  obtain ⟨hq1_D, hq2_D, hq1_norm, hq2_norm, hq1_bits, hq2_bits, _, hq_err⟩ := hqp
  rw [← hap] at hq1_D hq2_D hq1_norm hq2_norm hq1_bits hq2_bits hq_err
  have hsk0 := skCompileOne_spec cap k qp.2 hcap_ge h2l0 hq2_D hq2_norm hq2_bits
  have hsk1 := skCompileOne_spec cap k qp.1 hcap_ge h2l0 hq1_D hq1_norm hq1_bits
  dsimp only at hsk0 hsk1
  have hp1 : (skWordsOfStr s0).1 = skCompileOne pow2S0 B₀ qNetP cap (n_of_k (k + 4)) qp.2 := by
    dsimp only [skWordsOfStr, skArm0]
    exact congrArg (fun d => skCompileOne pow2S0 B₀ qNetP cap d qp.2) hn_eq
  have hp2 : (skWordsOfStr s0).2 = skCompileOne pow2S0 B₀ qNetP cap (n_of_k (k + 4)) qp.1 := by
    dsimp only [skWordsOfStr, skArm1]
    exact congrArg (fun d => skCompileOne pow2S0 B₀ qNetP cap d qp.1) hn_eq
  rw [← hp1] at hsk0
  rw [← hp2] at hsk1
  exact ⟨hsk0.1, hsk1.1, hsk0.2.1, hsk1.2.1, hq1_norm, hq2_norm, hsk1.2.2, hsk0.2.2, hq_err⟩

private lemma entry_00_sub (V : Matrix (Qubits 1) (Qubits 1) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    V (fun _ => false) (fun _ => false) - Q 0 0 = (toFin2 V - Q) 0 0 := by
  have hf : fqEquiv (0 : Fin 2) = (fun _ : Fin 1 => false) := by ext i; fin_cases i; rfl
  simp only [Matrix.sub_apply, toFin2, Matrix.submatrix_apply, hf]

private lemma entry_10_sub (V : Matrix (Qubits 1) (Qubits 1) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hQ10 : Q 1 0 = 0) :
    V (fun _ => true) (fun _ => false) = (toFin2 V - Q) 1 0 := by
  have hf0 : fqEquiv (0 : Fin 2) = (fun _ : Fin 1 => false) := by ext i; fin_cases i; rfl
  have hf1 : fqEquiv (1 : Fin 2) = (fun _ : Fin 1 => true) := by ext i; fin_cases i; rfl
  simp only [Matrix.sub_apply, toFin2, Matrix.submatrix_apply, hf0, hf1, hQ10, sub_zero]

private lemma entry_sub_ofFin2 (V : Matrix (Qubits 1) (Qubits 1) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Qubits 1) :
    (V - ofFin2 Q) i j = (toFin2 V - Q) (fqEquiv.symm i) (fqEquiv.symm j) := by
  simp only [Matrix.sub_apply, toFin2, ofFin2, Matrix.submatrix_apply, fqEquiv.apply_symm_apply]

private lemma entry_smul_ofFin2_sub (w : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (U : Matrix (Qubits 1) (Qubits 1) ℂ) (i j : Qubits 1) :
    (w • ofFin2 Q - U) i j = (w • Q - toFin2 U) (fqEquiv.symm i) (fqEquiv.symm j) := by
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, toFin2, ofFin2,
    Matrix.submatrix_apply, fqEquiv.apply_symm_apply]

private lemma skFun_eq_circEncode_skWords (s : List Bool) :
    skFun pow2S0 B₀ C₀ l₀ qNetP s = circEncode (skWordsOfStr s).1 (skWordsOfStr s).2 := by
  dsimp only [skFun, skFromApCap, skWordsOfStr]

private lemma circEncode_eq_encLayer_circOfStr (s : List Bool)
    (h0 : ∀ g ∈ (skWordsOfStr s).1, g < 6)
    (h1 : ∀ g ∈ (skWordsOfStr s).2, g < 6) :
    circEncode (skWordsOfStr s).1 (skWordsOfStr s).2 = encNat 2 ++ encLayer (circOfStr s) := by
  dsimp only [circOfStr]
  exact circEncode_eq_encLayer (skWordsOfStr s).1 (skWordsOfStr s).2 h0 h1

theorem sk_uniform_u2_impl {P : FieldData → Prop} (U : FieldData → Matrix (Qubits 1) (Qubits 1) ℂ)
    (hu : ∀ D, P D → U D ∈ Matrix.unitaryGroup (Qubits 1) ℂ) (happrox : IsPolyApproxU2 P U) :
    UniformlyImplementsOn P (fun _ (x : Qubits 1) => x) (fun _ (y : Qubits 1) => y) U := by
  obtain ⟨g, hg_poly, hg_spec⟩ := happrox
  let wires : FieldData → ℕ → ℕ := fun _ _ => 2
  let circ : ∀ D k, List (Instr (wires D k)) := fun D k => circOfStr (g (D.encData ++ encNat (4 * k + 102)))
  let h_sk := skFun pow2S0 B₀ C₀ l₀ qNetP
  let f : Str → Str := h_sk ∘ g ∘ f1List
  let c : ℕ := 100 * l₀ * (C₀ + 8) ^ 4 + 4
  refine ⟨wires, circ, f, c, ?_, ?_, ?_, ?_⟩
  · have hf1 : PolyTimeComputable f1List := polyTimeComputable_of_poly f1List_poly
    have hsk : PolyTimeComputable h_sk := polyTimeComputable_of_poly (skFun_poly pow2S0 B₀ C₀ l₀ qNetP)
    obtain ⟨m1⟩ := hf1
    obtain ⟨m2⟩ := hg_poly
    obtain ⟨m3⟩ := hsk
    obtain ⟨m21⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime m1 m2
    obtain ⟨m321⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime m21 m3
    exact ⟨m321⟩
  · intro D hD k
    obtain ⟨a, hga, ha_err⟩ := hg_spec D hD (4 * k + 102)
    have hsp := skWordsOfStr_spec (U D) (hu D hD) k a ha_err (g (D.encData ++ encNat (4 * k + 102))) hga
    obtain ⟨_, _, hws0_lt6, hws1_lt6, _⟩ := hsp
    have hf1 : f1List (D.encData ++ encNat k) = D.encData ++ encNat (4 * k + 102) := f1List_spec D k
    dsimp only [f, Function.comp_apply, h_sk, circ, wires]
    rw [hf1]
    exact (skFun_eq_circEncode_skWords (g (D.encData ++ encNat (4 * k + 102)))).trans
      (circEncode_eq_encLayer_circOfStr (g (D.encData ++ encNat (4 * k + 102))) hws0_lt6 hws1_lt6)
  · intro D hD k
    obtain ⟨a, hga, ha_err⟩ := hg_spec D hD (4 * k + 102)
    set s := g (D.encData ++ encNat (4 * k + 102))
    have hsp := skWordsOfStr_spec (U D) (hu D hD) k a ha_err s hga
    obtain ⟨hlen0, hlen1, _⟩ := hsp
    have hn5 : 5 ^ (n_of_k (k + 4)) ≤ 5 * (k + 8 + C₀) ^ 4 := by
      have hs := (n_of_k_spec (k + 4)).2.1
      rwa [show k + 4 + 4 + C₀ = k + 8 + C₀ by omega] at hs
    have hcirc : circ D k = circOfStr s := rfl
    have hc0 : (circ D k).length ≤ 100 * l₀ * (k + 8 + C₀) ^ 4 := by
      rw [hcirc]
      dsimp only [circOfStr]
      rw [List.length_append, List.length_map, List.length_map]
      have hw0 := wordToCirc_len_le (skWordsOfStr s).1
      have hw1 := wordToCirc_len_le (skWordsOfStr s).2
      have hmul0 : 10 * (skWordsOfStr s).1.length ≤ 50 * l₀ * (k + 8 + C₀) ^ 4 := by
        calc 10 * _ ≤ 10 * (5 ^ (n_of_k (k + 4)) * l₀) := Nat.mul_le_mul_left 10 hlen0
          _ ≤ 10 * (5 * (k + 8 + C₀) ^ 4 * l₀) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right l₀ hn5)
          _ = 50 * l₀ * (k + 8 + C₀) ^ 4 := by ring
      have hmul1 : 10 * (skWordsOfStr s).2.length ≤ 50 * l₀ * (k + 8 + C₀) ^ 4 := by
        calc 10 * _ ≤ 10 * (5 ^ (n_of_k (k + 4)) * l₀) := Nat.mul_le_mul_left 10 hlen1
          _ ≤ 10 * (5 * (k + 8 + C₀) ^ 4 * l₀) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right l₀ hn5)
          _ = 50 * l₀ * (k + 8 + C₀) ^ 4 := by ring
      calc (wordToCirc (skWordsOfStr s).1).length + (wordToCirc (skWordsOfStr s).2).length
          ≤ 10 * (skWordsOfStr s).1.length + 10 * (skWordsOfStr s).2.length := Nat.add_le_add hw0 hw1
        _ ≤ 50 * l₀ * (k + 8 + C₀) ^ 4 + 50 * l₀ * (k + 8 + C₀) ^ 4 := Nat.add_le_add hmul0 hmul1
        _ = 100 * l₀ * (k + 8 + C₀) ^ 4 := by ring
    have hM_le : k + 8 + C₀ ≤ (C₀ + 8) * (k + 2) := by
      have hk : k ≤ (C₀ + 8) * k := Nat.le_mul_of_pos_left k (by omega)
      have hC : 8 + C₀ ≤ 2 * (C₀ + 8) := by omega
      calc k + 8 + C₀ ≤ (C₀ + 8) * k + 2 * (C₀ + 8) := by omega
        _ = (C₀ + 8) * (k + 2) := by ring
    have hM4 : (k + 8 + C₀) ^ 4 ≤ (C₀ + 8) ^ 4 * (Nat.log 2 D.q + k + 2) ^ 4 := by
      calc (k + 8 + C₀) ^ 4 ≤ ((C₀ + 8) * (k + 2)) ^ 4 := Nat.pow_le_pow_left hM_le 4
        _ = (C₀ + 8) ^ 4 * (k + 2) ^ 4 := by ring
        _ ≤ (C₀ + 8) ^ 4 * (Nat.log 2 D.q + k + 2) ^ 4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    have hc_pow : (Nat.log 2 D.q + k + 2) ^ 4 ≤ (Nat.log 2 D.q + k + 2) ^ c :=
      Nat.pow_le_pow_right (by omega) (by dsimp [c]; omega)
    have hc_coeff : 100 * l₀ * (C₀ + 8) ^ 4 ≤ c := by dsimp [c]; omega
    calc (circ D k).length
        ≤ 100 * l₀ * (k + 8 + C₀) ^ 4 := hc0
      _ ≤ 100 * l₀ * ((C₀ + 8) ^ 4 * (Nat.log 2 D.q + k + 2) ^ 4) := Nat.mul_le_mul_left _ hM4
      _ = (100 * l₀ * (C₀ + 8) ^ 4) * (Nat.log 2 D.q + k + 2) ^ 4 := by ring
      _ ≤ c * (Nat.log 2 D.q + k + 2) ^ c := Nat.mul_le_mul hc_coeff hc_pow
  · intro D hD k
    refine ⟨by simp only [wires]; omega, by simp only [wires]; omega, ?_⟩
    obtain ⟨a, hga, ha_err⟩ := hg_spec D hD (4 * k + 102)
    set s := g (D.encData ++ encNat (4 * k + 102))
    have hsp := skWordsOfStr_spec (U D) (hu D hD) k a ha_err s hga
    obtain ⟨_, _, _, _, hq1_norm, hq2_norm, hop1, hop2, hq_err⟩ := hsp
    have hcirc : circ D k = circOfStr s := rfl
    change Implements (circUnitary (circ D k)) (fun x => padTo 2 x) (fun y => padTo 2 y) (U D) ((1 / 2 : ℝ) ^ k)
    rw [hcirc]
    dsimp only [circOfStr]
    rw [circUnitary_tensor]
    set ws0 := (skWordsOfStr s).1
    set ws1 := (skWordsOfStr s).2
    set qp := approxToSu2PairP (parseU2 s)
    set V0 := circUnitary (wordToCirc ws0)
    set V1 := circUnitary (wordToCirc ws1)
    have hV0_fin2 : toFin2 V0 = (seqUnitary (toSUList ws0)).1 := seqUnitary_toSUList_eq ws0
    have hV1_fin2 : toFin2 V1 = (seqUnitary (toSUList ws1)).1 := seqUnitary_toSUList_eq ws1
    have hV0_unit : V0 ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
      apply mem_unitaryGroup_of_toFin2
      rw [hV0_fin2]
      exact (seqUnitary (toSUList ws0)).2.1
    set wC : ℂ := (quatMat (quatZVal qp.1)) 0 0
    have hwC_norm : ‖wC‖ ≤ 1 := by
      calc ‖wC‖ ≤ specNorm (quatMat (quatZVal qp.1)) := entry_norm_le_specNorm _ 0 0
        _ = Real.sqrt (quatNormSq (quatZVal qp.1)) := specNorm_quatMat _
        _ = 1 := by rw [hq1_norm, Real.sqrt_one]
    have hv1_diff_00 : ‖V1 (fun _ => false) (fun _ => false) - wC‖ ≤ (1 / 2 : ℝ) ^ (k + 8) := by
      have h00 : V1 (fun _ => false) (fun _ => false) - wC =
          ((seqUnitary (toSUList ws1)).1 - quatMat (quatZVal qp.1)) 0 0 :=
        (entry_00_sub V1 (quatMat (quatZVal qp.1))).trans
          (congrArg (fun M => (M - quatMat (quatZVal qp.1)) 0 0) hV1_fin2)
      rw [h00]
      have h1 := entry_norm_le_specNorm ((seqUnitary (toSUList ws1)).1 - quatMat (quatZVal qp.1)) 0 0
      have h2 : specNorm ((seqUnitary (toSUList ws1)).1 - quatMat (quatZVal qp.1)) =
          opDist (quatSU (quatZVal qp.1) hq1_norm) (seqUnitary (toSUList ws1)) := by
        rw [opDist_symm]; rfl
      rw [h2] at h1
      exact h1.trans hop1.le
    have hv1_norm_10 : ‖V1 (fun _ => true) (fun _ => false)‖ ≤ (1 / 2 : ℝ) ^ (k + 8) := by
      have hoff : (quatMat (quatZVal qp.1)) 1 0 = 0 := approxToSu2PairP_phase_offdiag (parseU2 s)
      have h10 : V1 (fun _ => true) (fun _ => false) =
          ((seqUnitary (toSUList ws1)).1 - quatMat (quatZVal qp.1)) 1 0 :=
        (entry_10_sub V1 (quatMat (quatZVal qp.1)) hoff).trans
          (congrArg (fun M => (M - quatMat (quatZVal qp.1)) 1 0) hV1_fin2)
      rw [h10]
      have h1 := entry_norm_le_specNorm ((seqUnitary (toSUList ws1)).1 - quatMat (quatZVal qp.1)) 1 0
      have h2 : specNorm ((seqUnitary (toSUList ws1)).1 - quatMat (quatZVal qp.1)) =
          opDist (quatSU (quatZVal qp.1) hq1_norm) (seqUnitary (toSUList ws1)) := by
        rw [opDist_symm]; rfl
      rw [h2] at h1
      exact h1.trans hop1.le
    set U0 : Matrix (Qubits 1) (Qubits 1) ℂ := ofFin2 (quatMat (quatZVal qp.2))
    have hV0_U0 : ∀ i j : Qubits 1, ‖(V0 - U0) i j‖ ≤ (1 / 2 : ℝ) ^ (k + 8) := by
      intro i j
      have hij : (V0 - U0) i j =
          ((seqUnitary (toSUList ws0)).1 - quatMat (quatZVal qp.2)) (fqEquiv.symm i) (fqEquiv.symm j) :=
        (entry_sub_ofFin2 V0 (quatMat (quatZVal qp.2)) i j).trans
          (congrArg (fun M => (M - quatMat (quatZVal qp.2)) (fqEquiv.symm i) (fqEquiv.symm j)) hV0_fin2)
      rw [hij]
      have h1 := entry_norm_le_specNorm ((seqUnitary (toSUList ws0)).1 - quatMat (quatZVal qp.2))
        (fqEquiv.symm i) (fqEquiv.symm j)
      have h2 : specNorm ((seqUnitary (toSUList ws0)).1 - quatMat (quatZVal qp.2)) =
          opDist (quatSU (quatZVal qp.2) hq2_norm) (seqUnitary (toSUList ws0)) := by
        rw [opDist_symm]; rfl
      rw [h2] at h1
      exact h1.trans hop2.le
    have hU0_Ut : ∀ i j : Qubits 1, ‖(wC • U0 - U D) i j‖ ≤ (1 / 2 : ℝ) ^ (k + 12) := by
      intro i j
      have hij : (wC • U0 - U D) i j =
          (wC • quatMat (quatZVal qp.2) - toFin2 (U D)) (fqEquiv.symm i) (fqEquiv.symm j) :=
        entry_smul_ofFin2_sub wC (quatMat (quatZVal qp.2)) (U D) i j
      rw [hij]
      exact (hq_err (fqEquiv.symm i) (fqEquiv.symm j)).le
    exact wireTensor_implements_bound V0 V1 (U D) hV0_unit
      (V1 (fun _ => false) (fun _ => false)) (V1 (fun _ => true) (fun _ => false)) wC
      rfl rfl hwC_norm U0 k hv1_diff_00 hv1_norm_10 hV0_U0 hU0_Ut

end Sec44

end GL2QFT_SK_Sec4

theorem solution {P : FieldData → Prop} (U : FieldData → Matrix (Qubits 1) (Qubits 1) ℂ)
    (hu : ∀ D, P D → U D ∈ Matrix.unitaryGroup (Qubits 1) ℂ) (happrox : IsPolyApproxU2 P U) :
    UniformlyImplementsOn P (fun _ (x : Qubits 1) => x) (fun _ (y : Qubits 1) => y) U :=
  GL2QFT_SK_Sec4.sk_uniform_u2_impl U hu happrox

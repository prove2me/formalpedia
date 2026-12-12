-- Prove2me | solution 1 for SmallAngleCliffT.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T10:22:33.232285+00:00
-- url     : https://prove2.me/submissions/9dd62fc0-8ac5-4f4f-976b-9cf7c40dc131

import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit
import Theorems.hex_50.hex_1c.Thm_SmallAngleCliffT_eq_27
import Mathlib
import Definitions.hex_bd.hex_b0.Def_SmallAngleCliffT_Basic
import Definitions.hex_48.hex_a3.Def_SmallAngleCliffT_Coefficients
import Definitions.hex_fe.hex_72.Def_SmallAngleCliffT_MixedApprox

set_option autoImplicit false

open Filter Asymptotics Topology
namespace SmallAngleCliffT

open Matrix
open scoped ComplexConjugate

private theorem lcc_exp (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem lcc_exp_neg (t : ℝ) :
    Complex.exp (-((t : ℂ) * Complex.I)) =
      (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
  rw [← neg_mul, ← Complex.ofReal_neg, lcc_exp, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem lcc_su22 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := U
    M 1 1 = conj (M 0 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  change M 1 1 = _
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp U.property)
  have hright : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact hU.2
  have hleft : B * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      first | linear_combination hdet | ring
  have hB : B = Mᴴ := calc
    B = B * (M * Mᴴ) := by rw [hright, mul_one]
    _ = Mᴴ := by rw [← mul_assoc, hleft, one_mul]
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hB

private theorem lcc_mul_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem lcc_rotate (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    rotChannel t ρ =
      (Real.cos t : ℂ)^2 • ρ +
      (Real.sin t : ℂ)^2 • (pauliZ * ρ * pauliZ) +
      ((Real.sin t : ℂ) * (Real.cos t : ℂ) * Complex.I) • (pauliZ * ρ - ρ * pauliZ) := by
  ext i j
  have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
    simp only [rotChannel, rotZ, pauliZ, lcc_mul_apply, lcc_exp, lcc_exp_neg,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      cons_val_zero, cons_val_one, Complex.star_def, map_add, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_zero, zero_mul, mul_zero,
      one_mul, mul_one, zero_add, add_zero, mul_neg, neg_mul, sub_zero] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem lcc_twirl (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (r t : ℝ)
    (ht : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    twirl U ρ =
      (r : ℂ)^2 • rotChannel t ρ +
      ((1 - (r : ℂ)^2) / 2) • (pauliX * ρ * pauliX + pauliY * ρ * pauliY) := by
  have hd := lcc_su22 U
  dsimp only at hd
  have hU := (Matrix.mem_specialUnitaryGroup_iff.mp U.property)
  have hunit := Matrix.mem_unitaryGroup_iff.mp hU.1
  change (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 at hunit
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hunit
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) hunit
  have hc : (Real.sin t : ℂ)^2 + (Real.cos t : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  have ha : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
       conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = (r : ℂ)^2 := by
    rw [ht, lcc_exp]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    linear_combination -(r : ℂ)^2 * (Real.sin t : ℂ)^2 * Complex.I_sq +
      (r : ℂ)^2 * hc
  have hb : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
       conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 - (r : ℂ)^2 := by
    simp only [lcc_mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, ha] at h00
    linear_combination h00
  have he : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
       conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 - (r : ℂ)^2 := by
    simp only [lcc_mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, hd, Complex.conj_conj, mul_comm (conj _) _, ha] at h11
    linear_combination h11
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, hI4, Complex.I_sq, one_mul]
  simp only [twirl, twirlSet, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Matrix.conjTranspose_one, one_mul, mul_one, add_zero]
  ext i j
  have hidx : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hidx i with rfl | rfl <;> rcases hidx j with rfl | rfl <;>
    simp only [twirl, twirlSet, rotChannel, rotZ, gateS, gateSdag, pauliX, pauliY, pauliZ,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, lcc_mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      cons_val_zero, cons_val_one, Complex.star_def, hd, Complex.conj_conj,
      map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      map_zero, map_one, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
      mul_neg, neg_mul, sub_zero, ht, lcc_exp, lcc_exp_neg] <;>
    ring_nf <;> simp only [Complex.I_sq, hI3, hI4, hI6] <;>
    first | (ring; done) | (linear_combination (ρ 1 1) * hb; done) | linear_combination (ρ 0 0) * he

end SmallAngleCliffT

noncomputable section
open Matrix
open scoped MatrixOrder Matrix Kronecker ComplexOrder

namespace SmallAngleCliffT

private theorem angle_sqrt_trace {a : Type} [Fintype a] [DecidableEq a]
    (M : Matrix a a ℂ) : QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  unfold QAlgorithms.traceNorm WildeQIT.traceNorm
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ (Matrix.posSemidef_conjTranspose_mul_self M).nonneg]
  apply congrArg (fun A : Matrix a a ℂ => A.trace.re)
  apply cfc_congr
  intro x _
  unfold Real.sqrt
  rfl

private theorem angle_norm_add {a : Type} [Fintype a] [DecidableEq a]
    (M N : Matrix a a ℂ) :
    QAlgorithms.traceNorm (M + N) ≤ QAlgorithms.traceNorm M + QAlgorithms.traceNorm N := by
  simp only [angle_sqrt_trace]
  exact ScalablePassiveQRAM.Device.trace_norm_toolkit.1 M N

private theorem angle_norm_smul {a : Type} [Fintype a] [DecidableEq a]
    (c : ℂ) (M : Matrix a a ℂ) :
    QAlgorithms.traceNorm (c • M) = ‖c‖ * QAlgorithms.traceNorm M := by
  simp only [angle_sqrt_trace]
  exact ScalablePassiveQRAM.Device.trace_norm_toolkit.2.1 c M

private theorem angle_norm_nonneg {a : Type} [Fintype a] [DecidableEq a]
    (M : Matrix a a ℂ) :
    0 ≤ QAlgorithms.traceNorm M := by
  rw [angle_sqrt_trace]
  exact ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.1 M

private theorem angle_norm_diff {a : Type} [Fintype a] [DecidableEq a]
    (M N : Matrix a a ℂ) :
    |QAlgorithms.traceNorm M - QAlgorithms.traceNorm N| ≤ QAlgorithms.traceNorm (M - N) := by
  rw [abs_le]
  have hMN := angle_norm_add (M-N) N
  rw [sub_add_cancel] at hMN
  have hNM := angle_norm_add (N-M) M
  rw [sub_add_cancel, ← neg_sub M N, ← neg_one_smul ℂ (M-N), angle_norm_smul] at hNM
  simp at hNM
  exact ⟨by linarith, by linarith⟩

private theorem angle_norm_unitary {a : Type} [Fintype a] [DecidableEq a]
    (V M : Matrix a a ℂ) (hV : V ∈ Matrix.unitaryGroup a ℂ) :
    QAlgorithms.traceNorm (V * M * Vᴴ) = QAlgorithms.traceNorm M := by
  simp only [angle_sqrt_trace, WildeQIT.traceNorm]
  have hvv : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hgram : (V * M * Vᴴ)ᴴ * (V * M * Vᴴ) = V * (Mᴴ * M) * Vᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hvv, one_mul]
  rw [hgram]
  let S := CFC.sqrt (Mᴴ * M)
  have hnon : 0 ≤ V * S * Vᴴ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).mul_mul_conjTranspose_same V |>.nonneg
  have hsq : (V * S * Vᴴ) * (V * S * Vᴴ) = V * (Mᴴ * M) * Vᴴ := by
    have h := CFC.sqrt_mul_sqrt_self (Mᴴ * M)
      (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
    change S * S = Mᴴ * M at h
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hvv, one_mul, ← h]
  rw [CFC.sqrt_unique hsq hnon, Matrix.trace_mul_comm (V*S) Vᴴ, ← Matrix.mul_assoc, hvv, one_mul]

private theorem angle_norm_diag {a : Type} [Fintype a] [DecidableEq a] (d : a → ℝ) :
    QAlgorithms.traceNorm (Matrix.diagonal (fun i => (d i : ℂ))) = ∑ i, |d i| := by
  rw [angle_sqrt_trace]
  unfold WildeQIT.traceNorm
  let D : Matrix a a ℂ := diagonal (fun i => ((|d i| : ℝ) : ℂ))
  have hD : 0 ≤ D := by
    apply Matrix.PosSemidef.nonneg
    exact Matrix.PosSemidef.diagonal (fun i => (RCLike.ofReal_nonneg (K := ℂ)).mpr (abs_nonneg (d i)))
  have hsq : D * D = (diagonal fun i => (d i : ℂ))ᴴ * diagonal (fun i => (d i : ℂ)) := by
    simp only [D, Matrix.diagonal_mul_diagonal', Matrix.diagonal_conjTranspose, Complex.star_def, Complex.conj_ofReal]
    congr 1
    funext i
    change ((|d i| : ℝ) : ℂ) * ((|d i| : ℝ) : ℂ) = star (d i : ℂ) * (d i : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      abs_mul_abs_self]
  rw [CFC.sqrt_unique hsq hD]
  simp [D, Matrix.trace_diagonal, Complex.re_sum]

end SmallAngleCliffT

noncomputable section
open Matrix
open scoped Kronecker Matrix

namespace SmallAngleCliffT

private abbrev BellBits := Fin 2 × Fin 2

private def anglePauli (i : BellBits) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i.1 = 0 then if i.2 = 0 then 1 else pauliX
  else if i.2 = 0 then pauliZ else pauliY

private def angleBellU : Matrix BellBits BellBits ℂ :=
  fun x i => if x.2 = x.1 + i.2 then
    (if x.1 = 1 ∧ i.1 = 1 then -1 else 1) / (Real.sqrt 2 : ℂ)
    else 0

private def angleBell : Matrix BellBits BellBits ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then (1 / 2 : ℂ) else 0

private theorem angle_fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private theorem angle_mul_fin2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem angle_bell_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem angle_bell_inverse_sq :
    ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by
  rw [inv_pow, angle_bell_sq, one_div]

private theorem angle_bellU_unitary : angleBellU ∈ Matrix.unitaryGroup BellBits ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change angleBellUᴴ * angleBellU = 1
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Matrix.mul_apply]
  rcases angle_fin2 x with rfl | rfl <;> rcases angle_fin2 i with rfl | rfl <;>
    rcases angle_fin2 y with rfl | rfl <;> rcases angle_fin2 j with rfl | rfl <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, angleBellU,
      Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply, div_eq_mul_inv,
      ← sq, angle_bell_inverse_sq, angle_bell_sq]

private theorem angle_kronecker_conj {r a : Type} [Fintype r] [Fintype a] [DecidableEq r]
    (W : Matrix a a ℂ) (Y : Matrix (r × a) (r × a) ℂ) :
    RandomDimReduction.Channel.stabilize (fun X => W * X * Wᴴ) Y =
      ((1 : Matrix r r ℂ) ⊗ₖ W) * Y * ((1 : Matrix r r ℂ) ⊗ₖ W)ᴴ := by
  ext ⟨r₁,i⟩ ⟨r₂,j⟩
  let Yblock : Matrix a a ℂ := fun p q => Y (r₁,p) (r₂,q)
  change (W * Yblock * Wᴴ) i j = _
  rw [Matrix.mul_apply]
  have hl (j' : a) : (W * Yblock) i j' = ∑ x, W i x * Y (r₁,x) (r₂,j') :=
    Matrix.mul_apply
  simp_rw [hl]
  simp [Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', apply_ite,
    Complex.star_def, Yblock]

private theorem angle_kronecker_bound {r a : Type} [Fintype r] [Fintype a]
    [DecidableEq r] [DecidableEq a]
    (W : Matrix a a ℂ) (hW : W ∈ Matrix.unitaryGroup a ℂ)
    (Y : Matrix (r × a) (r × a) ℂ) :
    QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (fun X => W * X * Wᴴ) Y) =
      QAlgorithms.traceNorm Y := by
  rw [angle_kronecker_conj]
  apply angle_norm_unitary
  exact Matrix.kronecker_mem_unitary (Submonoid.one_mem _) hW

private theorem angle_pauli_unitary (i : BellBits) : anglePauli i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (anglePauli i)ᴴ * anglePauli i = 1
  obtain ⟨x,y⟩ := i
  rcases angle_fin2 x with rfl | rfl <;> rcases angle_fin2 y with rfl | rfl <;>
    ext p q <;> rcases angle_fin2 p with rfl | rfl <;> rcases angle_fin2 q with rfl | rfl <;>
    simp [anglePauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.star_def, Complex.I_mul_I]

private theorem angle_bell_eval (i : BellBits) :
    RandomDimReduction.Channel.stabilize (fun X => anglePauli i * X * (anglePauli i)ᴴ) angleBell =
      angleBellU * diagonal (fun j => if j = i then (1 : ℂ) else 0) * angleBellUᴴ := by
  obtain ⟨s,t⟩ := i
  ext ⟨x,i⟩ ⟨y,j⟩
  let Y : Matrix (Fin 2) (Fin 2) ℂ := fun p q => angleBell (x,p) (y,q)
  change (anglePauli (s,t) * Y * (anglePauli (s,t))ᴴ) i j = _
  simp only [angle_mul_fin2]
  rw [Matrix.mul_apply]
  rcases angle_fin2 s with rfl | rfl <;> rcases angle_fin2 t with rfl | rfl <;>
    rcases angle_fin2 x with rfl | rfl <;> rcases angle_fin2 i with rfl | rfl <;>
    rcases angle_fin2 y with rfl | rfl <;> rcases angle_fin2 j with rfl | rfl <;>
    simp only [Y, anglePauli, angleBell, angleBellU,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Complex.star_def, pauliX, pauliY, pauliZ, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, cons_val_zero, cons_val_one, Matrix.one_apply, angle_mul_fin2,
      Prod.mk.injEq, map_div, map_neg, map_zero, map_one, Complex.conj_ofReal,
      Complex.conj_I, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;>
    norm_num [show (1 : Fin 2)+1=0 by decide, div_eq_mul_inv, ← sq, angle_bell_inverse_sq, angle_bell_sq] <;>
    first | (linear_combination (1 / 2 : ℂ) * Complex.I_sq; done)
          | linear_combination -(1 / 2 : ℂ) * Complex.I_sq

end SmallAngleCliffT

noncomputable section
open Matrix
open scoped Matrix ENNReal

namespace SmallAngleCliffT

private def anglePauliMix (d : BellBits → ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, (d i : ℂ) • (anglePauli i * X * (anglePauli i)ᴴ)

private theorem angle_norm_sum {a : Type} [Fintype a] [DecidableEq a]
    {ι : Type*} (s : Finset ι) (F : ι → Matrix a a ℂ) :
    QAlgorithms.traceNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, QAlgorithms.traceNorm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [QAlgorithms.traceNorm, cfc_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (angle_norm_add _ _).trans (add_le_add_right ih _)

private theorem angle_stabilize_pauli_mix (d : BellBits → ℝ) (Y : Matrix BellBits BellBits ℂ) :
    RandomDimReduction.Channel.stabilize (anglePauliMix d) Y =
      ∑ i, (d i : ℂ) •
        RandomDimReduction.Channel.stabilize (fun X => anglePauli i * X * (anglePauli i)ᴴ) Y := by
  ext i j
  simp [RandomDimReduction.Channel.stabilize, anglePauliMix, Matrix.sum_apply]

private theorem angle_pauli_norm_bound (d : BellBits → ℝ) (Y : Matrix BellBits BellBits ℂ)
    (hY : QAlgorithms.traceNorm Y ≤ 1) :
    QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (anglePauliMix d) Y) ≤
      ∑ i, |d i| := by
  rw [angle_stabilize_pauli_mix]
  refine (angle_norm_sum _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [angle_norm_smul, angle_kronecker_bound _ (angle_pauli_unitary _) _, Complex.norm_real]
  exact mul_le_of_le_one_right (abs_nonneg _) hY

private theorem angle_pauli_norm_bell (d : BellBits → ℝ) :
    QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (anglePauliMix d) angleBell) =
      ∑ i, |d i| := by
  rw [angle_stabilize_pauli_mix]
  have he (i : BellBits) :
      (d i : ℂ) • (angleBellU * diagonal (fun j => if j = i then (1 : ℂ) else 0) * angleBellUᴴ) =
      angleBellU * ((d i : ℂ) • diagonal (fun j => if j = i then (1 : ℂ) else 0)) * angleBellUᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [angle_bell_eval, he]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hdiag : (∑ i, (d i : ℂ) • diagonal (fun j : BellBits => if j = i then (1 : ℂ) else 0)) =
      diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, mul_ite]
    · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h]
  rw [hdiag, angle_norm_unitary _ _ angle_bellU_unitary, angle_norm_diag]

private theorem angle_bell_norm : QAlgorithms.traceNorm angleBell = 1 := by
  let d : BellBits → ℝ := fun i => if i = (0,0) then 1 else 0
  have hid : anglePauliMix d = id := by
    funext X
    unfold anglePauliMix
    rw [Finset.sum_eq_single (0,0)]
    · simp [d, anglePauli]
    · intro i _ hi
      simp [d, hi]
    · simp
  have h := angle_pauli_norm_bell d
  rw [hid] at h
  change QAlgorithms.traceNorm angleBell = _ at h
  have hd (i : BellBits) : |d i| = if i = (0,0) then 1 else 0 := by
    by_cases hi : i = (0,0) <;> simp [d, hi]
  simpa only [hd, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h

private theorem angle_trace_insts {a : Type} [Fintype a]
    (i j : DecidableEq a) (M : Matrix a a ℂ) :
    @QAlgorithms.traceNorm a _ i M = @QAlgorithms.traceNorm a _ j M := by
  rw [Subsingleton.elim i j]

private theorem angle_diamond_bounds (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (L U : ℝ) (hU : 0 ≤ U)
    (hbound : ∀ Y : Matrix BellBits BellBits ℂ, QAlgorithms.traceNorm Y ≤ 1 →
      QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize f Y) ≤ U)
    (hbell : L ≤ QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize f angleBell)) :
    L ≤ (RandomDimReduction.Channel.diamond f).toReal ∧
      (RandomDimReduction.Channel.diamond f).toReal ≤ U := by
  have hub : RandomDimReduction.Channel.diamond f ≤ ENNReal.ofReal U := by
    apply iSup_le
    intro Y
    apply iSup_le
    intro hY
    have hY' : QAlgorithms.traceNorm Y ≤ 1 := by
      rw [angle_trace_insts _ _ Y]
      exact hY
    apply ENNReal.ofReal_le_ofReal
    rw [angle_trace_insts _ _ (RandomDimReduction.Channel.stabilize f Y)]
    exact hbound Y hY' 
  have hfin : RandomDimReduction.Channel.diamond f ≠ ⊤ :=
    ne_of_lt (hub.trans_lt ENNReal.ofReal_lt_top)
  have hlb : ENNReal.ofReal (QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize f angleBell)) ≤
      RandomDimReduction.Channel.diamond f := by
    unfold RandomDimReduction.Channel.diamond
    apply le_iSup_of_le angleBell
    have hB : @QAlgorithms.traceNorm BellBits _ (fun a b =>
        @instDecidableEqProd (Fin 2) (Fin 2) (Classical.decEq _) (Classical.decEq _) a b) angleBell ≤ 1 := by
      rw [angle_trace_insts _ _ angleBell]
      exact angle_bell_norm.le
    apply le_iSup_of_le hB
    apply le_of_eq
    congr 1
    apply angle_trace_insts
  refine ⟨hbell.trans ?_, ?_⟩
  · exact (ENNReal.toReal_ofReal (angle_norm_nonneg _)).symm.trans_le
      (ENNReal.toReal_mono hfin hlb)
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hub).trans_eq (ENNReal.toReal_ofReal hU)

end SmallAngleCliffT

namespace SmallAngleCliffT

private theorem mixed_ratio_identity (θ φ r : ℝ)
    (hs : Real.sin (2 * θ) ≠ 0) (hφ : Real.sin (2 * φ) ≠ 0) (hr : r ≠ 0)
    (hden : Real.sin (2 * θ) + r ^ 2 * Real.sin (2 * (φ - θ)) ≠ 0) :
    quasiP θ r φ / mixedP θ r φ - 1 =
      Real.cos (2 * θ) - 1 + quasiP θ r φ * (1 - r^2 * Real.cos (2 * φ)) := by
  unfold quasiP mixedP
  rw [show 2 * (φ-θ) = 2*φ-2*θ by ring, Real.sin_sub]
  field_simp [hs, hφ, hr, hden]
  ring

private theorem mixed_ratio_bound (θ φ r : ℝ)
    (ht : 0 < θ) (htp : θ < φ) (hp : φ < Real.pi / 4) (hr : 0 < r) (hr₁ : r ≤ 1) :
    |quasiP θ r φ / mixedP θ r φ - 1| ≤ 2 * θ ^ 2 + 2 * quasiP θ r φ := by
  have hs : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hφ : 0 < Real.sin (2 * φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have htφ : 0 < Real.sin (2 * (φ - θ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hden : 0 < Real.sin (2*θ) + r^2 * Real.sin (2*(φ-θ)) := by positivity
  have hqp : 0 ≤ quasiP θ r φ := by unfold quasiP; positivity
  have hcos : |Real.cos (2*θ)-1| ≤ 2 * θ^2 := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one (2*θ)]), Real.cos_two_mul]
    have hsle : |Real.sin θ| ≤ θ := by simpa [abs_of_pos ht] using (Real.abs_sin_le_abs (x := θ))
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (Real.sin θ), sq_nonneg (θ - |Real.sin θ|),
      mul_nonneg (sub_nonneg.mpr hsle) (add_nonneg ht.le (abs_nonneg (Real.sin θ)))]
  have hcoef : |1-r^2*Real.cos (2*φ)| ≤ 2 := calc
    _ ≤ |(1:ℝ)| + |r^2*Real.cos (2*φ)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg r)]
      have hsq : r^2 ≤ 1 := by nlinarith
      linarith [mul_le_of_le_one_right (sq_nonneg r) (Real.abs_cos_le_one (2*φ))]
  rw [mixed_ratio_identity θ φ r hs.ne' hφ.ne' hr.ne' hden.ne']
  calc
    _ ≤ |Real.cos (2*θ)-1| + |quasiP θ r φ * (1-r^2*Real.cos (2*φ))| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hqp, mul_comm 2 (quasiP θ r φ)]
      exact add_le_add hcos (mul_le_mul_of_nonneg_left hcoef hqp)

end SmallAngleCliffT

noncomputable section
open Filter Set
open scoped Topology

namespace SmallAngleCliffT

private theorem angle_eventual_coeffs (r φ : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hφ : 0 < φ) (hφπ : φ < Real.pi/4) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      0 ≤ quasiP θ r φ ∧ 0 ≤ cI θ r φ ∧ cX θ r φ ≤ 0 ∧ cZ θ r φ ≤ 0 := by
  have hsφ : 0 < Real.sin (2*φ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hden : 0 < r^2 * Real.sin (2*φ) := by positivity
  have hc : Continuous (fun θ => cI θ r φ) := by
    unfold cI quasiP
    fun_prop
  have hc0 : cI 0 r φ = 1 := by simp [cI,quasiP]
  have hnear : ∀ᶠ θ in 𝓝[>] (0:ℝ), 0 < cI θ r φ :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_const.eventually_lt hc.continuousAt (by simp [hc0]))
  filter_upwards [hnear, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hφ)] with θ hi ht hlt
  have ht : 0 < θ := ht
  have hsθ : 0 < Real.sin (2*θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsθ' : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hsφ' : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hq : 0 ≤ quasiP θ r φ := by unfold quasiP; positivity
  have hcx : cX θ r φ ≤ 0 := by
    unfold cX
    exact mul_nonpos_of_nonneg_of_nonpos hq (by nlinarith)
  refine ⟨hq, hi.le, hcx, ?_⟩
  unfold cZ quasiP
  have hsin : 0 < Real.sin (φ-θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hsin
  apply sub_nonpos.mpr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).mpr
  rw [Real.sin_two_mul φ, Real.sin_two_mul θ]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg r) (mul_nonneg hsθ'.le hsφ'.le)) hsin.le]

private theorem angle_eventual_probability_error (r φ : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hφ : 0 < φ) (hφπ : φ < Real.pi/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      |mixedP θ r φ - quasiP θ r φ| ≤ C * θ^2 := by
  let d := r^2 * Real.sin (2*φ)
  have hd : 0 < d := mul_pos (sq_pos_of_pos hr)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  let M : ℝ → ℝ := fun θ => Real.sin (2*θ) + r^2 * Real.sin (2*(φ-θ))
  have hM : Continuous M := by dsimp [M]; fun_prop
  have h0 : M 0 = d := by simp [M,d]
  have hnear : ∀ᶠ θ in 𝓝[>] (0 : ℝ), d/2 < M θ :=
    eventually_nhdsWithin_of_eventually_nhds
      (continuousAt_const.eventually_lt hM.continuousAt (by simp only [h0]; linarith))
  refine ⟨(4/d)*(2 + 4/d), by positivity, ?_⟩
  filter_upwards [hnear, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hφ),
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ)<1))]
    with θ hMθ ht hθφ hθ₁
  have ht : 0 < θ := ht
  have hsθ : 0 < Real.sin (2*θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hMLE : 0 < M θ := lt_trans (by positivity) hMθ
  have hq : 0 < mixedP θ r φ := div_pos hsθ hMLE
  have hsin : Real.sin (2*θ) ≤ 2*θ := by
    simpa only [abs_of_pos hsθ, abs_of_pos (by positivity : 0 < 2*θ)] using
      (Real.abs_sin_le_abs (x := 2*θ))
  have hp_le : quasiP θ r φ ≤ (2/d)*θ := by
    change Real.sin (2*θ) / d ≤ _
    apply (div_le_iff₀ hd).2
    have he : (2 / d * θ) * d = 2*θ := by field_simp [hd.ne'] <;> ring
    rwa [he]
  have hq_le : mixedP θ r φ ≤ (4/d)*θ := by
    change Real.sin (2*θ) / M θ ≤ _
    apply (div_le_iff₀ hMLE).2
    have h := mul_le_mul_of_nonneg_left hMθ.le (by positivity : 0 ≤ (4/d)*θ)
    have he : (4 / d * θ) * (d / 2) = 2*θ := by field_simp [hd.ne'] <;> ring
    rw [he] at h
    exact hsin.trans h
  have hr_le := mixed_ratio_bound θ φ r ht hθφ hφπ hr hr₁
  have he : mixedP θ r φ - quasiP θ r φ =
      -mixedP θ r φ * (quasiP θ r φ / mixedP θ r φ - 1) := by
    field_simp [hq.ne']; ring
  rw [he, abs_mul, abs_neg, abs_of_pos hq]
  calc
    _ ≤ ((4/d)*θ) * (2*θ^2 + 2*quasiP θ r φ) := by
      exact mul_le_mul hq_le hr_le (abs_nonneg _) (by positivity)
    _ ≤ ((4/d)*θ) * ((2+4/d)*θ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hθsq : θ^2 ≤ θ := by nlinarith
      calc
        2*θ^2+2*quasiP θ r φ ≤ 2*θ+2*((2/d)*θ) := by linarith
        _ = _ := by ring
    _ = _ := by ring

end SmallAngleCliffT

noncomputable section
open Matrix Filter Set
open scoped Matrix ComplexConjugate Topology ENNReal

namespace SmallAngleCliffT

private theorem angle_modulus_le (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (r φ : ℝ)
    (hr : 0 < r) (hu : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (r : ℂ) * Complex.exp ((φ : ℂ)*Complex.I)) : r ≤ 1 := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := U
  have h := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
  change V * Vᴴ = 1 at h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  simp only [angle_mul_fin2, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply_eq] at h00
  have hsq : V 0 0 * conj (V 0 0) = (r : ℂ)^2 := by
    change (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * conj ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = _
    rw [hu, map_mul, ← Complex.exp_conj]
    have hconj : conj ((φ : ℂ)*Complex.I) = -((φ : ℂ)*Complex.I) := by simp
    rw [hconj, Complex.conj_ofReal]
    calc
      _ = (r : ℂ)^2 * Complex.exp ((φ : ℂ)*Complex.I + -((φ : ℂ)*Complex.I)) := by
        rw [Complex.exp_add]
        ring
      _ = _ := by simp
  rw [hsq, Complex.mul_conj] at h00
  have hreal := congrArg Complex.re h00
  have hs : r^2 ≤ 1 := by
    simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hreal
    linarith [Complex.normSq_nonneg (V 0 1)]
  nlinarith

private theorem angle_rotU_unitary (φ : ℝ) :
    rotZ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hdiag : rotZ φ = diagonal (fun i : Fin 2 =>
      Complex.exp (if i = 0 then (φ : ℂ)*Complex.I else -((φ : ℂ)*Complex.I))) := by
    ext i j
    rcases angle_fin2 i with rfl | rfl <;> rcases angle_fin2 j with rfl | rfl <;>
      simp [rotZ, Matrix.diagonal_apply]
  rw [hdiag]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (Matrix.diagonal _)ᴴ * Matrix.diagonal _ = _
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_one]
  congr 1
  funext i
  change conj (Complex.exp _) * Complex.exp _ = _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  split_ifs <;> simp

private theorem angle_rot_stabilized (φ : ℝ) (Y : Matrix BellBits BellBits ℂ) :
    QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (rotChannel φ) Y) =
      QAlgorithms.traceNorm Y :=
  angle_kronecker_bound _ (angle_rotU_unitary _) _

private theorem angle_pchannel_eq (θ φ r : ℝ) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hr : 0 ≤ r) (hd : r^2 * Real.sin (2*φ) ≠ 0)
    (hu : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ) * Complex.exp ((φ : ℂ)*Complex.I))
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    rotChannel θ X = (quasiP θ r φ : ℂ) • twirl U X + (cI θ r φ : ℂ) • X +
       (cX θ r φ : ℂ) • (pauliX * X * pauliX) + (cX θ r φ : ℂ) • (pauliY * X * pauliY) +
       (cZ θ r φ : ℂ) • (pauliZ * X * pauliZ) := by
  have hc : lccCCross θ (fun _ : Unit => r) (fun _ => φ) (fun _ => quasiP θ r φ) = 0 := by
    let D := (r : ℂ)^2 * (Real.sin (2*φ) : ℂ)
    have hd' : D ≠ 0 := by dsimp [D]; exact_mod_cast hd
    simp only [lccCCross, Fintype.sum_unique, quasiP, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow]
    change (Real.sin (2*θ) : ℂ)/D * Complex.I * D / 2 -
      Complex.I * (Real.sin (2*θ) : ℂ) / 2 = 0
    field_simp [hd'] <;> ring
  simpa only [Fintype.sum_unique, lccCI, lccCX, lccCZ, cI, cX, cZ] using
    (SmallAngleCliffT.eq_27 θ (fun _ : Unit => U) (fun _ => r) (fun _ => φ)
      (fun _ => quasiP θ r φ) (fun _ => hr) (fun _ => hu) hc X)

private theorem angle_pauli_difference (θ φ r : ℝ) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hr : 0 ≤ r) (hd : r^2 * Real.sin (2*φ) ≠ 0)
    (hu : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ) * Complex.exp ((φ : ℂ)*Complex.I)) :
    let d : BellBits → ℝ := fun i =>
      if i.1 = 0 then if i.2 = 0 then 1-quasiP θ r φ-cI θ r φ else -cX θ r φ
      else if i.2 = 0 then -cZ θ r φ else -cX θ r φ
    (fun X => mixedChannel (quasiP θ r φ) U X - rotChannel θ X) = anglePauliMix d := by
  dsimp only
  funext X
  rw [angle_pchannel_eq θ φ r U hr hd hu X]
  have hX : pauliXᴴ = pauliX := by
    ext i j
    rcases angle_fin2 i with rfl | rfl <;> rcases angle_fin2 j with rfl | rfl <;>
      simp [pauliX, Matrix.conjTranspose_apply]
  have hY : pauliYᴴ = pauliY := by
    ext i j
    rcases angle_fin2 i with rfl | rfl <;> rcases angle_fin2 j with rfl | rfl <;>
      simp [pauliY, Matrix.conjTranspose_apply]
  have hZ : pauliZᴴ = pauliZ := by
    ext i j
    rcases angle_fin2 i with rfl | rfl <;> rcases angle_fin2 j with rfl | rfl <;>
      simp [pauliZ, Matrix.conjTranspose_apply]
  simp [anglePauliMix, Fintype.sum_prod_type, Fin.sum_univ_two, anglePauli,
    mixedChannel, hX, hY, hZ]
  push_cast
  module

private theorem angle_pauli_coeff_norm (θ φ r : ℝ)
    (hp : 0 ≤ quasiP θ r φ) (hi : 0 ≤ cI θ r φ)
    (hx : cX θ r φ ≤ 0) (hz : cZ θ r φ ≤ 0) :
    let d : BellBits → ℝ := fun i =>
      if i.1 = 0 then if i.2 = 0 then 1-quasiP θ r φ-cI θ r φ else -cX θ r φ
      else if i.2 = 0 then -cZ θ r φ else -cX θ r φ
    ∑ i, |d i| = lam θ r φ - 1 := by
  have ht : 1 - quasiP θ r φ - cI θ r φ = 2*cX θ r φ + cZ θ r φ := by
    unfold cI cX cZ
    linear_combination -(Real.sin_sq_add_cos_sq θ) +
      (quasiP θ r φ * r^2) * (Real.sin_sq_add_cos_sq φ)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Prod.fst, Prod.snd, show (1 : Fin 2) ≠ 0 by decide, eq_self, if_true, if_false, lam, abs_of_nonneg hp, abs_of_nonneg hi,
    abs_of_nonpos hx, abs_of_nonpos hz, abs_neg, ht,
    abs_of_nonpos (by linarith : 2*cX θ r φ + cZ θ r φ ≤ 0)]
  linarith

private theorem angle_stab_sub (f g : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix BellBits BellBits ℂ) :
    RandomDimReduction.Channel.stabilize (fun M => f M - g M) Y =
      RandomDimReduction.Channel.stabilize f Y - RandomDimReduction.Channel.stabilize g Y := by
  rfl

private theorem angle_stab_add (f g : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix BellBits BellBits ℂ) :
    RandomDimReduction.Channel.stabilize (fun M => f M + g M) Y =
      RandomDimReduction.Channel.stabilize f Y + RandomDimReduction.Channel.stabilize g Y := by
  rfl

private theorem angle_stab_smul (c : ℂ) (f : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix BellBits BellBits ℂ) :
    RandomDimReduction.Channel.stabilize (fun M => c • f M) Y =
      c • RandomDimReduction.Channel.stabilize f Y := by
  rfl

private theorem angle_twirl_norm (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (r φ : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hu : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ)*Complex.exp ((φ : ℂ)*Complex.I))
    (Y : Matrix BellBits BellBits ℂ) :
    QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (twirl U) Y) ≤
      QAlgorithms.traceNorm Y := by
  have hx := angle_kronecker_bound (anglePauli (0,1)) (angle_pauli_unitary (0,1)) Y
  have hy := angle_kronecker_bound (anglePauli (1,1)) (angle_pauli_unitary (1,1)) Y
  have hX : pauliXᴴ = pauliX := by
    ext i j
    rcases angle_fin2 i with rfl | rfl <;> rcases angle_fin2 j with rfl | rfl <;>
      simp [pauliX, Matrix.conjTranspose_apply]
  have hY : pauliYᴴ = pauliY := by
    ext i j
    rcases angle_fin2 i with rfl | rfl <;> rcases angle_fin2 j with rfl | rfl <;>
      simp [pauliY, Matrix.conjTranspose_apply, Complex.star_def]
  simp [anglePauli, hX] at hx
  simp [anglePauli, hY] at hy
  have ht := funext (lcc_twirl U r φ hu)
  rw [ht, angle_stab_add, angle_stab_smul, angle_stab_smul, angle_stab_add]
  refine (angle_norm_add _ _).trans ?_
  rw [angle_norm_smul, angle_norm_smul, angle_rot_stabilized]
  have hk : 0 ≤ (1-r^2)/2 := by nlinarith
  have hk' : ‖(1-(r : ℂ)^2)/2‖ = (1-r^2)/2 := by
    have he : (1-(r : ℂ)^2)/2 = (((1-r^2)/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
  rw [hk', norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have htriangle := angle_norm_add
    (RandomDimReduction.Channel.stabilize (fun X => pauliX * X * pauliX) Y)
    (RandomDimReduction.Channel.stabilize (fun X => pauliY * X * pauliY) Y)
  rw [hx, hy] at htriangle
  refine (add_le_add_right (mul_le_mul_of_nonneg_left htriangle hk) _).trans ?_
  ring_nf
  exact le_rfl

private theorem angle_stab_change (p q : ℝ) (θ : ℝ)
    (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (Y : Matrix BellBits BellBits ℂ) :
    RandomDimReduction.Channel.stabilize (fun M => mixedChannel q U M - rotChannel θ M) Y -
      RandomDimReduction.Channel.stabilize (fun M => mixedChannel p U M - rotChannel θ M) Y =
      ((q-p : ℝ) : ℂ) • (RandomDimReduction.Channel.stabilize (twirl U) Y - Y) := by
  unfold mixedChannel
  simp only [angle_stab_add, angle_stab_sub, angle_stab_smul, Complex.ofReal_sub, Complex.ofReal_one]
  change _ = ((q : ℂ) - (p : ℂ)) • (_ - _)
  have hs (c : ℂ) :
      RandomDimReduction.Channel.stabilize (HSMul.hSMul c :
        Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) Y = c • Y := rfl
  rw [hs, hs]
  module

end SmallAngleCliffT

namespace SmallAngleCliffT

/-- Proposition 1 (arXiv:2605.31544v2, Appendix F, p. 38): comparison with the mixed approximation
of Kliuchnikov et al. when the under-rotation is the identity. Here `p = quasiP` is the
quasi-probability of the twirled over-rotation (Eq. (40)), `λ = lam` the sampling overhead of the
quasi-probability method (Eq. (41)), `p′ = mixedP` the probability of the over-rotation in the mixed
approximation (Eq. (F4)), and `ε_⋄ = epsDiamond` the diamond-norm error of that approximation
(Eq. (6)).
* (F1) `p/p′ = 1 − O(θ²) + O(p)`, uniformly: there are constants `C₁, C₂` with
  `|p/p′ − 1| ≤ C₁ θ² + C₂ p` for all `0 < θ < φ < π/4` and `0 < r ≤ 1`.
* (F2) `λ − 1 = ε_⋄ − O(θ²)` for every fixed over-rotation `U ∈ SU(2)` with top-left entry
  `r e^{iφ}`, `r > 0`, `0 < φ < π/4`: `(λ − 1) − ε_⋄ = O(θ²)` as `θ → 0⁺`. -/
theorem _root_.solution :
    (∃ C₁ C₂ : ℝ, ∀ θ φ r : ℝ, 0 < θ → θ < φ → φ < Real.pi / 4 → 0 < r → r ≤ 1 →
      |quasiP θ r φ / mixedP θ r φ - 1| ≤ C₁ * θ ^ 2 + C₂ * quasiP θ r φ) ∧
    (∀ (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (r φ : ℝ),
      (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) →
      0 < r → 0 < φ → φ < Real.pi / 4 →
      (fun θ : ℝ => (lam θ r φ - 1) - epsDiamond θ U r φ) =O[𝓝[>] 0] (fun θ : ℝ => θ ^ 2)) := by
  refine ⟨⟨2, 2, ?_⟩, ?_⟩
  · intro θ φ r ht htp hp hr hr₁
    exact mixed_ratio_bound θ φ r ht htp hp hr hr₁
  · intro U r φ hu hr hφ hφπ
    have hr₁ := angle_modulus_le U r φ hr hu
    have hden : r^2 * Real.sin (2*φ) ≠ 0 := ne_of_gt
      (mul_pos (sq_pos_of_pos hr) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    obtain ⟨C,hC,hevent⟩ := angle_eventual_probability_error r φ hr hr₁ hφ hφπ
    apply Asymptotics.IsBigO.of_bound (2*C)
    filter_upwards [hevent, angle_eventual_coeffs r φ hr hr₁ hφ hφπ] with θ hevent hcoeff
    obtain ⟨hp,hi,hx,hz⟩ := hcoeff
    let d : BellBits → ℝ := fun i =>
      if i.1 = 0 then if i.2 = 0 then 1-quasiP θ r φ-cI θ r φ else -cX θ r φ
      else if i.2 = 0 then -cZ θ r φ else -cX θ r φ
    let p := quasiP θ r φ
    let q := mixedP θ r φ
    let f := fun M => mixedChannel q U M - rotChannel θ M
    let g := fun M => mixedChannel p U M - rotChannel θ M
    let D : ℝ := 2*|q-p|
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hg : g = anglePauliMix d := angle_pauli_difference θ φ r U hr.le hden hu
    have hd : (∑ i, |d i|) = lam θ r φ - 1 := angle_pauli_coeff_norm θ φ r hp hi hx hz
    have hnorm (Y : Matrix BellBits BellBits ℂ) (hY : QAlgorithms.traceNorm Y ≤ 1) :
        |QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize f Y) -
          QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize g Y)| ≤ D := by
      refine (angle_norm_diff _ _).trans ?_
      change QAlgorithms.traceNorm
        (RandomDimReduction.Channel.stabilize (fun M => mixedChannel q U M - rotChannel θ M) Y -
         RandomDimReduction.Channel.stabilize (fun M => mixedChannel p U M - rotChannel θ M) Y) ≤ D
      rw [angle_stab_change, angle_norm_smul, Complex.norm_real, Real.norm_eq_abs]
      change _ ≤ 2 * |q-p|
      rw [mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have h := angle_norm_add (RandomDimReduction.Channel.stabilize (twirl U) Y) (-Y)
      rw [← sub_eq_add_neg, ← neg_one_smul ℂ Y, angle_norm_smul, norm_neg, norm_one, one_mul] at h
      linarith [angle_twirl_norm U r φ hr hr₁ hu Y]
    have hl : 0 ≤ lam θ r φ - 1 := by
      rw [← hd]
      positivity
    have h := angle_diamond_bounds f (lam θ r φ-1-D) (lam θ r φ-1+D) (by linarith) ?_ ?_
    · change ‖lam θ r φ-1 - (RandomDimReduction.Channel.diamond f).toReal‖ ≤ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg θ)]
      have habs : |lam θ r φ-1 - (RandomDimReduction.Channel.diamond f).toReal| ≤ D := by
        rw [abs_le]
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      exact habs.trans (by dsimp [D,q,p]; linarith)
    · intro Y hY
      have hclose := (abs_le.mp (hnorm Y hY)).2
      have hle := angle_pauli_norm_bound d Y hY
      rw [← hg, hd] at hle
      linarith
    · have hclose := (abs_le.mp (hnorm angleBell angle_bell_norm.le)).1
      rw [hg, angle_pauli_norm_bell, hd] at hclose
      linarith


end SmallAngleCliffT

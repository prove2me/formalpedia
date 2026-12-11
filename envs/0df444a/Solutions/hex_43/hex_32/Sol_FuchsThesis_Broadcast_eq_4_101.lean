-- Prove2me | solution 1 for FuchsThesis.Broadcast.eq_4_101
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:57:56.933676+00:00
-- url     : https://prove2.me/submissions/a9f0af0d-4937-424f-b715-85dd125b05a5

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Mathlib.Tactic
import Theorems.hex_64.hex_2d.Thm_FuchsThesis_Holevo_eq_3_181
import Definitions.hex_0d.hex_bd.Def_FuchsThesis_Broadcast_IsBroadcast
set_option maxHeartbeats 1500000
section

open Matrix
open scoped ComplexOrder MatrixOrder

private theorem sld_variance_zero {d : Type} [Fintype d] [DecidableEq d]
    (J Z X D : Matrix d d ℂ) (hJ : J.PosSemidef) (hZ : Z.IsHermitian)
    (hX : X.IsHermitian) (hD : (1 / 2 : ℂ) • (J * Z + Z * J) = D)
    (h1 : (D * X).trace = (J * Z * Z).trace)
    (h2 : (J * X * X).trace = (J * Z * Z).trace) :
    (Z - X) * J = 0 ∧ J * (Z - X) = 0 := by
  let W := Z - X
  have hW : W.IsHermitian := hZ.sub hX
  rw [← hD, Matrix.smul_mul, add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul] at h1
  have hv : (W * J * W).trace = 0 := by
    simp only [W, mul_sub, sub_mul, Matrix.trace_sub]
    rw [← trace_mul_cycle J Z Z, ← trace_mul_cycle J Z X, ← trace_mul_cycle J X X]
    linear_combination -2 * h1 + h2
  let S := CFC.sqrt J
  have hS : S.IsHermitian := (CFC.sqrt_nonneg J).posSemidef.isHermitian
  have hSS : S * S = J := CFC.sqrt_mul_sqrt_self _ hJ.nonneg
  have hSW : S * W = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rwa [conjTranspose_mul, hW.eq, hS.eq, ← Matrix.mul_assoc, Matrix.mul_assoc W S, hSS]
  have hJW : J * W = 0 := by rw [← hSS, Matrix.mul_assoc, hSW, mul_zero]
  exact ⟨by simpa only [conjTranspose_mul, hW.eq, hJ.isHermitian.eq, conjTranspose_zero]
      using congrArg conjTranspose hJW, hJW⟩

private theorem sld_two_variances_zero {d : Type} [Fintype d] [DecidableEq d]
    (J Z X Y D : Matrix d d ℂ) (hJ : J.PosSemidef) (hZ : Z.IsHermitian)
    (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hD : (1 / 2 : ℂ) • (J * Z + Z * J) = D)
    (hx1 : (D * X).trace = (J * Z * Z).trace) (hx2 : (J * X * X).trace = (J * Z * Z).trace)
    (hy1 : (D * Y).trace = (J * Z * Z).trace) (hy2 : (J * Y * Y).trace = (J * Z * Z).trace) :
    (X - Y) * J = 0 ∧ J * (X - Y) = 0 := by
  obtain ⟨hlx, hrx⟩ := sld_variance_zero J Z X D hJ hZ hX hD hx1 hx2
  obtain ⟨hly, hry⟩ := sld_variance_zero J Z Y D hJ hZ hY hD hy1 hy2
  have hs : X - Y = (Z - Y) - (Z - X) := by abel
  rw [hs, sub_mul, mul_sub, hlx, hrx, hly, hry, sub_self]
  exact ⟨rfl, rfl⟩
end
section

open Matrix WildeQIT
open scoped Kronecker

private theorem trace_test_right {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (J : Matrix (a × b) (a × b) ℂ) (W : Matrix a a ℂ) :
    (J * (W ⊗ₖ (1 : Matrix b b ℂ))).trace = (partialTraceRight J * W).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, partialTraceRight, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem trace_test_left {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (J : Matrix (a × b) (a × b) ℂ) (W : Matrix b b ℂ) :
    (J * ((1 : Matrix a a ℂ) ⊗ₖ W)).trace = (partialTraceLeft J * W).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, partialTraceLeft, Matrix.of_apply,
    ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
end
section

open Matrix Unitary FuchsThesis.Holevo FuchsThesis.Broadcast WildeQIT
open scoped Kronecker MatrixOrder ComplexOrder

private theorem broadcast_implies_commute {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : IsDensityOperator A) (hB : IsDensityOperator B)
    (hb : IsBroadcast A B) : A * B = B * A := by
  classical
  obtain ⟨k, S, E, U, hS, hE, hU, hfix⟩ := hb
  let c : ℂ := 1/2
  let R := c • (A+B)
  let D := B-A
  let Y := lyapInv R D
  have hm : mixState A B (1/2) = R := by
    ext i j
    simp only [mixState, R, c, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  obtain ⟨_, hY, sld⟩ := eq_3_181 A B hA hB (1/2) (by constructor <;> norm_num)
  rw [hm] at hY sld
  change Y.IsHermitian at hY
  change c • (R * Y + Y * R) = D at sld
  have hR : R.PosSemidef := hm ▸ ((hA.1.smul (by norm_num : (0:ℝ) ≤ 1-1/2)).add
      (hB.1.smul (by norm_num : (0:ℝ) ≤ 1/2)))
  let T := conjStarAlgAut ℂ (Matrix ((n × n) × Fin k) ((n × n) × Fin k) ℂ) ⟨U,hU⟩
  let L := fun X : Matrix n n ℂ => X ⊗ₖ S ⊗ₖ E
  let a := fun X : Matrix n n ℂ => X ⊗ₖ (1 : Matrix n n ℂ) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
  let b := fun X : Matrix n n ℂ => (1 : Matrix n n ℂ) ⊗ₖ X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)
  let J := T (L R)
  let G := T (L D)
  let Z := T (a Y)
  have trT (X : Matrix ((n × n) × Fin k) ((n × n) × Fin k) ℂ) : (T X).trace = X.trace := by
    change (U * X * star U).trace = _
    rw [trace_mul_cycle, Unitary.star_mul_self_of_mem hU, one_mul]
  have trL (X : Matrix n n ℂ) : (L X).trace = X.trace := by simp only [L,trace_kronecker,hS.2,hE.2,mul_one]
  have La (X W : Matrix n n ℂ) : L X * a W = L (X*W) := by
    simp only [L,a,←mul_kronecker_mul,mul_one]
  have aL (W X : Matrix n n ℂ) : a W * L X = L (W*X) := by
    simp only [L,a,←mul_kronecker_mul,one_mul]
  have ha (X W : Matrix n n ℂ) : a X * a W = a (X*W) := by
    simp only [a,←mul_kronecker_mul,mul_one]
  have hb' (X W : Matrix n n ℂ) : b X * b W = b (X*W) := by
    simp only [b,←mul_kronecker_mul,mul_one]
  have hab (X W : Matrix n n ℂ) : a X * b W = b W * a X := by
    simp only [a,b,←mul_kronecker_mul,mul_one,one_mul]
  have aherm : (a Y).IsHermitian := by
    simp only [IsHermitian, a, conjTranspose_kronecker, hY.eq, conjTranspose_one]
  have bherm : (b Y).IsHermitian := by
    simp only [IsHermitian, b, conjTranspose_kronecker, hY.eq, conjTranspose_one]
  have hZ : Z.IsHermitian := aherm.isSelfAdjoint.map T
  have hJ : J.PosSemidef := by
    change (U * (L R) * Uᴴ).PosSemidef
    exact ((hR.kronecker hS.1).kronecker hE.1).mul_mul_conjTranspose_same U
  have liftSld : c • (J * Z + Z * J) = G := by
    change c • (T _ * T _ + T _ * T _) = T _
    rw [← map_mul, ← map_mul, ← map_add, ← map_smul, La, aL]
    apply congrArg T
    rw [← sld]
    simp only [L,add_kronecker,smul_kronecker]
  have trZ : (J * Z * Z).trace = (R * Y * Y).trace := by
    change (T _ * T _ * T _).trace = _
    rw [← map_mul, ← map_mul, trT, La, La, trL]
  have hfix' (X : Matrix n n ℂ) (hx : X ∈ ({A,B} : Set (Matrix n n ℂ))) (W : Matrix n n ℂ) :
      (T (L X) * a W).trace = (X*W).trace ∧ (T (L X) * b W).trace = (X*W).trace := by
    obtain ⟨hxB,hxA⟩ := hfix X hx
    change partialTraceRight (partialTraceRight (T (L X))) = X at hxA
    change partialTraceLeft (partialTraceRight (T (L X))) = X at hxB
    constructor
    · rw [show a W = _ from rfl, trace_test_right, trace_test_right, hxA]
    · rw [show b W = _ from rfl, trace_test_right, trace_test_left, hxB]
  have hfixA := hfix' A (by simp)
  have hfixB := hfix' B (by simp)
  have JL : J = c • (T (L A) + T (L B)) := by
    simp only [J,R,L,smul_kronecker,add_kronecker,map_smul,map_add]
  have hDiff : G = T (L B) - T (L A) := by
    change T (L (B-A)) = _
    rw [← map_sub]
    apply congrArg T
    ext i j
    obtain ⟨⟨a,b⟩,c⟩ := i
    obtain ⟨⟨x,y⟩,z⟩ := j
    simp only [L,Matrix.kronecker_apply,Matrix.sub_apply, sub_mul]
  have moments (W : Matrix n n ℂ) :
      (J * a W).trace = (R*W).trace ∧ (J * b W).trace = (R*W).trace ∧
      (G * a W).trace = (D*W).trace ∧ (G * b W).trace = (D*W).trace := by
    simp only [JL, hDiff, R, D, Matrix.smul_mul, add_mul, sub_mul, trace_smul, trace_add,
      trace_sub, (hfixA W).1, (hfixA W).2, (hfixB W).1, (hfixB W).2, and_self]
  have chi : (D * Y).trace = (R * Y * Y).trace := by
    rw [← sld, Matrix.smul_mul, add_mul, trace_smul, trace_add, smul_eq_mul,
      ← trace_mul_cycle R Y Y]
    change (1/2 : ℂ) * _ = _
    ring
  have hx1 : (G * a Y).trace = (J*Z*Z).trace := (moments Y).2.2.1.trans (chi.trans trZ.symm)
  have hy1 : (G * b Y).trace = (J*Z*Z).trace := (moments Y).2.2.2.trans (chi.trans trZ.symm)
  have hx2 : (J * a Y * a Y).trace = (J*Z*Z).trace := by
    rw [Matrix.mul_assoc, ha, (moments _).1, ←Matrix.mul_assoc, trZ]
  have hy2 : (J * b Y * b Y).trace = (J*Z*Z).trace := by
    rw [Matrix.mul_assoc, hb', (moments _).2.1, ←Matrix.mul_assoc, trZ]
  obtain ⟨hl,hr⟩ := sld_two_variances_zero J Z (a Y) (b Y) G hJ hZ aherm bherm
    liftSld hx1 hx2 hy1 hy2
  rw [sub_mul,sub_eq_zero] at hl
  rw [mul_sub,sub_eq_zero] at hr
  have hRY : R*Y = Y*R := by
    apply ext_iff_trace_mul_right.mpr
    intro W
    calc
      (R * Y * W).trace = (J * a Y * a W).trace := by rw [Matrix.mul_assoc, Matrix.mul_assoc J, ha, (moments _).1]
      _ = (J * b Y * a W).trace := by rw [hr]
      _ = (J * a W * b Y).trace := by rw [Matrix.mul_assoc, Matrix.mul_assoc J, hab]
      _ = (b Y * J * a W).trace := trace_mul_cycle _ _ _
      _ = (a Y * J * a W).trace := by rw [hl]
      _ = (J * a W * a Y).trace := (trace_mul_cycle _ _ _).symm
      _ = (Y * R * W).trace := by rw [Matrix.mul_assoc J, ha, (moments _).1,
          ←Matrix.mul_assoc,trace_mul_cycle R W Y]
  have hD : D = R*Y := by rw [← sld, ←hRY, ← two_smul ℂ, smul_smul]; norm_num [c]
  have hRD : R*D = D*R := by rw [hD,Matrix.mul_assoc,hRY]
  change c • (A+B) * D = D * (c • (A+B)) at hRD
  rw [Matrix.smul_mul, Matrix.mul_smul] at hRD
  have cc : c ≠ 0 := by norm_num [c]
  have hsum := (smul_right_injective _ cc) hRD
  change (A+B)*(B-A) = (B-A)*(A+B) at hsum
  simp only [add_mul, mul_add, sub_mul, mul_sub] at hsum
  ext i j
  have h := congrFun (congrFun hsum i) j
  simp only [Matrix.add_apply,Matrix.sub_apply] at h
  linear_combination h/2
end

open FuchsThesis.Broadcast
open scoped ComplexOrder

theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ0 ρ1 : Matrix n n ℂ)
    (hρ0 : WildeQIT.IsDensityOperator ρ0) (hρ1 : WildeQIT.IsDensityOperator ρ1)
    (hρ0inv : ρ0.PosDef) (hρ1inv : ρ1.PosDef) (hbc : IsBroadcast ρ0 ρ1) :
    ρ0 * ρ1 = ρ1 * ρ0 :=
  broadcast_implies_commute ρ0 ρ1 hρ0 hρ1 hbc

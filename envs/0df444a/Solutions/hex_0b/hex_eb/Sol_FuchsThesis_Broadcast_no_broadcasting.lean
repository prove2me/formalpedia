-- Prove2me | solution 1 for FuchsThesis.Broadcast.no_broadcasting
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T19:59:10.155293+00:00
-- url     : https://prove2.me/submissions/74c2186f-938c-493d-8c6d-7c528e8e3a75

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Mathlib.Tactic
import Theorems.hex_64.hex_2d.Thm_FuchsThesis_Holevo_eq_3_181
import Definitions.hex_0d.hex_bd.Def_FuchsThesis_Broadcast_IsBroadcast
import Theorems.hex_d6.hex_a1.Thm_FuchsThesis_Broadcast_eq_4_55
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Matrix.Spectrum
import Definitions.hex_d7.hex_5e.Def_FuchsThesis_Broadcast_IsClone
import Theorems.hex_a4.hex_78.Thm_FuchsThesis_Broadcast_eq_4_81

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

section
open Matrix FuchsThesis.Broadcast WildeQIT
open scoped Kronecker ComplexOrder MatrixOrder

private theorem commute_implies_broadcast {n : Type} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (hA : IsDensityOperator A) (hB : IsDensityOperator B)
    (hc : A * B = B * A) : IsBroadcast A B := by
  obtain ⟨S,U,hS,hU,hfix⟩ := eq_4_55 A B hA hB hc
  let e : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have he : IsDensityOperator e := ⟨PosSemidef.one, by simp [e,Matrix.trace]⟩
  refine ⟨1,S,e, U ⊗ₖ e,hS,he,?_,?_⟩
  · apply mem_unitaryGroup_iff.mpr
    change U ⊗ₖ e * (U ⊗ₖ e)ᴴ = 1
    rw [conjTranspose_kronecker, ←mul_kronecker_mul, hu]
    simp [e,one_kronecker_one]
  · intro X hX
    have hlift : ∀ W : Matrix (n × n) (n × n) ℂ,
        ancillaProcess (U ⊗ₖ e) e W = U * W * Uᴴ := by
      intro W
      unfold ancillaProcess
      simp only [conjTranspose_kronecker,←mul_kronecker_mul,e,conjTranspose_one,one_mul,mul_one]
      ext i j
      simp [partialTraceRight, kronecker_apply,Matrix.one_apply]
    rw [hlift]
    exact hfix X hX

end

section
open Matrix Unitary WildeQIT FuchsThesis.Broadcast
open scoped Kronecker Matrix ComplexOrder MatrixOrder

private theorem transport_pinv {n : Type} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) (hS : S.IsHermitian) :
    ∃ C : Matrix n n ℂ, C.IsHermitian ∧ S * C = C * S ∧ S * C * S = S ∧ C * S * C = C := by
  classical
  let d : n → ℂ := RCLike.ofReal ∘ hS.eigenvalues
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) hS.eigenvectorUnitary
  let D := diagonal d
  let I := diagonal fun i => (d i)⁻¹
  have hdiag : S = φ D := hS.spectral_theorem
  have hI : IsSelfAdjoint I := by
    apply isHermitian_diagonal_of_self_adjoint
    funext i
    simp [d, Function.comp_def]
  have hcomm : D * I = I * D := (commute_diagonal _ _).eq
  have h1 : D * I * D = D := by
    simp [D, I, diagonal_mul_diagonal]
  have h2 : I * D * I = I := by
    simp [D, I, diagonal_mul_diagonal]
    intro i
    by_cases hi : d i = 0 <;> simp [hi]
  refine ⟨φ I, ?_, ?_, ?_, ?_⟩
  · exact hI.map φ
  · rw [hdiag, ← map_mul, ← map_mul, hcomm]
  · rw [hdiag, ← map_mul, ← map_mul, h1]
  · rw [hdiag, ← map_mul, ← map_mul, h2]

private theorem clone_trace_tensor {a b : Type} [Fintype b] (X : Matrix a a ℂ)
    (Y : Matrix b b ℂ) (hY : Y.trace = 1) : partialTraceRight (X ⊗ₖ Y) = X := by
  ext i j
  change (∑ k, X i j * Y k k) = X i j
  rw [← Finset.mul_sum, show ∑ k, Y k k = 1 from hY, mul_one]

private def switchWires {n f : Type} (e : n ≃ f) : Equiv.Perm ((n × n) × f) where
  toFun x := ((x.1.1, e.symm x.2), e x.1.2)
  invFun x := ((x.1.1, e.symm x.2), e x.1.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem swap_tensor {n f : Type} [Fintype n] [Fintype f] [DecidableEq n] [DecidableEq f]
    (e : n ≃ f) (X Y Z : Matrix n n ℂ) :
    (switchWires e).permMatrix ℂ * ((X ⊗ₖ Y) ⊗ₖ Z.submatrix e.symm e.symm) *
      ((switchWires e).permMatrix ℂ)ᴴ = (X ⊗ₖ Z) ⊗ₖ Y.submatrix e.symm e.symm := by
  rw [Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext ⟨⟨i,j⟩,k⟩ ⟨⟨p,q⟩,r⟩
  change (X i p * Y (e.symm k) (e.symm r)) * Z (e.symm (e j)) (e.symm (e q)) =
    (X i p * Z j q) * Y (e.symm k) (e.symm r)
  simp only [Equiv.symm_apply_apply]
  ring

private theorem controlled_action {m : Type} [Fintype m] [DecidableEq m]
    (P W : Matrix m m ℂ) (hp : P.IsHermitian) (hPP : P*P=P)
    (hw : W ∈ Matrix.unitaryGroup m ℂ) (hwp : W*P = P*W) :
    let V := (1-P) + W*P
    V ∈ Matrix.unitaryGroup m ℂ ∧ ∀ (X : Matrix m m ℂ), X.IsHermitian →
      (P*X = 0 → V*X*Vᴴ = X) ∧ (P*X=X → V*X*Vᴴ = W*X*Wᴴ) := by
  dsimp only
  have hw' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hw
  have hpw : P*Wᴴ = Wᴴ*P := by simpa only [conjTranspose_mul, hp.eq] using congrArg conjTranspose hwp
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change ((1-P)+W*P)ᴴ * ((1-P)+W*P) = 1
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hp.eq]
    have e1 : (1-P)*(1-P) = 1-P := by noncomm_ring [hPP]
    have e2 : (1-P)*(W*P) = 0 := by rw [hwp,sub_mul,one_mul,←mul_assoc,hPP,sub_self]
    have e3 : (P*Wᴴ)*(1-P) = 0 := by rw [hpw,mul_sub,mul_one,mul_assoc,hPP,sub_self]
    have e4 : (P*Wᴴ)*(W*P) = P := by rw [mul_assoc, ← mul_assoc Wᴴ, hw', one_mul, hPP]
    rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]
    abel
  · intro X hx
    constructor
    · intro h
      have : ((1-P)+W*P)*X = X := by simp only [add_mul, sub_mul, one_mul, mul_assoc, h, mul_zero, sub_zero, add_zero]
      rw [this]
      simpa only [conjTranspose_mul, hx.eq] using congrArg conjTranspose this
    · intro h
      have : ((1-P)+W*P)*X = W*X := by simp only [add_mul, sub_mul, one_mul, mul_assoc, h, sub_self, zero_add]
      have hr := congrArg conjTranspose this
      simp only [conjTranspose_mul, hx.eq] at hr
      rw [this, mul_assoc, hr, ← mul_assoc]

private theorem clone_of_pair {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : IsDensityOperator A) (hB : IsDensityOperator B) (h : A=B ∨ A*B=0) : IsClone A B := by
  classical
  rcases h with rfl | hAB
  · refine ⟨1, A, 1, 1, hA, ⟨PosSemidef.one, by simp⟩, one_mem _, ?_⟩
    intro X hX
    have hx : X = A := by simpa using hX
    subst X
    simpa [ancillaProcess] using clone_trace_tensor (A ⊗ₖ A) (1 : Matrix (Fin 1) (Fin 1) ℂ) (by simp)
  obtain ⟨C,hC,hBC,hBCB,hCBC⟩ := transport_pinv B hB.1.isHermitian
  let P := B*C
  have pH : P.IsHermitian := by
    change (B*C)ᴴ = B*C
    rw [conjTranspose_mul,hC.eq,hB.1.isHermitian.eq,←hBC]
  have pB : P*B=B := hBCB
  have pP : P*P=P := by change (B*C)*(B*C)=B*C; rw [← mul_assoc, hBCB]
  have aP : A*P=0 := by change A*(B*C)=0; rw [← mul_assoc,hAB,zero_mul]
  have pA : P*A=0 := by simpa only [conjTranspose_mul,pH.eq,hA.1.isHermitian.eq,conjTranspose_zero] using congrArg conjTranspose aP
  let f := Fin (Fintype.card n)
  let e : n ≃ f := Fintype.equivFin n
  let cv (X : Matrix n n ℂ) := X.submatrix e.symm e.symm
  have cvD (X : Matrix n n ℂ) (hX : IsDensityOperator X) : IsDensityOperator (cv X) := by
    refine ⟨hX.1.submatrix _, ?_⟩
    exact (e.symm.sum_comp fun i => X i i).trans hX.2
  have cv1 : cv 1 = 1 := by
    ext i j
    simp [cv, Matrix.one_apply]
  let W := (switchWires e).permMatrix ℂ
  have hW : W ∈ Matrix.unitaryGroup ((n × n) × f) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change (switchWires e).permMatrix ℂ * ((switchWires e).permMatrix ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  let L (X : Matrix n n ℂ) := (X ⊗ₖ (1 : Matrix n n ℂ)) ⊗ₖ (1 : Matrix f f ℂ)
  let T (X Y Z : Matrix n n ℂ) := (X ⊗ₖ Y) ⊗ₖ cv Z
  have lm (X Y Z J : Matrix n n ℂ) : L X * T Y Z J = T (X*Y) Z J := by
    simp [L,T,← mul_kronecker_mul]
  have lp : L P * L P = L P := by simp [L,← mul_kronecker_mul,pP]
  have lh : (L P).IsHermitian := by
    change (L P)ᴴ = L P
    simp [L,conjTranspose_kronecker,pH.eq]
  have wlp : W*(L P)*Wᴴ = L P := by
    have ht := swap_tensor e P 1 1
    change W * ((P ⊗ₖ (1 : Matrix n n ℂ)) ⊗ₖ cv 1) * Wᴴ = (P ⊗ₖ (1 : Matrix n n ℂ)) ⊗ₖ cv 1 at ht
    rw [cv1] at ht
    exact ht
  have wcomm : W*L P = L P*W := by
    have hh := congrArg (fun D => D*W) wlp
    simpa only [mul_assoc, show Wᴴ*W=1 from Matrix.mem_unitaryGroup_iff'.mp hW, mul_one] using hh
  obtain ⟨hu,action⟩ := controlled_action (L P) W lh lp hW wcomm
  refine ⟨Fintype.card n,A,cv B,(1-L P)+W*L P,hA,cvD B hB,hu,?_⟩
  have th (X : Matrix n n ℂ) (hX : IsDensityOperator X) : (T X A B).IsHermitian := by
    change (T X A B)ᴴ = T X A B
    simp only [T,conjTranspose_kronecker,hX.1.isHermitian.eq,hA.1.isHermitian.eq,(cvD B hB).1.isHermitian.eq]
  intro X hx
  rcases (Set.mem_insert_iff.mp hx) with rfl | h
  · unfold ancillaProcess
    rw [(action (T X X B) (th X hA)).1 (by rw [lm,pA]; simp [T])]
    exact clone_trace_tensor _ _ (cvD B hB).2
  · have hb : X=B := h
    subst X
    unfold ancillaProcess
    rw [(action (T B A B) (th B hB)).2 (by rw [lm,pB])]
    rw [show W*T B A B*Wᴴ = T B B A from swap_tensor e B A B]
    exact clone_trace_tensor _ _ (cvD A hA).2

end

open Matrix FuchsThesis.Broadcast WildeQIT

theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ0 ρ1 : Matrix n n ℂ)
    (hρ0 : WildeQIT.IsDensityOperator ρ0) (hρ1 : WildeQIT.IsDensityOperator ρ1) :
    (IsBroadcast ρ0 ρ1 ↔ ρ0 * ρ1 = ρ1 * ρ0) ∧
    (IsClone ρ0 ρ1 ↔ (ρ0 = ρ1 ∨ ρ0 * ρ1 = 0)) := by
  exact ⟨⟨broadcast_implies_commute ρ0 ρ1 hρ0 hρ1, commute_implies_broadcast ρ0 ρ1 hρ0 hρ1⟩,
    ⟨fun hc => (eq_4_81 ρ0 ρ1 hρ0 hρ1 hc).2.2.2, clone_of_pair ρ0 ρ1 hρ0 hρ1⟩⟩

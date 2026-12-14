-- Prove2me | solution 1 for BeyondKappaQLS.corollary_9
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T10:16:16.339185+00:00
-- url     : https://prove2.me/submissions/5e1a86c9-f939-49a8-9018-5a90c280c3b7

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query
import Definitions.hex_d6.hex_18.Def_BeyondKappaQLS_Augmented

open Matrix BeyondKappaQLS
open scoped Kronecker
set_option maxHeartbeats 1500000

noncomputable section

private def vp_coord {ι J : Type*} [DecidableEq J] (e : ι → J) : Matrix J ι ℂ :=
  Matrix.of fun p i => if p = e i then 1 else 0

private theorem vp_coord_adj_mul {ι J K : Type*} [Fintype J] [DecidableEq J] (e : ι → J)
    (M : Matrix J K ℂ) (i : ι) (j : K) : ((vp_coord e)ᴴ * M) i j = M (e i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [vp_coord]
  · intro x _ hx
    simp [vp_coord, hx]
  · simp

private theorem vp_coord_isometry {ι J : Type*} [DecidableEq ι] [Fintype J] [DecidableEq J]
    (e : ι → J) (he : Function.Injective e) : (vp_coord e)ᴴ * vp_coord e = 1 := by
  ext i j
  rw [vp_coord_adj_mul]
  simp [vp_coord, Matrix.one_apply, he.eq_iff]

private theorem vp_augG0_isometry (N nA : ℕ) [NeZero N] [NeZero nA] :
    (augG0 N nA)ᴴ * augG0 N nA = 1 := by
  let e : Fin N ⊕ Unit → (Fin nA × Fin N) ⊕ (Fin nA × Fin N) :=
    Sum.elim (fun j => Sum.inl (0,j)) (fun _ => Sum.inr (0,0))
  have he : Function.Injective e := by
    intro x y h
    cases x <;> cases y <;> simp_all [e]
  have hJ : augG0 N nA = vp_coord e := by
    ext (_ | _) (_ | _) <;> simp [augG0, vp_coord, e, Prod.ext_iff]
  rw [hJ]
  exact vp_coord_isometry e he

private theorem vp_aug_factor {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ) :
    ∃ F : Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) (Fin N) ℂ, Fᴴ * F = 1 ∧
      ∀ (OA' : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob' : Matrix (Fin N) (Fin N) ℂ),
        augG1adj β OA' Ob' = Fᴴ * Matrix.fromBlocks OA' 0 0 ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob') := by
  let e : Fin N → Fin nA × Fin N := fun i => (0,i)
  let E := vp_coord e
  let s : ℂ := (Real.sqrt (β^2+1) : ℂ)
  let R := Matrix.fromCols ((β : ℂ) • Eᴴ) (-Eᴴ)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  have hE : Eᴴ * E = 1 := vp_coord_isometry e he
  have hR : R * Rᴴ = (((β:ℂ)^2+1) : ℂ) • 1 := by
    dsimp [R]
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, hE, smul_smul, pow_two, add_smul, one_smul]
    rw [← Complex.ofReal_mul]
    rfl
  have hs0r : 0 < Real.sqrt (β^2+1) := Real.sqrt_pos.2 (by positivity)
  have hs0 : s ≠ 0 := by
    change (↑(Real.sqrt (β^2+1)) : ℂ) ≠ 0
    exact_mod_cast hs0r.ne'
  have hs : s^2 = (β:ℂ)^2+1 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ β^2+1 by positivity)
  have hstar : star s⁻¹ = s⁻¹ := by simp [s, Complex.star_def]
  refine ⟨(s⁻¹ • R)ᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hstar,
      Matrix.smul_mul, Matrix.mul_smul, hR, ← hs, smul_smul, smul_smul]
    have hh : s⁻¹ * s⁻¹ * s^2 = 1 := by field_simp
    rw [hh, one_smul]
  · intro OA Ob
    rw [Matrix.conjTranspose_conjTranspose, Matrix.smul_mul]
    unfold augG1adj
    congr 1
    dsimp [R]
    rw [Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.neg_mul]
    have hA : Eᴴ * OA = Matrix.of (fun i q => OA (0,i) q) := by
      ext i j
      exact vp_coord_adj_mul e OA i j
    have hb : Eᴴ * ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob) =
        Matrix.of (fun i (q : Fin nA × Fin N) => if q.1 = 0 then Ob i q.2 else 0) := by
      ext i j
      rw [vp_coord_adj_mul]
      simp [e, Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
    rw [hA,hb]
    rfl

private theorem vp_augG1_isometry {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hA : OA * OAᴴ = 1) (hb : Ob * Obᴴ = 1) :
    (augG1 β OA Ob)ᴴ * augG1 β OA Ob = 1 := by
  let K := (1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob
  have hK : K * Kᴴ = 1 := by
    dsimp [K]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hb, Matrix.one_kronecker_one]
  let D := Matrix.fromBlocks OA 0 0 K
  have hD : D * Dᴴ = 1 := by
    dsimp [D]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      hA,hK,Matrix.fromBlocks_one]
  obtain ⟨F,hF,hfac⟩ := vp_aug_factor (N := N) (nA := nA) β
  unfold augG1
  rw [Matrix.conjTranspose_conjTranspose, show augG1adj β OA Ob = Fᴴ * D from hfac OA Ob,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    (Fᴴ * D) * (Dᴴ * F) = Fᴴ * (D * Dᴴ) * F := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, hF]

private theorem vp_mul_coord {ι J K : Type*} [Fintype J] [DecidableEq J] (e : ι → J)
    (M : Matrix K J ℂ) (i : K) (j : ι) : (M * vp_coord e) i j = M i (e j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [vp_coord]
  · intro x _ hx
    simp [vp_coord, hx]
  · simp

private theorem vp_aug_encodes {N nA : ℕ} [NeZero N] [NeZero nA] (β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ)
    (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, OA (0,i) (0,j) = A i j) (hb : ∀ i, Ob i 0 = b i) :
    augG1adj β OA Ob * augG0 N nA = augMatrix β A b := by
  let L : Matrix (Fin N) (Fin nA × Fin N) ℂ := Matrix.of (fun i q => OA (0,i) q)
  let M : Matrix (Fin N) (Fin nA × Fin N) ℂ := Matrix.of (fun i q => if q.1=0 then Ob i q.2 else 0)
  let e : Fin N → Fin nA × Fin N := fun i => (0,i)
  let k : Unit → Fin nA × Fin N := fun _ => (0,0)
  have hJ : augG0 N nA = Matrix.fromBlocks (vp_coord e) 0 0 (vp_coord k) := by
    unfold augG0
    congr 1
    ext i j
    simp [vp_coord,e,Prod.ext_iff]
  have hL : L * vp_coord e = A := by
    ext i j
    rw [vp_mul_coord]
    exact hA i j
  have hM : M * vp_coord k = Matrix.of (fun i _ => b i) := by
    ext i j
    rw [vp_mul_coord]
    simpa [M,k] using hb i
  rw [hJ]
  change (((Real.sqrt (β ^ 2 + 1) : ℂ))⁻¹ • Matrix.fromCols ((β : ℂ) • L) (-M)) *
      Matrix.fromBlocks (vp_coord e) 0 0 (vp_coord k) = _
  rw [Matrix.smul_mul, Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul,
    Matrix.neg_mul,hL,hM]
  rfl

theorem solution {N nA : ℕ} [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hinst : IsQLSInstance A b OA Ob) (β : ℝ) (hβ : 0 < β) :
    -- isometries and the block encoding of the augmented matrix
    (augG0 N nA)ᴴ * augG0 N nA = 1 ∧ (augG1 β OA Ob)ᴴ * augG1 β OA Ob = 1 ∧
    augG1adj β OA Ob * augG0 N nA = augMatrix β A b ∧
    -- one controlled query to `O_A` and `O_b`
    (∃ F : Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) (Fin N) ℂ, Fᴴ * F = 1 ∧
      ∀ (OA' : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob' : Matrix (Fin N) (Fin N) ℂ),
        augG1adj β OA' Ob' = Fᴴ * Matrix.fromBlocks OA' 0 0 ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob')) ∧
    -- (101), first line
    augG0 N nA *ᵥ augVec 0 1 =
      (((β / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) *
          (1 / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) -
      (((vnorm (BeyondKappaQLS.solution A b) / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) *
          (β / (vnorm (BeyondKappaQLS.solution A b) * Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2))) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) (((-(vnorm (BeyondKappaQLS.solution A b) ^ 2 / β)) : ℝ) : ℂ)) ∧
    -- (101), second line
    augG0 N nA *ᵥ augVec 0 1 =
      (((β / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) *
          (1 / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) -
      ((vnorm (BeyondKappaQLS.solution A b) / Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2) : ℝ) : ℂ) •
        ((augPi0 N nA * augPi1 β OA Ob) *ᵥ
          (((Real.sqrt (β ^ 2 + 1) / (vnorm (BeyondKappaQLS.solution A b) *
              Real.sqrt (vnorm (BeyondKappaQLS.solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
            (augG1 β OA Ob *ᵥ ((A⁻¹)ᴴ *ᵥ BeyondKappaQLS.solution A b)))) ∧
    -- the first term lies in `Im(Π₀) ∩ Ker(Π₁)`
    augPi0 N nA *ᵥ (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) = augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β ∧
    augPi1 β OA Ob *ᵥ (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) = 0 ∧
    -- the two terms are orthogonal (the second lies in `Im(Π₀Π₁)` by its form)
    star (augG0 N nA *ᵥ augVec (BeyondKappaQLS.solution A b) β) ⬝ᵥ
      ((augPi0 N nA * augPi1 β OA Ob) *ᵥ (augG1 β OA Ob *ᵥ ((A⁻¹)ᴴ *ᵥ BeyondKappaQLS.solution A b))) = 0 := by
  classical
  obtain ⟨hA, hA1, hb, hOA, hOb⟩ := hinst
  have hOA' : OA * OAᴴ = 1 := Unitary.mul_star_self_of_mem hOA.1
  have hOb' : Ob * Obᴴ = 1 := Unitary.mul_star_self_of_mem hOb.1
  have hb0 (i : Fin N) : Ob i 0 = b i := by
    have h := congrFun hOb.2 i
    simpa only [ket0, Matrix.mulVec_single_one, Matrix.col_apply] using h
  let J := augG0 N nA
  let B := augG1adj β OA Ob
  let C := augMatrix β A b
  have hJ : Jᴴ * J = 1 := vp_augG0_isometry N nA
  have hB : B * Bᴴ = 1 := by
    simpa only [augG1, Matrix.conjTranspose_conjTranspose] using vp_augG1_isometry β OA Ob hOA' hOb'
  have hC : B * J = C := vp_aug_encodes β A b OA Ob hOA.2 hb0
  have hfac := vp_aug_factor (N := N) (nA := nA) β
  let x := BeyondKappaQLS.solution A b
  let n := vnorm x
  let D : ℝ := n^2+β^2
  let d := Real.sqrt D
  let s := Real.sqrt (β^2+1)
  have hAx : A *ᵥ x = b := by
    rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
  have hxn : x ≠ 0 := by
    intro hx
    rw [hx, mulVec_zero] at hAx
    rw [← hAx] at hb
    simp [vnorm] at hb
  have hn : 0 < n := by
    change 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin N))‖
    simpa using hxn
  have hD : 0 < D := by dsimp [D]; positivity
  have hd0 : 0 < d := Real.sqrt_pos.mpr hD
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hd : d^2 = D := Real.sq_sqrt hD.le
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  let q := augVec x (β:ℂ)
  let r := augVec x ((-(n^2/β):ℝ):ℂ)
  let y := (A⁻¹)ᴴ *ᵥ x
  let c : ℂ := ((β/D : ℝ):ℂ)
  have hc0 : (((β/d)*(1/d):ℝ):ℂ) = c := by
    dsimp [c]
    rw [div_mul_div_comm, mul_one, ← pow_two, hd]
  have hc1 : (((n/d)*(β/(n*d)):ℝ):ℂ) = c := by
    dsimp [c]; congr 1
    rw [div_mul_div_comm]
    have hd2 : d * (n*d) = n * D := by rw [← hd]; ring
    rw [hd2, mul_div_mul_left _ _ hn.ne']
  have hc2r : (n/d) * (s/(n*d)) * (β/s) = β/D := by
    rw [div_mul_div_comm, div_mul_div_comm]
    have h : d * (n*d) * s = (n*s) * D := by rw [← hd]; ring
    rw [h, show n*s*β = (n*s)*β from rfl, mul_div_mul_left _ _ (mul_ne_zero hn.ne' hs0.ne')]
  have hc2 : ((n/d:ℝ):ℂ) * ((s/(n*d):ℝ):ℂ) * ((β:ℂ)/(s:ℂ)) = c := by
    dsimp [c]
    exact_mod_cast hc2r
  have hsmall : augVec (0 : Fin N → ℂ) 1 = c • q - c • r := by
    funext i
    cases i with
    | inl i => simp [q,r,augVec]
    | inr u =>
      change (1:ℂ) = c * (β:ℂ) - c * (((-(n^2/β)):ℝ):ℂ)
      dsimp [c]
      have hh : (1:ℝ) = (β/D)*β - (β/D)*(-(n^2/β)) := by
        field_simp [hβ.ne',hD.ne']; dsimp [D]; ring
      exact_mod_cast hh
  have hfirst : J *ᵥ augVec 0 1 = c • (J *ᵥ q) - c • (J *ᵥ r) := by
    rw [hsmall, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hzero : C *ᵥ q = 0 := by
    change (((s : ℂ))⁻¹ • Matrix.fromCols ((β : ℂ) • A) (Matrix.of fun i (_ : Unit) => -b i)) *ᵥ
      Sum.elim x (fun _ => (β:ℂ)) = _
    rw [Matrix.smul_mulVec, Matrix.fromCols_mulVec_sumElim, Matrix.smul_mulVec, hAx]
    have hz : (Matrix.of fun i (_ : Unit) => -b i) *ᵥ (fun _ : Unit => (β:ℂ)) = -(β:ℂ) • b := by
      funext i
      simp [Matrix.mulVec,dotProduct,mul_comm]
    rw [hz, neg_smul, add_neg_cancel, smul_zero]
  have hAy : Aᴴ *ᵥ y = x := by
    change Aᴴ *ᵥ ((A⁻¹)ᴴ *ᵥ x) = x
    rw [mulVec_mulVec, ← Matrix.conjTranspose_mul,
      A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hA), Matrix.conjTranspose_one, one_mulVec]
  have hinner : star b ⬝ᵥ y = (n : ℂ)^2 := by
    rw [← hAx, star_mulVec, ← dotProduct_mulVec, hAy, dotProduct_comm,
      ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K]
    rfl
  have hCy : Cᴴ *ᵥ y = ((β:ℂ)/(s:ℂ)) • r := by
    change ((s:ℂ)⁻¹ • Matrix.fromCols ((β:ℂ) • A) (Matrix.of fun i (_ : Unit) => -b i))ᴴ *ᵥ y = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.smul_mulVec, Matrix.fromRows_mulVec,
      Matrix.smul_mulVec, hAy]
    funext i
    cases i with
    | inl i =>
      change star ((s:ℂ)⁻¹) * (star (β:ℂ) * x i) = ((β:ℂ)/(s:ℂ))*x i
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      ring
    | inr i =>
      have hh : ((Matrix.of fun j (_ : Unit) => -b j)ᴴ *ᵥ y) i = -(n:ℂ)^2 := by
        rw [← hinner]
        simp [Matrix.mulVec,dotProduct, Finset.sum_neg_distrib]
      change star ((s:ℂ)⁻¹) * (((Matrix.of fun j (_ : Unit) => -b j)ᴴ *ᵥ y) i) =
        ((β:ℂ)/(s:ℂ)) * (((-(n^2/β)):ℝ):ℂ)
      rw [hh]
      have hβC : (β:ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_pow]
      field_simp
  let P := augPi0 N nA
  let Q := augPi1 β OA Ob
  have hmap : (P*Q) *ᵥ (Bᴴ *ᵥ y) = ((β:ℂ)/(s:ℂ)) • (J *ᵥ r) := by
    change ((J*Jᴴ)*(Bᴴ*B)) *ᵥ (Bᴴ *ᵥ y) = _
    rw [mulVec_mulVec]
    have H : J*Jᴴ*(Bᴴ*B)*Bᴴ = J*Cᴴ := by
      rw [← hC, Matrix.conjTranspose_mul]
      calc
        J*Jᴴ*(Bᴴ*B)*Bᴴ = (J*Jᴴ)*Bᴴ*(B*Bᴴ) := by simp [Matrix.mul_assoc]
        _ = J*(Jᴴ*Bᴴ) := by rw [hB, Matrix.mul_one, Matrix.mul_assoc]
    rw [H, ← mulVec_mulVec, hCy, Matrix.mulVec_smul]
  have hP : P *ᵥ (J *ᵥ q) = J *ᵥ q := by
    change (J*Jᴴ) *ᵥ (J *ᵥ q) = _
    rw [mulVec_mulVec, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hQ : Q *ᵥ (J *ᵥ q) = 0 := by
    change (Bᴴ*B) *ᵥ (J *ᵥ q) = _
    rw [mulVec_mulVec, Matrix.mul_assoc, hC, ← mulVec_mulVec, hzero, mulVec_zero]
  have hort : star (J *ᵥ q) ⬝ᵥ ((P*Q) *ᵥ (Bᴴ *ᵥ y)) = 0 := by
    rw [hmap, dotProduct_smul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hJ, one_mulVec]
    have hh : star q ⬝ᵥ (Cᴴ *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, ← star_mulVec, hzero]
      simp
    rw [hCy, dotProduct_smul] at hh
    exact hh
  refine ⟨hJ,?_,hC,hfac,?_,?_,hP,hQ,hort⟩
  · simpa only [augG1, Matrix.conjTranspose_conjTranspose] using hB
  · change J *ᵥ augVec 0 1 = (((β/d)*(1/d):ℝ):ℂ) • (J *ᵥ q) -
      (((n/d)*(β/(n*d)):ℝ):ℂ) • (J *ᵥ r)
    rwa [hc0,hc1]
  · change J *ᵥ augVec 0 1 = (((β/d)*(1/d):ℝ):ℂ) • (J *ᵥ q) -
      ((n/d:ℝ):ℂ) • ((P*Q) *ᵥ (((s/(n*d):ℝ):ℂ) • (Bᴴ *ᵥ y)))
    rw [hc0, Matrix.mulVec_smul, hmap, smul_smul, smul_smul, hc2]
    exact hfirst

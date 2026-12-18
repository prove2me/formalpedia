-- Prove2me | solution 1 for AmortChanDiv.proposition_43
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:47:07.553198+00:00
-- url     : https://prove2.me/submissions/13f4dcbc-e25b-4788-b933-0dfdf02ffbc4

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

open AmortChanDiv
open RegChannelRenyi (IsCPTP IsDensity idTensor adjointMap traceNorm msqrt)

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private lemma idTensor_isCPTP {r : Type} [Fintype r] [DecidableEq r]
    {N : MatrixMap a b ℂ} (hN : IsCPTP N) : IsCPTP (idTensor r N) :=
  ⟨IsCompletelyPositive.kron IsCompletelyPositive.id hN.1,
   IsTracePreserving.kron IsTracePreserving.id hN.2⟩

private lemma isDensity_map {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) {ρ : Matrix c c ℂ} (hρ : IsDensity ρ) :
    IsDensity (Φ ρ) :=
  ⟨hΦ.1.IsPositive hρ.1, (hΦ.2 ρ).trans hρ.2⟩

private lemma psd_trace_mul_re_nonneg {d : Type} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let HA : HermitianMat d ℂ := ⟨A, hA.isHermitian⟩
  let HB : HermitianMat d ℂ := ⟨B, hB.isHermitian⟩
  have h := HermitianMat.inner_ge_zero
    (HermitianMat.zero_le_iff (A := HA) |>.mpr hA)
    (HermitianMat.zero_le_iff (A := HB) |>.mpr hB)
  rw [HermitianMat.inner_eq_re_trace] at h
  exact h

private lemma map_conjTranspose_of_isHP {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hHP : Φ.IsHermitianPreserving) (A : Matrix c c ℂ) :
    Φ (Aᴴ) = (Φ A)ᴴ := by
  let H₁ : Matrix c c ℂ := ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ)
  let H₂ : Matrix c c ℂ := ((-Complex.I / 2 : ℂ)) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := by
    ext i j
    simp [H₁, Matrix.conjTranspose_apply, add_comm]
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp [H₂, Matrix.conjTranspose_apply, Complex.conj_I]
    ring
  have hA_eq : A = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hAc_eq : Aᴴ = H₁ - Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have h1 : Φ H₁ = (Φ H₁)ᴴ := (hHP hH₁).eq.symm
  have h2 : Φ H₂ = (Φ H₂)ᴴ := (hHP hH₂).eq.symm
  calc Φ (Aᴴ) = Φ (H₁ - Complex.I • H₂) := by rw [hAc_eq]
    _ = Φ H₁ - Complex.I • Φ H₂ := by simp only [map_sub, map_smul]
    _ = (Φ H₁)ᴴ - Complex.I • (Φ H₂)ᴴ := by rw [← h1, ← h2]
    _ = (Φ H₁ + Complex.I • Φ H₂)ᴴ := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_I, neg_smul, sub_eq_add_neg]
    _ = (Φ A)ᴴ := by rw [hA_eq]; simp only [map_add, map_smul]

private lemma adjointMap_one {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) :
    adjointMap Φ (1 : Matrix d d ℂ) = 1 := by
  ext i j
  simp only [adjointMap, Matrix.of_apply, Matrix.one_apply]
  trans star ((Φ (Matrix.single i j 1)).trace)
  · simp only [Matrix.trace, Matrix.diag_apply, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · rw [hΦ.2 (Matrix.single i j 1)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.single]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.of_apply]
    · simp [Matrix.of_apply, hij, Ne.symm hij]

private lemma adjointMap_sub {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap c d ℂ) (Y₁ Y₂ : Matrix d d ℂ) :
    adjointMap Φ (Y₁ - Y₂) = adjointMap Φ Y₁ - adjointMap Φ Y₂ := by
  ext i j
  simp only [adjointMap, Matrix.of_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma adjointMap_add {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap c d ℂ) (Y₁ Y₂ : Matrix d d ℂ) :
    adjointMap Φ (Y₁ + Y₂) = adjointMap Φ Y₁ + adjointMap Φ Y₂ := by
  ext i j
  simp only [adjointMap, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma adjointMap_smul_real {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap c d ℂ) (r : ℝ) (Y : Matrix d d ℂ) :
    adjointMap Φ (r • Y) = r • adjointMap Φ Y := by
  ext i j
  simp only [adjointMap, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma adjointMap_hermitian {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) {Y : Matrix d d ℂ} (hY : Y.IsHermitian) :
    (adjointMap Φ Y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, adjointMap, Matrix.of_apply, star_sum, star_mul',
    star_star]
  have hconj := map_conjTranspose_of_isHP hΦ.1.IsPositive.IsHermitianPreserving
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  have h1 : (Matrix.single j i (1 : ℂ))ᴴ = Matrix.single i j 1 := by
    ext p q
    simp [Matrix.single, Matrix.conjTranspose_apply, and_comm]
  have h2 : Φ (Matrix.single j i 1) k l = star (Φ (Matrix.single i j 1) l k) := by
    have := congrArg (fun M => M k l) (hconj (Matrix.single i j 1))
    rw [← h1] at this
    simpa [Matrix.conjTranspose_apply] using this
  have h3 : star (Y k l) = Y l k := congrArg (fun M => M l k) hY
  rw [h2, h3, mul_comm]

private lemma adjointMap_trace {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) (Y : Matrix d d ℂ) {X : Matrix c c ℂ}
    (hX : X.IsHermitian) :
    (adjointMap Φ Y * X).trace = (Y * Φ X).trace := by
  have hHP := hΦ.1.IsPositive.IsHermitianPreserving
  have hΦX : (Φ X).IsHermitian := hHP hX
  have hX_expand : X = ∑ i : c, ∑ j : c, X i j • Matrix.single i j (1 : ℂ) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul, Matrix.of_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hjq; simp [hjq]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro i _ hip; simp [hip]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hΦX_expand : Φ X = ∑ i : c, ∑ j : c, X i j • Φ (Matrix.single i j (1 : ℂ)) := by
    conv_lhs => rw [hX_expand]
    simp only [map_sum, map_smul]
  calc (adjointMap Φ Y * X).trace
      = ∑ i, ∑ j, (adjointMap Φ Y) i j * X j i := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = ∑ i, ∑ j, (∑ k, ∑ l, star (Φ (Matrix.single i j 1) k l) * Y k l) * X j i := rfl
    _ = ∑ i, ∑ j, ∑ k, ∑ l, star (Φ (Matrix.single i j 1) k l) * Y k l * X j i := by
        simp_rw [Finset.sum_mul]
    _ = ∑ k, ∑ l, ∑ i, ∑ j, Y k l * (X j i * star (Φ (Matrix.single i j 1) k l)) := by
        calc ∑ i, ∑ j, ∑ k, ∑ l, star (Φ (Matrix.single i j 1) k l) * Y k l * X j i
            = ∑ p : c × c, ∑ q : d × d,
                star (Φ (Matrix.single p.1 p.2 1) q.1 q.2) * Y q.1 q.2 * X p.2 p.1 := by
              simp [Fintype.sum_prod_type]
          _ = ∑ q : d × d, ∑ p : c × c,
                Y q.1 q.2 * (X p.2 p.1 * star (Φ (Matrix.single p.1 p.2 1) q.1 q.2)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
              ring
          _ = ∑ k, ∑ l, ∑ i, ∑ j, Y k l * (X j i * star (Φ (Matrix.single i j 1) k l)) := by
              simp [Fintype.sum_prod_type]
    _ = ∑ k, ∑ l, Y k l * (∑ i, ∑ j, X j i * star (Φ (Matrix.single i j 1) k l)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp_rw [Finset.mul_sum]
    _ = ∑ k, ∑ l, Y k l * (Φ X) l k := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1
        have hlk : (Φ X) l k = star ((Φ X) k l) := (congrArg (fun M => M l k) hΦX).symm
        rw [hlk, hΦX_expand]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji : star (X i j) = X j i := congrArg (fun M => M j i) hX
        rw [hji]
    _ = (Y * Φ X).trace := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private lemma adjointMap_posSemidef {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) {Y : Matrix d d ℂ} (hY : Y.PosSemidef) :
    (adjointMap Φ Y).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hAdjH := adjointMap_hermitian hΦ hY.isHermitian
  refine ⟨hAdjH, fun v => ?_⟩
  have hvm_psd : (Matrix.vecMulVec v (star v)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · have hdot : star w ⬝ᵥ Matrix.vecMulVec v (star v) *ᵥ w =
          star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hdot]
      exact star_mul_self_nonneg _
  have hΦv_psd : (Φ (Matrix.vecMulVec v (star v))).PosSemidef := hΦ.1.IsPositive hvm_psd
  have htr_eq : star v ⬝ᵥ (adjointMap Φ Y) *ᵥ v = (adjointMap Φ Y * Matrix.vecMulVec v (star v)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [htr_eq, adjointMap_trace hΦ Y hvm_psd.isHermitian]
  have hre : 0 ≤ (Y * Φ (Matrix.vecMulVec v (star v))).trace.re := psd_trace_mul_re_nonneg hY hΦv_psd
  have him : (Y * Φ (Matrix.vecMulVec v (star v))).trace.im = 0 := by
    rw [← adjointMap_trace hΦ Y hvm_psd.isHermitian, ← htr_eq]
    have hconj_eq : star (star v ⬝ᵥ (adjointMap Φ Y) *ᵥ v) = star v ⬝ᵥ (adjointMap Φ Y) *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star (adjointMap Φ Y j i) = adjointMap Φ Y i j := congrArg (fun M => M i j) hAdjH
      rw [hij]
      ring
    exact Complex.conj_eq_iff_im.mp hconj_eq
  exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

-- Trace norm helpers for α = 1
private lemma traceNorm_hermitian_eq_cfc_abs {d : Type} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    traceNorm X = (cfc (fun x : ℝ => |x|) X).trace.re := by
  rw [traceNorm, msqrt]
  have hsq : Xᴴ * X = cfc (fun x : ℝ => x * x) X := by
    rw [hX.eq]
    have hc := cfc_mul (R := ℝ) (fun x : ℝ => x) (fun x : ℝ => x) X
      (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)
    rw [show (fun x : ℝ => x) = _root_.id from rfl, cfc_id ℝ X] at hc
    exact hc.symm
  rw [hsq, ← cfc_comp' (R := ℝ) Real.sqrt (fun x : ℝ => x * x) X
    (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)]
  simp only [Real.sqrt_mul_self_eq_abs]

private lemma traceNorm_hermitian_eq_posPart_negPart {d : Type} [Fintype d] [DecidableEq d]
    (XH : HermitianMat d ℂ) :
    traceNorm XH.mat = XH⁺.trace + XH⁻.trace := by
  rw [traceNorm_hermitian_eq_cfc_abs XH.H, ← HermitianMat.trace_add,
    HermitianMat.posPart_eq_cfc_max, HermitianMat.negPart_eq_cfc_min]
  have h_eq : (XH.cfc (fun x => x ⊔ 0) + XH.cfc (fun x => -x ⊔ 0)).mat =
      cfc (fun x : ℝ => |x|) XH.mat := by
    simp only [HermitianMat.mat_add, HermitianMat.mat_cfc]
    rw [← cfc_add (f := fun x : ℝ => x ⊔ 0) (g := fun x : ℝ => -x ⊔ 0) (a := XH.mat)
      (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)]
    congr 1
    ext x
    simp [abs_eq_max_neg]
  rw [HermitianMat.trace_eq_re_trace, h_eq]
  rfl

private lemma inner_le_traceNorm_of_contraction {d : Type} [Fintype d] [DecidableEq d]
    (H XH : HermitianMat d ℂ) (h1 : 0 ≤ 1 - H) (h2 : 0 ≤ 1 + H) :
    inner ℝ H XH ≤ traceNorm XH.mat := by
  rw [traceNorm_hermitian_eq_posPart_negPart]
  have hdecomp : XH = XH⁺ - XH⁻ := XH.posPart_add_negPart.symm
  have hinner : inner ℝ H XH = inner ℝ H XH⁺ - inner ℝ H XH⁻ := by
    conv_lhs => rw [hdecomp]
    exact inner_sub_right H XH⁺ XH⁻
  have h_one_inner : ∀ Y : HermitianMat d ℂ, inner ℝ (1 : HermitianMat d ℂ) Y = Y.trace := by
    intro Y
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.mat_one, Matrix.one_mul,
      ← HermitianMat.trace_eq_re_trace]
  have h_pos : inner ℝ H XH⁺ ≤ XH⁺.trace := by
    have h0 := HermitianMat.inner_ge_zero h1 XH.posPart_nonneg
    rw [inner_sub_left, h_one_inner] at h0
    linarith
  have h_neg : -inner ℝ H XH⁻ ≤ XH⁻.trace := by
    have h0 := HermitianMat.inner_ge_zero h2 XH.negPart_nonneg
    rw [inner_add_left, h_one_inner] at h0
    linarith
  linarith

private lemma traceNorm_hermitian_eq_inner_sign {d : Type} [Fintype d] [DecidableEq d]
    (XH : HermitianMat d ℂ) :
    ∃ H : HermitianMat d ℂ, 0 ≤ 1 - H ∧ 0 ≤ 1 + H ∧ traceNorm XH.mat = inner ℝ H XH := by
  let H : HermitianMat d ℂ := XH.cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1)
  have h1_cfc : (1 : HermitianMat d ℂ) = XH.cfc (fun _ => 1) := by
    ext1
    simp [HermitianMat.mat_cfc, cfc_const_one ℝ XH.mat]
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [h1_cfc]
    have hsub : XH.cfc (fun _ => (1 : ℝ)) - H =
        XH.cfc (fun x => (1 : ℝ) - if 0 ≤ x then (1 : ℝ) else -1) := by
      ext1
      simp only [H, HermitianMat.mat_sub, HermitianMat.mat_cfc]
      rw [← cfc_sub (f := fun _ => (1 : ℝ)) (g := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1)
        (a := XH.mat) (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)]
    rw [hsub, HermitianMat.cfc_nonneg_iff]
    intro i; split_ifs <;> norm_num
  · rw [h1_cfc]
    have hadd : XH.cfc (fun _ => (1 : ℝ)) + H =
        XH.cfc (fun x => (1 : ℝ) + if 0 ≤ x then (1 : ℝ) else -1) := by
      ext1
      simp only [H, HermitianMat.mat_add, HermitianMat.mat_cfc]
      rw [← cfc_add (f := fun _ => (1 : ℝ)) (g := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1)
        (a := XH.mat) (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)]
    rw [hadd, HermitianMat.cfc_nonneg_iff]
    intro i; split_ifs <;> norm_num
  · rw [traceNorm_hermitian_eq_cfc_abs XH.H, HermitianMat.inner_eq_re_trace]
    have hmul : H.mat * XH.mat = cfc (fun x : ℝ => |x|) XH.mat := by
      simp only [H, HermitianMat.mat_cfc]
      conv_lhs => rhs; rw [← cfc_id ℝ XH.mat]
      rw [← cfc_mul (f := fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) (g := _root_.id) (a := XH.mat)
        (HermitianMat.continuousOn_finite _ _) (HermitianMat.continuousOn_finite _ _)]
      congr 1
      ext x
      dsimp
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    rw [hmul]
    rfl

private lemma traceNorm_add_le {d : Type} [Fintype d] [DecidableEq d]
    {X Y : Matrix d d ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  let XH : HermitianMat d ℂ := ⟨X, hX⟩
  let YH : HermitianMat d ℂ := ⟨Y, hY⟩
  obtain ⟨H, h1, h2, h_eq⟩ := traceNorm_hermitian_eq_inner_sign (XH + YH)
  rw [show (XH + YH).mat = X + Y from rfl] at h_eq
  rw [h_eq, inner_add_right]
  exact add_le_add (inner_le_traceNorm_of_contraction H XH h1 h2)
    (inner_le_traceNorm_of_contraction H YH h1 h2)

private lemma traceNorm_map_le {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) {X : Matrix c c ℂ} (hX : X.IsHermitian) :
    traceNorm (Φ X) ≤ traceNorm X := by
  let XH : HermitianMat c ℂ := ⟨X, hX⟩
  let ΦXH : HermitianMat d ℂ := ⟨Φ X, hΦ.1.IsPositive.IsHermitianPreserving hX⟩
  obtain ⟨H, h1, h2, h_eq⟩ := traceNorm_hermitian_eq_inner_sign ΦXH
  let H' : HermitianMat c ℂ := ⟨adjointMap Φ H.mat, adjointMap_hermitian hΦ H.H⟩
  have h1' : 0 ≤ 1 - H' := by
    rw [HermitianMat.zero_le_iff]
    have heq : (1 - H').mat = adjointMap Φ (1 - H).mat := by
      change (1 : Matrix c c ℂ) - adjointMap Φ H.mat = adjointMap Φ ((1 : Matrix d d ℂ) - H.mat)
      rw [adjointMap_sub, adjointMap_one hΦ]
    rw [heq]
    exact adjointMap_posSemidef hΦ (HermitianMat.zero_le_iff.mp h1)
  have h2' : 0 ≤ 1 + H' := by
    rw [HermitianMat.zero_le_iff]
    have heq : (1 + H').mat = adjointMap Φ (1 + H).mat := by
      change (1 : Matrix c c ℂ) + adjointMap Φ H.mat = adjointMap Φ ((1 : Matrix d d ℂ) + H.mat)
      rw [adjointMap_add, adjointMap_one hΦ]
    rw [heq]
    exact adjointMap_posSemidef hΦ (HermitianMat.zero_le_iff.mp h2)
  have h_inner_eq : inner ℝ H ΦXH = inner ℝ H' XH := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    exact congrArg Complex.re (adjointMap_trace hΦ H.mat hX).symm
  rw [show ΦXH.mat = Φ X from rfl] at h_eq
  rw [h_eq, h_inner_eq]
  exact inner_le_traceNorm_of_contraction H' XH h1' h2'

-- supAlpha helpers for α > 1
private lemma supAlpha_mem_ineq {d : Type} [Fintype d] [DecidableEq d]
    {α : ℝ} (hα : 1 < α) {Λ ρ : Matrix d d ℂ}
    (h1 : (Λ - α⁻¹ • (1 : Matrix d d ℂ)).PosSemidef)
    (h2 : ((1 : Matrix d d ℂ) - Λ).PosSemidef)
    (hρ : IsDensity ρ) :
    α⁻¹ ≤ (Λ * ρ).trace.re ∧ (Λ * ρ).trace.re ≤ 1 := by
  constructor
  · have htr := psd_trace_mul_re_nonneg h1 hρ.1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hρ.2, Complex.real_smul] at htr
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      sub_nonneg] at htr
    simpa using htr
  · have htr := psd_trace_mul_re_nonneg h2 hρ.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.2] at htr
    simp only [Complex.sub_re, Complex.one_re, sub_nonneg] at htr
    exact htr

private lemma supAlpha_bounds {d : Type} [Fintype d] [DecidableEq d]
    {α : ℝ} (hα : 1 < α) {ρ σ : Matrix d d ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    1 ≤ supAlpha α ρ σ ∧ supAlpha α ρ σ ≤ α ∧
    BddAbove ((fun Λ : Matrix d d ℂ => (Λ * ρ).trace.re / (Λ * σ).trace.re) ''
      {Λ | (Λ - α⁻¹ • (1 : Matrix d d ℂ)).PosSemidef ∧ ((1 : Matrix d d ℂ) - Λ).PosSemidef}) := by
  let S : Set (Matrix d d ℂ) :=
    {Λ | (Λ - α⁻¹ • (1 : Matrix d d ℂ)).PosSemidef ∧ ((1 : Matrix d d ℂ) - Λ).PosSemidef}
  have h1S : (1 : Matrix d d ℂ) ∈ S := by
    refine ⟨?_, ?_⟩
    · have hsub : (1 : Matrix d d ℂ) - α⁻¹ • (1 : Matrix d d ℂ) = (1 - α⁻¹) • (1 : Matrix d d ℂ) := by
        rw [sub_smul, one_smul]
      rw [hsub]
      have hpos : 0 ≤ 1 - α⁻¹ := by
        have : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hα)
        linarith
      exact Matrix.PosSemidef.one.smul hpos
    · simpa using Matrix.PosSemidef.zero
  have hne : ((fun Λ : Matrix d d ℂ => (Λ * ρ).trace.re / (Λ * σ).trace.re) '' S).Nonempty :=
    ⟨1, 1, h1S, by simp [hρ.2, hσ.2]⟩
  have hbdd : BddAbove ((fun Λ : Matrix d d ℂ => (Λ * ρ).trace.re / (Λ * σ).trace.re) '' S) := by
    refine ⟨α, ?_⟩
    rintro y ⟨Λ, ⟨hΛ1, hΛ2⟩, rfl⟩
    dsimp only
    have hρb := (supAlpha_mem_ineq hα hΛ1 hΛ2 hρ).2
    have hσb := (supAlpha_mem_ineq hα hΛ1 hΛ2 hσ).1
    have hαpos : 0 < α := by linarith
    have hσpos : 0 < (Λ * σ).trace.re := lt_of_lt_of_le (inv_pos.mpr hαpos) hσb
    rw [div_le_iff₀ hσpos]
    calc (Λ * ρ).trace.re ≤ 1 := hρb
      _ = α * α⁻¹ := (mul_inv_cancel₀ (ne_of_gt hαpos)).symm
      _ ≤ α * (Λ * σ).trace.re := mul_le_mul_of_nonneg_left hσb (le_of_lt hαpos)
  refine ⟨?_, ?_, hbdd⟩
  · have h1_mem : (1 : ℝ) ∈ (fun Λ : Matrix d d ℂ => (Λ * ρ).trace.re / (Λ * σ).trace.re) '' S :=
      ⟨1, h1S, by simp [hρ.2, hσ.2]⟩
    exact le_csSup hbdd h1_mem
  · exact csSup_le hne fun y ⟨Λ, ⟨hΛ1, hΛ2⟩, hy⟩ => by
      rw [← hy]
      have hρb := (supAlpha_mem_ineq hα hΛ1 hΛ2 hρ).2
      have hσb := (supAlpha_mem_ineq hα hΛ1 hΛ2 hσ).1
      have hαpos : 0 < α := by linarith
      have hσpos : 0 < (Λ * σ).trace.re := lt_of_lt_of_le (inv_pos.mpr hαpos) hσb
      rw [div_le_iff₀ hσpos]
      calc (Λ * ρ).trace.re ≤ 1 := hρb
        _ = α * α⁻¹ := (mul_inv_cancel₀ (ne_of_gt hαpos)).symm
        _ ≤ α * (Λ * σ).trace.re := mul_le_mul_of_nonneg_left hσb (le_of_lt hαpos)

private lemma hilbertDiv_self_eq_zero {d : Type} [Fintype d] [DecidableEq d]
    {α : ℝ} (hα : 1 ≤ α) {ρ : Matrix d d ℂ} (hρ : IsDensity ρ) :
    hilbertDiv α ρ ρ = 0 := by
  rw [hilbertDiv]
  split_ifs with h1
  · have h0 : traceNorm (0 : Matrix d d ℂ) = 0 := by
      rw [traceNorm, Matrix.conjTranspose_zero, Matrix.zero_mul, msqrt]
      simp [cfc_zero]
    simp [h1, h0]
  · have hα_gt : 1 < α := lt_of_le_of_ne hα (Ne.symm h1)
    let S : Set (Matrix d d ℂ) :=
      {Λ | (Λ - α⁻¹ • (1 : Matrix d d ℂ)).PosSemidef ∧ ((1 : Matrix d d ℂ) - Λ).PosSemidef}
    have h1S : (1 : Matrix d d ℂ) ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [show (1 : Matrix d d ℂ) - α⁻¹ • (1 : Matrix d d ℂ) = (1 - α⁻¹) • 1 from by rw [sub_smul, one_smul]]
        exact Matrix.PosSemidef.one.smul (by have := inv_le_one_of_one_le₀ hα; linarith)
      · simpa using Matrix.PosSemidef.zero
    have hsup : supAlpha α ρ ρ = 1 := by
      apply le_antisymm
      · refine csSup_le ⟨1, 1, h1S, by simp [hρ.2]⟩ ?_
        rintro y ⟨Λ, ⟨hΛ1, hΛ2⟩, rfl⟩
        dsimp only
        have hpos : 0 < (Λ * ρ).trace.re :=
          lt_of_lt_of_le (inv_pos.mpr (by linarith)) (supAlpha_mem_ineq hα_gt hΛ1 hΛ2 hρ).1
        rw [div_self (ne_of_gt hpos)]
      · exact (supAlpha_bounds hα_gt hρ hρ).1
    simp [h1, hsup]

private lemma supAlpha_submult {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    {Φ : MatrixMap c d ℂ} (hΦ : IsCPTP Φ) {α : ℝ} (hα : 1 < α)
    {ρ σ : Matrix c c ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    {τ : Matrix d d ℂ} (hτ : IsDensity τ) :
    supAlpha α (Φ ρ) τ ≤ supAlpha α ρ σ * supAlpha α (Φ σ) τ := by
  let S_d : Set (Matrix d d ℂ) :=
    {Λ | (Λ - α⁻¹ • (1 : Matrix d d ℂ)).PosSemidef ∧ ((1 : Matrix d d ℂ) - Λ).PosSemidef}
  have h1S : (1 : Matrix d d ℂ) ∈ S_d := by
    refine ⟨?_, ?_⟩
    · rw [show (1 : Matrix d d ℂ) - α⁻¹ • (1 : Matrix d d ℂ) = (1 - α⁻¹) • 1 from by rw [sub_smul, one_smul]]
      exact Matrix.PosSemidef.one.smul (by have := inv_le_one_of_one_le₀ (le_of_lt hα); linarith)
    · simpa using Matrix.PosSemidef.zero
  have hΦρ : IsDensity (Φ ρ) := isDensity_map hΦ hρ
  have hΦσ : IsDensity (Φ σ) := isDensity_map hΦ hσ
  have hne : ((fun Λ : Matrix d d ℂ => (Λ * Φ ρ).trace.re / (Λ * τ).trace.re) '' S_d).Nonempty :=
    ⟨1, 1, h1S, by simp [hΦρ.2, hτ.2]⟩
  apply csSup_le hne
  rintro y ⟨Λ, ⟨hΛ1, hΛ2⟩, rfl⟩
  dsimp only
  have h_mid_pos : 0 < (Λ * Φ σ).trace.re :=
    lt_of_lt_of_le (inv_pos.mpr (by linarith)) (supAlpha_mem_ineq hα hΛ1 hΛ2 hΦσ).1
  have h_split : (Λ * Φ ρ).trace.re / (Λ * τ).trace.re =
      ((Λ * Φ ρ).trace.re / (Λ * Φ σ).trace.re) * ((Λ * Φ σ).trace.re / (Λ * τ).trace.re) := by
    field_simp
  rw [h_split]
  let Λ' := adjointMap Φ Λ
  have hΛ'1 : (Λ' - α⁻¹ • (1 : Matrix c c ℂ)).PosSemidef := by
    have heq : Λ' - α⁻¹ • (1 : Matrix c c ℂ) = adjointMap Φ (Λ - α⁻¹ • (1 : Matrix d d ℂ)) := by
      simp [Λ', adjointMap_sub, adjointMap_smul_real, adjointMap_one hΦ]
    rw [heq]
    exact adjointMap_posSemidef hΦ hΛ1
  have hΛ'2 : ((1 : Matrix c c ℂ) - Λ').PosSemidef := by
    have heq : (1 : Matrix c c ℂ) - Λ' = adjointMap Φ ((1 : Matrix d d ℂ) - Λ) := by
      simp [Λ', adjointMap_sub, adjointMap_one hΦ]
    rw [heq]
    exact adjointMap_posSemidef hΦ hΛ2
  have h_tr_ρ : (Λ * Φ ρ).trace.re = (Λ' * ρ).trace.re :=
    (congrArg Complex.re (adjointMap_trace hΦ Λ hρ.1.isHermitian)).symm
  have h_tr_σ : (Λ * Φ σ).trace.re = (Λ' * σ).trace.re :=
    (congrArg Complex.re (adjointMap_trace hΦ Λ hσ.1.isHermitian)).symm
  have h_fac1 : (Λ * Φ ρ).trace.re / (Λ * Φ σ).trace.re ≤ supAlpha α ρ σ := by
    rw [h_tr_ρ, h_tr_σ]
    exact le_csSup (supAlpha_bounds hα hρ hσ).2.2 ⟨Λ', ⟨hΛ'1, hΛ'2⟩, rfl⟩
  have h_fac2 : (Λ * Φ σ).trace.re / (Λ * τ).trace.re ≤ supAlpha α (Φ σ) τ :=
    le_csSup (supAlpha_bounds hα hΦσ hτ).2.2 ⟨Λ, ⟨hΛ1, hΛ2⟩, rfl⟩
  have h_nonneg1 : 0 ≤ (Λ * Φ ρ).trace.re / (Λ * Φ σ).trace.re := by
    have h1 := (supAlpha_mem_ineq hα hΛ1 hΛ2 hΦρ).1
    have hαpos : 0 < α⁻¹ := inv_pos.mpr (by linarith)
    exact div_nonneg (le_trans (le_of_lt hαpos) h1) (le_of_lt h_mid_pos)
  have h_nonneg2 : 0 ≤ (Λ * Φ σ).trace.re / (Λ * τ).trace.re := by
    have h2 := (supAlpha_mem_ineq hα hΛ1 hΛ2 hτ).1
    have hαpos : 0 < α⁻¹ := inv_pos.mpr (by linarith)
    exact div_nonneg (le_of_lt h_mid_pos) (le_trans (le_of_lt hαpos) h2)
  exact mul_le_mul h_fac1 h_fac2 h_nonneg2 (le_trans h_nonneg1 h_fac1)

theorem solution [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (α : ℝ) (hα : 1 ≤ α) :
    amortD (hilbertF α) N M = chanD (hilbertF α) N M := by
  apply le_antisymm
  · refine iSup_le fun k => iSup_le fun ρ => iSup_le fun σ => iSup_le fun ⟨hρ, hσ⟩ => ?_
    have hN' := idTensor_isCPTP (r := Fin (k + 1)) hN
    have hM' := idTensor_isCPTP (r := Fin (k + 1)) hM
    have hN'ρ := isDensity_map hN' hρ
    have hN'σ := isDensity_map hN' hσ
    have hM'σ := isDensity_map hM' hσ
    have h_tri : hilbertDiv α (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M σ) -
        hilbertDiv α ρ σ ≤
        hilbertDiv α (idTensor (Fin (k + 1)) N σ) (idTensor (Fin (k + 1)) M σ) := by
      by_cases h1 : α = 1
      · subst h1
        simp only [hilbertDiv, ↓reduceIte, ← EReal.coe_sub]
        apply EReal.coe_le_coe_iff.mpr
        have h_tn1 : traceNorm (idTensor (Fin (k + 1)) N ρ - idTensor (Fin (k + 1)) M σ) ≤
            traceNorm (idTensor (Fin (k + 1)) N (ρ - σ)) +
            traceNorm (idTensor (Fin (k + 1)) N σ - idTensor (Fin (k + 1)) M σ) := by
          have heq : idTensor (Fin (k + 1)) N ρ - idTensor (Fin (k + 1)) M σ =
              idTensor (Fin (k + 1)) N (ρ - σ) + (idTensor (Fin (k + 1)) N σ - idTensor (Fin (k + 1)) M σ) := by
            rw [map_sub]
            abel
          rw [heq]
          exact traceNorm_add_le
            (hN'.1.IsPositive.IsHermitianPreserving (hρ.1.isHermitian.sub hσ.1.isHermitian))
            (hN'σ.1.isHermitian.sub hM'σ.1.isHermitian)
        have h_tn2 : traceNorm (idTensor (Fin (k + 1)) N (ρ - σ)) ≤ traceNorm (ρ - σ) :=
          traceNorm_map_le hN' (hρ.1.isHermitian.sub hσ.1.isHermitian)
        have hlog_pos : 0 < 2 * Real.log 2 := by positivity
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog_pos)
      · have hα_gt : 1 < α := lt_of_le_of_ne hα (Ne.symm h1)
        simp only [hilbertDiv, h1, ↓reduceIte, ← EReal.coe_sub]
        apply EReal.coe_le_coe_iff.mpr
        have h_subm := supAlpha_submult hN' hα_gt hρ hσ hM'σ
        have hb1 := (supAlpha_bounds hα_gt hN'ρ hM'σ).1
        have hb2 := (supAlpha_bounds hα_gt hρ hσ).1
        have hb3 := (supAlpha_bounds hα_gt hN'σ hM'σ).1
        have hlog_le : Real.logb 2 (supAlpha α (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M σ)) ≤
            Real.logb 2 (supAlpha α ρ σ * supAlpha α (idTensor (Fin (k + 1)) N σ) (idTensor (Fin (k + 1)) M σ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) h_subm
        rw [Real.logb_mul (by linarith) (by linarith)] at hlog_le
        have hc_pos : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hc_pos)
        linarith
    refine le_trans h_tri ?_
    exact le_iSup_of_le k (le_iSup_of_le σ (le_iSup_of_le hσ le_rfl))
  · refine iSup_le fun k => iSup_le fun ρ => iSup_le fun hρ => ?_
    have hself := hilbertDiv_self_eq_zero hα hρ
    have heq : hilbertF α (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M ρ) =
        hilbertF α (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M ρ) -
        hilbertF α (Fin (k + 1) × a) ρ ρ := by
      simp [hilbertF, hself]
    rw [heq]
    exact le_iSup_of_le k (le_iSup_of_le ρ (le_iSup_of_le ρ (le_iSup_of_le ⟨hρ, hρ⟩ le_rfl)))

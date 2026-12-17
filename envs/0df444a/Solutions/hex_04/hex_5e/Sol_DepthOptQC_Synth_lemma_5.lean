-- Prove2me | solution 1 for DepthOptQC.Synth.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:33:52.049088+00:00
-- url     : https://prove2.me/submissions/2bd2a341-08b0-4155-8d0b-86471a94dc7a

import Definitions.hex_e7.hex_68.Def_DepthOptQC_Synth_amp
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_d5.hex_1b.Def_ShendeQSD_Synthesis_rz
import Mathlib
/-
DepthOptQC.Synth.lemma_5
045e7db7-8d9d-473d-855a-ee71d170a151

For any isometry V, expand the two reflections in the amplified block.
The resulting scalar is b = (4r − 3)z for r = |z|². Write w = exp(iθ/2),
q = Re(z conj w), d = |z − w/2|² = r − q + 1/4.
Then |q − 1/2| ≤ δ and |r − 1/4| ≤ (9/8)δ.
The Gram matrix of the full error is a scalar times the identity, with
scalar 2 + 2(4r − 3)q = 4d + 8(r − 1/4)(q − 1/2) ≤ 13δ².
For the block error, subtract 16(1 − r)(r − 1/4)² from this scalar.
Since r ≤ 1/2, this gives at most (4 − 8(r − 1/4))d ≤ (13δ/4)².
Projecting the full error onto the orthogonal complement kills the ideal
output and cannot increase the norm, giving the leakage bound.
-/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace RobustAmp

private lemma bounds {r q δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/8)
    (hd : 0 ≤ r - q + 1/4) (hd' : r - q + 1/4 ≤ δ^2)
    (ht : |q - 1/2| ≤ δ) :
    (4*r-3)^2*r + 1 + 2*(4*r-3)*q ≤ (13/4*δ)^2 ∧
    2 + 2*(4*r-3)*q ≤ 13*δ^2 := by
  have hu : |r - 1/4| ≤ 9/8*δ := by
    rw [abs_le] at *
    constructor <;> nlinarith
  constructor
  · have hr : r ≤ 1/2 := by linarith [(abs_le.mp hu).2]
    have hh := mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (r-1/4))
    have ht' := mul_nonneg (sub_nonneg.mpr (abs_le.mp hu).1) hd
    have ht'' := mul_le_mul_of_nonneg_left hd' h0
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg δ)]
  · have h := mul_le_mul hu ht (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    nlinarith [(abs_le.mp h).2]

def cubic (z : ℂ) := ((4*Complex.normSq z-3 : ℝ) : ℂ) * z

private lemma scalar (w z : ℂ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/8)
    (hw : ‖w‖ = 1) (hz : ‖z - w/2‖ ≤ δ) :
    ‖cubic z + w‖ ≤ 13/4*δ ∧
    2 + 2*(cubic z * conj w).re ≤ 13*δ^2 := by
  have hw' : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
  have h : Complex.normSq z - (z * conj w).re + 1/4 = ‖z-w/2‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, map_div₀, map_div₀, hw']
    rw [map_ofNat (starRingEnd ℂ), ← mul_div_assoc, Complex.div_ofNat_re, Complex.normSq_eq_norm_sq (2:ℂ)]
    norm_num
    ring
  have t : |(z * conj w).re - 1/2| ≤ δ := by
    have ht := Complex.abs_re_le_norm ((z-w/2)*conj w)
    rw [norm_mul, Complex.norm_conj, hw, mul_one, sub_mul, div_mul_eq_mul_div,
      Complex.mul_conj, hw'] at ht
    norm_num at ht ⊢
    exact ht.trans hz
  obtain ⟨hb,he⟩ := bounds h0 h1 (h.symm ▸ sq_nonneg ‖z-w/2‖ : 0 ≤ Complex.normSq z - (z * conj w).re + 1/4)
    (h.trans_le (pow_le_pow_left₀ (norm_nonneg _) hz 2)) t
  have cr : (cubic z * conj w).re = (4 * Complex.normSq z - 3) * (z*conj w).re := by
    simp [cubic, mul_assoc]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm, Complex.normSq_add, hw', cr]
    unfold cubic
    rw [map_mul, Complex.normSq_ofReal]
    nlinarith
  · rw [cr, ← mul_assoc]
    exact he

def D (z : ℂ) : Matrix Bool Bool ℂ := diagonal (fun b => if b then z else conj z)
@[simp] lemma Dmul (z w : ℂ) : D z * D w = D (z*w) := by
  unfold D
  rw [diagonal_mul_diagonal]
  congr 1
  funext b
  cases b <;> simp
@[simp] lemma Dadd (z w : ℂ) : D z + D w = D (z+w) := by
  unfold D
  rw [diagonal_add]
  congr 1
  funext b
  cases b <;> simp
@[simp] lemma Dsub (z w : ℂ) : D z - D w = D (z-w) := by
  unfold D
  rw [diagonal_sub]
  congr 1
  funext b
  cases b <;> simp
@[simp] lemma Dstar (z : ℂ) : (D z)ᴴ = D (conj z) := by
  ext i j
  cases i <;> cases j <;> simp [D, conjTranspose_apply]
@[simp] lemma Done : D 1 = 1 := by simp [D]
@[simp] lemma Dnorm (z : ℂ) : ‖D z‖ = ‖z‖ := by
  rw [D, l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro b
    cases b <;> simp
  · exact norm_le_pi_norm (fun b : Bool => if b then z else conj z) true

variable {I : Type*} [Fintype I] [DecidableEq I]

def reflV (V : Matrix I Bool ℂ) := 1 - V * Vᴴ - V * Vᴴ

def amplify (V : Matrix I Bool ℂ) (W : Matrix I I ℂ) :=
  W * reflV V * Wᴴ * reflV V * W

lemma refl_unitary (V : Matrix I Bool ℂ) (hv : Vᴴ * V = 1) :
    reflV V ∈ Matrix.unitaryGroup I ℂ := by
  have h : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ V, hv, Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [reflV, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, h]
  abel

lemma amp_unitary (V : Matrix I Bool ℂ) (W : Matrix I I ℂ)
    (hv : Vᴴ * V = 1) (hw : W ∈ Matrix.unitaryGroup I ℂ) :
    amplify V W ∈ Matrix.unitaryGroup I ℂ := by
  have hr := refl_unitary V hv
  have hh : Wᴴ ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hw
  exact mul_mem (mul_mem (mul_mem (mul_mem hw hr) hh) hr) hw

lemma compress (V : Matrix I Bool ℂ) (W : Matrix I I ℂ)
    (hv : Vᴴ * V = 1) (hw : W ∈ Matrix.unitaryGroup I ℂ)
    (z : ℂ) (hb : Vᴴ * W * V = D z) :
    Vᴴ * amplify V W * V = D (cubic z) := by
  let X := W * V
  have hw1 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hw
  have hw2 : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hw
  have hx : Xᴴ * X = 1 := by
    dsimp only [X]
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ Wᴴ, hw2,
      Matrix.mul_one, hv]
  have h1 : Vᴴ * X = D z := by unfold X; rwa [← Matrix.mul_assoc]
  have h2 : Xᴴ * V = D (conj z) := by
    rw [← Dstar, ← h1, conjTranspose_mul Vᴴ X, conjTranspose_conjTranspose]
  have h3 : W * reflV V * Wᴴ = reflV X := by
    simp only [reflV, X, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      conjTranspose_mul, hw1, Matrix.mul_assoc]
  have h4 : Vᴴ * reflV X = Vᴴ - D z * Xᴴ - D z * Xᴴ := by
    rw [reflV, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1]
  have h5 : reflV V * X = X - V * D z - V * D z := by
    rw [reflV, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h1]
  rw [amplify, h3, Matrix.mul_assoc Vᴴ, Matrix.mul_assoc _ W V, Matrix.mul_assoc]
  change Vᴴ * (reflV X * (reflV V * X)) = _
  rw [← Matrix.mul_assoc, h4, h5]
  have hx1 : D z * Xᴴ * X = D z := by rw [Matrix.mul_assoc, hx, Matrix.mul_one]
  have hx2 : D z * Xᴴ * V = D (z * conj z) := by rw [Matrix.mul_assoc, h2, Dmul]
  simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, h1, hv, Matrix.one_mul,
    hx1, hx2, Dmul, Dsub]
  congr 1
  unfold cubic
  push_cast
  rw [← Complex.mul_conj]
  ring

lemma error_sq (V : Matrix I Bool ℂ) (U : Matrix I I ℂ)
    (hv : Vᴴ * V = 1) (hu : U ∈ Matrix.unitaryGroup I ℂ)
    (b w : ℂ) (hb : Vᴴ * U * V = D b) (hw : ‖w‖ = 1) :
    ‖U * V + V * D w‖^2 = 2 + 2*(b * conj w).re := by
  let X := U * V
  let Y := V * D w
  have hu' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  have hx : Xᴴ * X = 1 := by
    unfold X
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ Uᴴ, hu',
      Matrix.mul_one, hv]
  have hy : Yᴴ * Y = 1 := by
    unfold Y
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Vᴴ V, hv, Matrix.mul_one,
      Dstar, Dmul, mul_comm (conj w), Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  have hxy : Yᴴ * X = D (b * conj w) := by
    unfold X Y
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hb, Dstar, Dmul, mul_comm]
  have hyx : Xᴴ * Y = D (conj (b * conj w)) := by
    rw [← Dstar, ← hxy, conjTranspose_mul Yᴴ X, conjTranspose_conjTranspose]
  have hgram : (X+Y)ᴴ * (X+Y) = D (↑(2 + 2*(b * conj w).re : ℝ)) := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hx, hy, hxy, hyx,
        ← Done, Dadd, Dadd, Dadd]
    congr 1
    rw [Complex.ofReal_add, ← Complex.add_conj]
    push_cast
    ring
  have hp : 0 ≤ 2 + 2*(b * conj w).re := by
    have h : (0 : ℝ) ≤ (((X+Y)ᴴ * (X+Y)) true true).re := by
      rw [Matrix.mul_apply, Complex.re_sum]
      apply Finset.sum_nonneg
      intro i _
      simp [conjTranspose_apply, Complex.mul_re]
      nlinarith [sq_nonneg ((X i true).im + (Y i true).im), sq_nonneg ((X i true).re + (Y i true).re)]
    rw [hgram] at h
    simpa [D] using h
  change ‖X+Y‖^2 = _
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, hgram, Dnorm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hp]

lemma leakage (V : Matrix I Bool ℂ) (U : Matrix I I ℂ)
    (hv : Vᴴ * V = 1) (R : Matrix Bool Bool ℂ) (ψ : EuclideanSpace ℂ Bool)
    (hψ : ‖ψ‖ = 1) :
    ‖(WithLp.toLp 2 (Matrix.mulVec ((1 - V * Vᴴ) * U * V) (WithLp.ofLp ψ)) :
      EuclideanSpace ℂ I)‖ ≤ ‖U * V + V * R‖ := by
  let P := 1 - V * Vᴴ
  have hp : Pᴴ * P = P := by
    have h : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ V, hv, Matrix.mul_one]
    simp only [P, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, h, sub_self, sub_zero]
  have hnorm : ‖P‖ ≤ 1 := by
    have hh := l2_opNorm_conjTranspose_mul_self P
    rw [hp] at hh
    nlinarith
  have hz : P * V = 0 := by
    rw [show P = 1 - V * Vᴴ from rfl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        hv, Matrix.mul_one, sub_self]
  have h : P * (U * V + V * R) = P * U * V := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc P V, hz, Matrix.zero_mul, add_zero]
  refine (l2_opNorm_mulVec (P * U * V) ψ).trans ?_
  rw [hψ, mul_one, ← h]
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)

theorem robust (V : Matrix I Bool ℂ) (W : Matrix I I ℂ)
    (hv : Vᴴ * V = 1) (hw : W ∈ Matrix.unitaryGroup I ℂ)
    (z w : ℂ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/8)
    (hb : Vᴴ * W * V = D z) (hphase : ‖w‖ = 1) (hz : ‖z-w/2‖ ≤ δ) :
    ‖Vᴴ * amplify V W * V + D w‖ ≤ 13/4*δ ∧
    ‖amplify V W * V + V * D w‖ ≤ Real.sqrt 13 * δ ∧
    Real.sqrt 13 * δ ≤ 5*δ ∧
    ∀ ψ : EuclideanSpace ℂ Bool, ‖ψ‖ = 1 →
      ‖(WithLp.toLp 2 (Matrix.mulVec ((1 - V * Vᴴ) * amplify V W * V) (WithLp.ofLp ψ)) :
        EuclideanSpace ℂ I)‖ ^ 2 ≤ 13*δ^2 := by
  have hc := compress V W hv hw z hb
  obtain ⟨hblock, hfull⟩ := scalar w z δ h0 h1 hphase hz
  have he := (error_sq V _ hv (amp_unitary V W hv hw) _ _ hc hphase).trans_le hfull
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [hc, Dadd, Dnorm]
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  · apply mul_le_mul_of_nonneg_right _ h0
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · intro ψ hψ
    exact (pow_le_pow_left₀ (norm_nonneg _) (leakage V _ hv (D w) ψ hψ) 2).trans he

end RobustAmp
open DepthOptQC.Synth QAlgorithms RobustAmp

private theorem zero_isometry {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (a₀ : A) : (V0 (Sy := S) a₀)ᴴ * V0 (Sy := S) a₀ = 1 := by
  ext i j
  simp [Matrix.mul_apply, V0, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_and, eq_comm]

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (a₀ : A) (θ δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 8) (W : Matrix (A × Bool) (A × Bool) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (A × Bool) ℂ) (z : ℂ)
    (hB : block a₀ W = Matrix.diagonal fun b => if b then z else (starRingEnd ℂ) z)
    (hz : ‖z - Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) / 2‖ ≤ δ) :
    specNorm (block a₀ (amp a₀ W) + ShendeQSD.Synthesis.rz θ) ≤ 13 / 4 * δ ∧
    specNorm (amp a₀ W * V0 (Sy := Bool) a₀ + V0 (Sy := Bool) a₀ * ShendeQSD.Synthesis.rz θ) ≤
      Real.sqrt 13 * δ ∧
    Real.sqrt 13 * δ ≤ 5 * δ ∧
    ∀ ψ : EuclideanSpace ℂ Bool, ‖ψ‖ = 1 →
      ‖(WithLp.toLp 2 (Matrix.mulVec
          (((1 : Matrix (A × Bool) (A × Bool) ℂ) - proj (Sy := Bool) a₀) * amp a₀ W *
            V0 (Sy := Bool) a₀) (WithLp.ofLp ψ)) : EuclideanSpace ℂ (A × Bool))‖ ^ 2 ≤
        13 * δ ^ 2 := by
  let w := Complex.exp (((θ/2 : ℝ) : ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := by simp [w, Complex.norm_exp]
  have hr : ShendeQSD.Synthesis.rz θ = D w := by
    unfold ShendeQSD.Synthesis.rz D w
    congr 1
    funext b
    cases b <;> simp [← Complex.exp_conj, map_ofNat (starRingEnd ℂ)]
  have he : amp a₀ W = amplify (V0 (Sy := Bool) a₀) W := by
    have hh : reflR (Sy := Bool) a₀ = reflV (V0 (Sy := Bool) a₀) := by
      rw [reflR, reflV, proj, two_smul ℂ, sub_add_eq_sub_sub]
    rw [amp, hh, amplify]
  rw [he, hr]
  exact robust (V0 (Sy := Bool) a₀) W (zero_isometry a₀) hW z w δ hδ0 hδ1 hB hw hz

#print axioms solution

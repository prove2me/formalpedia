-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P52.weighted_bell_povm_teleportation
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T13:35:01.239977+00:00
-- url     : https://prove2.me/submissions/aa1188f7-4414-4266-882a-d4fc627a98b0

import Definitions.hex_2a.hex_1d.Def_QAlgorithms_Papers_Independent_Intakenext100_P52
noncomputable section

open scoped Matrix ComplexConjugate

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P52

open QAlgorithms.Papers.Independent.Information100.P21 (Vec)

open QAlgorithms.Papers.Independent.Gap20.P01 (applyRect)

namespace Bell65
open Matrix
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

omit [Nonempty I] [DecidableEq I] in
theorem tr (x : Vec I) :
    (pureDensity x).trace = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change x i * conj (x i) = ((‖x i‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [Nonempty I] [DecidableEq I] in
theorem den (A : Matrix I I ℂ) (x : Vec I) :
    A * pureDensity x * Aᴴ = pureDensity (act A x) := by
  change A * vecMulVec x.ofLp (star x.ofLp) * Aᴴ = _
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_conjTranspose, star_star]
  rfl

omit [Nonempty I] in
theorem iso (A : Matrix I I ℂ) (h : Aᴴ * A = 1) (x : Vec I) : ‖act A x‖^2 = ‖x‖^2 := by
  apply Complex.ofReal_injective
  rw [← tr, ← tr, ← den, trace_mul_cycle, h, Matrix.one_mul]

theorem coord (A : Matrix I I ℂ) (i j : I) :
    rotatedEntangledKet A (i,j) =
      conj (A j i) * ((Real.sqrt (Fintype.card I) : ℂ)⁻¹) := by
  simp [rotatedEntangledKet, act, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, finiteMaxEntangled, mul_ite, ite_mul]

theorem unit (A : Matrix I I ℂ) (h : A ∈ unitaryGroup I ℂ) :
    ‖rotatedEntangledKet A‖^2 = 1 := by
  have hu : A * Aᴴ = 1 := mem_unitaryGroup_iff.mp h
  have hk : (Matrix.kronecker Aᴴ (1 : Matrix I I ℂ))ᴴ *
      Matrix.kronecker Aᴴ (1 : Matrix I I ℂ) = 1 := by
    unfold Matrix.kronecker
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one,
      ← mul_kronecker_mul, hu, Matrix.one_mul, one_kronecker_one]
  rw [rotatedEntangledKet, iso _ hk, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hd : (0:ℝ) < Fintype.card I := by positivity
  simp [finiteMaxEntangled, apply_ite norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ite_pow, inv_pow, Real.sq_sqrt hd.le, hd.ne']

theorem branch (A : Matrix I I ℂ) (k : ℝ) (x : Vec I) :
    weightedTeleport A k x = ((Real.sqrt k : ℂ) / (Fintype.card I : ℂ)) • act A x := by
  ext t
  have hs : (Real.sqrt (Fintype.card I) : ℂ)^2 = (Fintype.card I : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card I))
  simp only [weightedTeleport, PiLp.smul_apply, smul_eq_mul, teleportContraction,
    WithLp.ofLp_toLp, coord, map_mul, Complex.conj_ofReal, map_inv₀, starRingEnd_self_apply,
    finiteMaxEntangled, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    act, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hs]
  ring

theorem frame {n : ℕ} (U : Fin n → Matrix I I ℂ) (k : Fin n → ℝ)
    (hu : ∀ i, U i ∈ unitaryGroup I ℂ) (hf : BellFrame U k) :
    ∑ i, k i = (Fintype.card I : ℝ)^2 := by
  have h := congrArg Matrix.trace hf
  rw [trace_sum, trace_one] at h
  simp only [trace_smul,tr,unit _ (hu _),Complex.ofReal_one,smul_eq_mul,mul_one,
    Fintype.card_prod,Nat.cast_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,sq]
  exact h

theorem minimal {n : ℕ} (U : Fin n → Matrix I I ℂ) (k : Fin n → ℝ)
    (hu : ∀ i, U i ∈ unitaryGroup I ℂ) (hk : ∀ i, 0 < k i) (hf : BellFrame U k)
    (hn : n = Fintype.card I ^ 2) :
    (∀ i, k i = 1) ∧ Orthonormal ℂ (fun i => rotatedEntangledKet (U i)) := by
  let v := fun i => rotatedEntangledKet (U i)
  let W : Matrix (I × I) (Fin n) ℂ :=
    Matrix.of fun x i => (Real.sqrt (k i) : ℂ) * v i x
  have hW : W * Wᴴ = 1 := by
    unfold BellFrame at hf
    rw [← hf]
    ext x y
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : (Real.sqrt (k i) : ℂ)^2 = (k i : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hk i).le
    change (Real.sqrt (k i) : ℂ) * v i x * conj ((Real.sqrt (k i) : ℂ) * v i y) =
      (k i : ℂ) * (v i x * conj (v i y))
    rw [map_mul,Complex.conj_ofReal,← he]
    ring
  let e : (I × I) ≃ Fin n := Fintype.equivOfCardEq (by simp [hn, sq])
  have hw := (Matrix.mul_eq_one_comm_of_equiv e).mp hW
  have hij (i j : Fin n) :
      (Real.sqrt (k i) : ℂ) * (Real.sqrt (k j) : ℂ) * inner ℂ (v i) (v j)
        = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hw i) j
    rw [Matrix.one_apply,Matrix.mul_apply] at h
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ * (v j x * conj (v i x)) =
      conj ((Real.sqrt (k i) : ℂ) * v i x) * ((Real.sqrt (k j) : ℂ) * v j x)
    rw [map_mul, Complex.conj_ofReal]
    ring
  have h1 (i : Fin n) : k i = 1 := by
    have h := hij i i
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (hk i).le] at h
    change (k i : ℂ) * (‖v i‖ : ℂ)^2 = 1 at h
    rw [← Complex.ofReal_pow, show ‖v i‖^2 = 1 from unit _ (hu i),
      Complex.ofReal_one,mul_one] at h
    exact_mod_cast h
  refine ⟨h1, orthonormal_iff_ite.mpr fun i j => ?_⟩
  simpa only [h1, Real.sqrt_one, Complex.ofReal_one,one_mul] using hij i j

end Bell65

theorem solution {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {n : ℕ} (U : Fin n → Matrix I I ℂ) (k : Fin n → ℝ)
    (hn : Fintype.card I ^ 2 ≤ n) (hU : ∀ i, U i ∈ Matrix.unitaryGroup I ℂ)
    (hk : ∀ i, 0 < k i) (hframe : BellFrame U k) :
    (∀ (alpha : Vec I), IsState alpha →
      (∀ i, weightedTeleport (U i) (k i) alpha =
          ((Real.sqrt (k i) : ℂ) / (Fintype.card I : ℂ)) • act (U i) alpha ∧
        ‖weightedTeleport (U i) (k i) alpha‖ ^ 2 = k i / (Fintype.card I : ℝ) ^ 2 ∧
        ((Fintype.card I : ℂ) / (Real.sqrt (k i) : ℂ)) •
          act ((U i)ᴴ) (weightedTeleport (U i) (k i) alpha) = alpha) ∧
      (∑ i, ‖weightedTeleport (U i) (k i) alpha‖ ^ 2) = 1) ∧
    (n = Fintype.card I ^ 2 → (∀ i, k i = 1) ∧
      Orthonormal ℂ (fun i => rotatedEntangledKet (U i))) := by
  have hd : (0:ℝ) < Fintype.card I := by positivity
  have hd' : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun x hx => ?_, Bell65.minimal U k hU hk hframe⟩
  have hu (i : Fin n) : (U i)ᴴ * U i = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU i)
  have hp (i : Fin n) : ‖weightedTeleport (U i) (k i) x‖^2 = k i / (Fintype.card I:ℝ)^2 := by
    rw [Bell65.branch, norm_smul,mul_pow,Bell65.iso _ (hu i), show ‖x‖ = 1 from hx,
      one_pow, mul_one, norm_div, div_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hk i).le]
  refine ⟨fun i => ⟨Bell65.branch _ _ _, hp i, ?_⟩, ?_⟩
  · have hs : (Real.sqrt (k i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hk i)).ne'
    rw [Bell65.branch]
    unfold act
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hu, Matrix.one_mulVec, smul_smul]
    rw [show (Fintype.card I : ℂ) / Real.sqrt (k i) * (Real.sqrt (k i) / (Fintype.card I : ℂ)) = 1 by
      field_simp, one_smul]
  · simp_rw [hp]
    rw [← Finset.sum_div,Bell65.frame U k hU hframe,div_self (by positivity)]

end

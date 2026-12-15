-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Frontier30.P25.covariant_teleportation_simulation
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:11:54.947306+00:00
-- url     : https://prove2.me/submissions/bbb78dad-a494-45f3-932f-cf2171a7d2b2

import Definitions.hex_90.hex_28.Def_QAlgorithms_Papers_Independent_Frontier30_P25

noncomputable section
open scoped Matrix ComplexConjugate ENNReal ComplexOrder
attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq
open QAlgorithms.Papers.Independent.Dependency50.P09 (OneDesign relativeD sandwichedD)
open QAlgorithms.Papers.Independent.Information100.P22 (bell)
open QAlgorithms QAlgorithms.Papers.Independent.Frontier30.P25
open QAlgorithms.Papers.Independent.Information100.P58 (testingD)
open QAlgorithms.Papers.Independent.Information100.P67 (squaredFidelity privateState privacyTest)
open QAlgorithms.Papers.Independent.Dependency50.P24 (logBits idealCCQ)

theorem bell_pd {I : Type} [Fintype I] [Nonempty I] (x y x' y' : I) :
    pureDensity (bell I) (x,y) (x',y') =
      if x = y ∧ x' = y' then ((Fintype.card I : ℂ))⁻¹ else 0 := by
  have hc : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h1 : ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ) = (Fintype.card I : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]; simp
  by_cases h : x = y <;> by_cases h' : x' = y' <;>
    simp [pureDensity, bell, h, h', ← mul_inv, h1]

theorem bellPOVM_apply {G I : Type} [Fintype G] [Fintype I] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (g : G) (j t i a : I) :
    bellPOVM U g (j,t) (i,a) =
      ((Fintype.card I : ℂ) / (Fintype.card G : ℂ)) * ((U g : Matrix I I ℂ) j t * conj ((U g : Matrix I I ℂ) i a)) := by
  have hI : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [bellPOVM, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, bell_pd]
  simp [mul_comm, mul_left_comm, mul_assoc, Finset.mul_sum, div_eq_mul_inv]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true, apply_ite (starRingEnd ℂ), map_zero, mul_ite, ite_mul, zero_mul, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  left
  field_simp


theorem lin_of_channel {I B : Type} [Fintype I] [Fintype B] (N : Superop I B) (hN : IsChannel N) :
    (∀ (c : ℂ) X, N (c • X) = c • N X) ∧
    (∀ X : Matrix I I ℂ, N X = ∑ a, ∑ t, X a t • N (Matrix.single a t (1:ℂ))) := by
  obtain ⟨m, E, -, hE⟩ := hN
  have hadd : ∀ X Y, N (X + Y) = N X + N Y := by
    intro X Y; simp only [hE, krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hsm : ∀ (c : ℂ) X, N (c • X) = c • N X := by
    intro c X; simp [hE, krausApply, Finset.smul_sum]
  have hzero : N 0 = 0 := by simp [hE, krausApply]
  refine ⟨hsm, fun X => ?_⟩
  have : X = ∑ a, ∑ t, X a t • Matrix.single a t (1:ℂ) := by
    ext p q
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  conv_lhs => rw [this]
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix I I ℂ), N (∑ x ∈ s, f x) = ∑ x ∈ s, N (f x) := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hadd, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hsm]

theorem branch_eq {G I B : Type} [Fintype G] [Fintype I] [Nonempty I] [Fintype B]
    (N : Superop I B) (hN : IsChannel N) (U : G → Matrix.unitaryGroup I ℂ) (g : G)
    (rho : Matrix I I ℂ) :
    teleportBranch (bellPOVM U g) (idTensorSuperop (R := I) N (pureDensity (bell I))) rho
      = (Fintype.card G : ℂ)⁻¹ • N ((U g : Matrix I I ℂ)ᴴ * rho * (U g : Matrix I I ℂ)) := by
  obtain ⟨hsm, hlin⟩ := lin_of_channel N hN
  have hI : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have homega : ∀ a t : I, (Matrix.of fun i i' => pureDensity (bell I) (a, i) (t, i')) =
      (Fintype.card I : ℂ)⁻¹ • Matrix.single a t (1:ℂ) := by
    intro a t; ext i i'
    simp [bell_pd, Matrix.single_apply]
  ext b c
  rw [hlin ((U g : Matrix I I ℂ)ᴴ * rho * (U g : Matrix I I ℂ))]
  simp only [teleportBranch, idTensorSuperop, Matrix.of_apply, homega, hsm, bellPOVM_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : ∀ (f : I → I → I → ℂ), ∑ i, ∑ j, ∑ t, f i j t = ∑ t, ∑ j, ∑ i, f i j t := by
    intro f
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I)) (f := fun j t => f _ j t)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
  rw [e1]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def]
  field_simp


theorem bellPOVM_psd {G I : Type} [Fintype G] [Fintype I] [Nonempty I] [Nonempty G]
    (U : G → Matrix.unitaryGroup I ℂ) (g : G) : (bellPOVM U g).PosSemidef := by
  unfold bellPOVM
  have hP : (pureDensity (bell I)).PosSemidef := by
    have : pureDensity (bell I) = Matrix.vecMulVec (bell I : I × I → ℂ) (star (bell I : I × I → ℂ)) := by
      ext x y; simp [pureDensity, Matrix.vecMulVec_apply]
    rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _
  have h2 := hP.mul_mul_conjTranspose_same (Matrix.kronecker (U g : Matrix I I ℂ) (1 : Matrix I I ℂ))
  have hc : (0:ℂ) ≤ ((Fintype.card I : ℂ)^2 / (Fintype.card G : ℂ)) := by
    have : ((Fintype.card I : ℂ)^2 / (Fintype.card G : ℂ)) = (((Fintype.card I : ℝ)^2 / (Fintype.card G : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this]; exact Complex.zero_le_real.mpr (by positivity)
  exact h2.smul hc

theorem bellPOVM_sum {G I : Type} [Fintype G] [Fintype I] [Nonempty I]
    (U : G → Matrix.unitaryGroup I ℂ) (hdesign : OneDesign U) : ∑ g, bellPOVM U g = 1 := by
  have hI : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card G : ℂ) ≠ 0 := by
    have : Nonempty G := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hdesign (1 : Matrix I I ℂ)
      have h0 := congrFun (congrFun this (Classical.arbitrary I)) (Classical.arbitrary I)
      simp [Fintype.card_eq_zero] at h0
    exact_mod_cast Fintype.card_ne_zero
  ext ⟨j, t⟩ ⟨i, a⟩
  rw [Matrix.sum_apply]
  simp only [bellPOVM_apply]
  have h := congrFun (congrFun (hdesign (Matrix.single t a (1:ℂ))) j) i
  have hu : ∀ g, QAlgorithms.Papers.Independent.Dependency50.P09.unitaryChannel (U g) (Matrix.single t a (1:ℂ)) j i
      = (U g : Matrix I I ℂ) j t * conj ((U g : Matrix I I ℂ) i a) := by
    intro g
    simp [QAlgorithms.Papers.Independent.Dependency50.P09.unitaryChannel, conjSuperop, Matrix.mul_apply,
      Matrix.single_apply, Matrix.conjTranspose_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [Matrix.smul_apply, Matrix.sum_apply, hu, smul_eq_mul] at h
  simp only [Matrix.trace, Matrix.diag, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  rw [← Finset.mul_sum]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply, Prod.mk.injEq] at h ⊢
  by_cases h1 : t = a <;> by_cases h2 : j = i <;> simp [h1, h2] at h ⊢ <;> first | exact h | (simp [Ne.symm h1] at h; exact h) | (generalize (∑ x, (U x : Matrix I I ℂ) i a * (starRingEnd ℂ) ((U x : Matrix I I ℂ) i a)) = S at h ⊢; field_simp at h ⊢; linear_combination h)


theorem solution
    {G I B : Type} [Fintype G] [Group G] [Fintype I] [Nonempty I]
    [Fintype B] [Nonempty B] (N : Superop I B) (hN : IsChannel N)
    (U : G →* Matrix.unitaryGroup I ℂ) (V : G →* Matrix.unitaryGroup B ℂ)
    (hcov : Covariant N U V) (hdesign : OneDesign U) :
    ∃ M : G → Matrix (I × I) (I × I) ℂ,
      M = bellPOVM U ∧ IsPOVM M ∧
      ∀ rho : Matrix I I ℂ, IsDensityMatrix rho →
        teleportOutput M V (idTensorSuperop (R := I) N (pureDensity (bell I))) rho = N rho := by
  refine ⟨bellPOVM U, rfl, ⟨bellPOVM_psd U, bellPOVM_sum U hdesign⟩, ?_⟩
  intro rho hrho
  have key : ∀ g : G, (V g : Matrix B B ℂ) * N ((U g : Matrix I I ℂ)ᴴ * rho * (U g : Matrix I I ℂ)) *
      (V g : Matrix B B ℂ)ᴴ = N rho := by
    intro g
    have hUU : (U g : Matrix I I ℂ) * (U g : Matrix I I ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self (U g)
    have hUU' : (U g : Matrix I I ℂ)ᴴ * (U g : Matrix I I ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self (U g)
    have hd : IsDensityMatrix ((U g : Matrix I I ℂ)ᴴ * rho * (U g : Matrix I I ℂ)) := by
      refine ⟨hrho.1.conjTranspose_mul_mul_same _, ?_⟩
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      exact hrho.2
    have h := hcov g _ hd
    rw [← h]
    congr 1
    have e : (U g : Matrix I I ℂ) * ((U g : Matrix I I ℂ)ᴴ * rho * (U g : Matrix I I ℂ)) * (U g : Matrix I I ℂ)ᴴ
        = ((U g : Matrix I I ℂ) * (U g : Matrix I I ℂ)ᴴ) * rho * ((U g : Matrix I I ℂ) * (U g : Matrix I I ℂ)ᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [e, hUU]; simp
  simp only [teleportOutput, branch_eq N hN U _ rho, Matrix.mul_smul, Matrix.smul_mul, key]
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← Finset.smul_sum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hG, one_smul]

end

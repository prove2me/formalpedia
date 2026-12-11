-- Prove2me | solution 1 for MFHeisGibbs.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:24:24.195712+00:00
-- url     : https://prove2.me/submissions/555b1937-cb63-4d99-aae5-8179b1167aea

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Mathlib
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
import Definitions.hex_e1.hex_14.Def_SysBathGibbs_KMS
import Theorems.hex_fe.hex_d8.Thm_MFHeisGibbs_lemma_1
import Theorems.hex_5f.hex_c7.Thm_MFHeisGibbs_lemma_3
noncomputable section
set_option maxHeartbeats 2400000
section
namespace DaviesMissionPort
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder
theorem rhoHalf_sq (β : ℝ) (n : ℕ) :
    rhoPow β (1 / 2) n * rhoPow β (1 / 2) n = rhoPow β 1 n := by
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, ← Complex.ofReal_neg, ← Complex.ofReal_add, one_mul]
  norm_num
  ring_nf
  rw [neg_smul]
  rfl
theorem kmsInner_one (β : ℝ) {n : ℕ} (X : Op n) :
    kmsInner β (1 : Op n) X = (rhoPow β 1 n * X).trace := by
  simp only [kmsInner, Matrix.conjTranspose_one, mul_one, rhoHalf_sq]
end DaviesMissionPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]
theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all
private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
theorem localSpin_hermitian (i : Fin n) (a : Fin 3) : (spinAt i a).IsHermitian := by
  rw [spinAt_eq_half]
  exact (pauliAt_isHermitian i a).smul (by simp [IsSelfAdjoint])
private theorem siteOp_one (i : Fin n) : siteOp i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]
theorem localSpin_sq (i : Fin n) (a : Fin 3) :
    spinAt i a ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := by
  have hpauli : pauli a * pauli a = 1 := by
    fin_cases a <;> ext x y <;> cases x <;> cases y <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Complex.I_mul_I]
  have hsite : pauliAt i a * pauliAt i a = 1 :=
    (DaviesPort.siteOp_mul i (pauli a) (pauli a)).trans (hpauli ▸ siteOp_one i)
  rw [spinAt_eq_half, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsite]
  norm_num
end DaviesMissionPort
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
private theorem disjoint_product {i j : Fin n} (hij : i ≠ j) (A B : Matrix Bool Bool ℂ)
    (x y : Fin n → Bool) :
    (siteOp i A * siteOp j B) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  let z := Function.update x i (y i)
  have hx : ∀ k, k ≠ i → x k = z k := fun k hk ↦ (Function.update_of_ne hk _ _).symm
  have hz : (∀ k, k ≠ j → z k = y k) ↔ ∀ k, k ≠ i → k ≠ j → x k = y k := by
    constructor
    · intro h k hi hj
      rw [hx k hi, h k hj]
    · intro h k hj
      by_cases hi : k = i
      · simp [hi,z]
      · simpa [z,hi] using h k hi hj
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · simp only [siteOp, Matrix.of_apply, if_pos hx, hz]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k <;> simp [h,z,hij.symm]
  · intro w _ hw
    simp only [siteOp, Matrix.of_apply]
    split_ifs with ha hb hb
    · exfalso
      apply hw
      funext k
      by_cases hi : k = i
      · simpa [hi,z] using hb i hij
      · simpa [z,hi] using (ha k hi).symm
    all_goals simp
  · simp
private theorem halfPauli_contraction (a b c d : Bool) :
    ∑ k : Fin 3, (((1 / 2 : ℂ) • pauli k) a b) * (((1 / 2 : ℂ) • pauli k) c d) =
      (if a = d ∧ c = b then 1/2 else 0 : ℂ) - (if a = b ∧ c = d then 1/4 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fin.sum_univ_three, pauli, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]
theorem pair_spin {i j : Fin n} (hij : i ≠ j) :
    ∑ a, spinAt i a * spinAt j a = (1 / 2 : ℂ) • swapOp i j - (1 / 4 : ℂ) • (1 : Op n) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [spinAt, disjoint_product hij]
  have hs : (∀ k, x k = y ((Equiv.swap i j)⁻¹ k)) ↔
      (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y j ∧ x j = y i := by
    simp only [Equiv.swap_inv]
    constructor
    · intro h
      exact ⟨fun k hi hj ↦ by simpa [Equiv.swap_apply_of_ne_of_ne hi hj] using h k,
        by simpa using h i, by simpa using h j⟩
    · rintro ⟨h,hi,hj⟩ k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      simpa [Equiv.swap_apply_of_ne_of_ne h₁ h₂] using h k h₁ h₂
  have he : x = y ↔ (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i = y i ∧ x j = y j := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,hi,hj⟩
      funext k
      by_cases h₁ : k = i
      · simpa [h₁] using hi
      by_cases h₂ : k = j
      · simpa [h₂] using hj
      exact h k h₁ h₂
  conv_rhs => simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, swapOp, permU,
    Matrix.of_apply, Matrix.one_apply, hs, he]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos h, halfPauli_contraction]
    have ho : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ True := iff_true_intro h
    simp only [ho, true_and]
    split_ifs <;> ring
  · simp [h]
private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]
theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp
theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)
theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp
theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]
theorem tensorPow_mul (g h : Matrix Bool Bool ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]
theorem tensorPow_adjoint (g : Matrix Bool Bool ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]
theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
theorem tensorPow_unitary (g : Matrix Bool Bool ℂ) (hg : g ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]
theorem tensorPow_commutes_permU (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (tensorPow n g) (permU π) := by
  change _ * _ = _ * _
  ext x y
  rw [permU_mul_left, Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def, tensorPow]
    simpa using (Equiv.prod_comp π (fun i ↦ g (x i) (y (π.symm i)))).symm
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_local (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) :
    permU π * pauliAt i a = pauliAt (π i) a * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [pauliAt, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hleft : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hleft, if_pos (h.mp hleft)]
  · rw [if_neg hleft, if_neg (mt h.mpr hleft)]
theorem permU_commutes_Stot (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    Commute (permU π) (Stot n a) := by
  change _ * _ = _ * _
  simp only [Stot, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, permU_local]
  exact congrArg _ (Equiv.sum_comp π (fun i ↦ pauliAt i a * permU π))
private theorem sum_local_spins (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
  simp only [Stot, spinAt_eq_half, Finset.smul_sum]
private theorem casimir_pairs (n : ℕ) :
    S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
  simp only [S2tot, ← sum_local_spins, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
theorem tensorPow_commutes_casimir (n : ℕ) (g : Matrix Bool Bool ℂ) :
    Commute (tensorPow n g) (S2tot n) := by
  rw [casimir_pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases h : i = j
  · subst j
    simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin h]
    exact ((tensorPow_commutes_permU g (Equiv.swap i j)).smul_right _).sub_right
      ((Commute.one_right _).smul_right _)
theorem permU_commutes_casimir (π : Equiv.Perm (Fin n)) :
    Commute (permU π) (S2tot n) := by
  unfold S2tot
  exact Commute.sum_right _ _ _ fun a _ ↦
    (permU_commutes_Stot π a).mul_right (permU_commutes_Stot π a)
theorem Hn_commutes (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (Hn n) (tensorPow n g * permU π) :=
  ((tensorPow_commutes_casimir n g).symm.mul_right (permU_commutes_casimir π).symm).smul_left _
theorem symmetry_unitary (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) :
    tensorPow n U.val * permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (permU_unitary π)
noncomputable def symmetryRep (n : ℕ) :
    Matrix.specialUnitaryGroup Bool ℂ × Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → Bool) ℂ where
  toFun p := ⟨tensorPow n p.1.val * permU p.2, symmetry_unitary p.1 p.2⟩
  map_one' := by
    apply Subtype.ext
    change tensorPow n 1 * permU 1 = 1
    rw [tensorPow_one, permU_one, one_mul]
  map_mul' p q := by
    apply Subtype.ext
    change tensorPow n (p.1.val * q.1.val) * permU (p.2 * q.2) =
      (tensorPow n p.1.val * permU p.2) * (tensorPow n q.1.val * permU q.2)
    rw [← tensorPow_mul, ← permU_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (tensorPow n q.1.val), (tensorPow_commutes_permU q.1.val p.2).eq,
      mul_assoc]
end DaviesPort.SpinSymmetry
end
section
namespace Papers.arxiv_2607_21798
section
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge
end Papers.arxiv_2607_21798
end
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n
theorem workingHamiltonian_def (n : ℕ+) :
    workingHamiltonian n = (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n := by
  simp [workingHamiltonian]
private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i
private theorem sitePauli_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (sitePauli a i) (sitePauli a j) := by
  change sitePauli a i * sitePauli a j = sitePauli a j * sitePauli a i
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  · rw [sitePauli_y, sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  · rw [sitePauli_z, sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using sub_eq_zero.mp (commutatorOp_pauliZOp i j)
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num
theorem site_casimir {n : ℕ} (i : Fin n) :
    (∑ a, (siteSpin a i)^2) = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module
private theorem sum_sq_expand {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i, f i)^2 = (∑ i, f i ^ 2) +
      ((∑ i, ∑ j, if i < j then f i * f j else 0) +
       (∑ i, ∑ j, if i < j then f i * f j else 0)) := by
  classical
  let g (i j : Fin n) := if i < j then f i * f j else 0
  have h (i j : Fin n) :
      f i * f j = (if i = j then f i ^ 2 else 0) + (g i j + g j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp [g, pow_two]
    · simp [g, hji, ne_of_gt hji, not_lt_of_gt hji, (hc i j).eq]
  rw [pow_two, Fintype.sum_mul_sum]
  have hsum :
      (∑ i, ∑ j, f i * f j) =
        ∑ i, ∑ j, ((if i = j then f i ^ 2 else 0) + (g i j + g j i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i)]
  simp [g]
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl
end Papers.arxiv_2607_21798
end
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm
end HeisenbergPort
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]
theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])
theorem spinAt_eq_siteSpin {n : ℕ} (i : Fin n) (a : Fin 3) :
    DaviesMFHeis.spinAt i a = siteSpin a i := by
  rw [siteSpin, ← pauliAt_eq_sitePauli]
  ext x y
  simp only [DaviesMFHeis.spinAt, DaviesMFHeis.siteOp, MFHeisGibbs.pauliAt, Matrix.of_apply,
    Matrix.smul_apply]
  split_ifs <;> simp
theorem Stot_eq_collectiveSpin (n : ℕ) (a : Fin 3) :
    MFHeisGibbs.Stot n a = collectiveSpin n a := by
  simp [MFHeisGibbs.Stot, collectiveSpin, siteSpin, Finset.smul_sum, pauliAt_eq_sitePauli]
end HeisenbergPort
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring
private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]
private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
private theorem exp_eq_thermalWeight (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = thermalWeight (Hn n) t := by
  unfold thermalWeight
  rw [cfc_comp_const_mul (-t) Real.exp (Hn n) Real.continuous_exp.continuousOn
    (Hn_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    (Hn_isHermitian n).isSelfAdjoint)]
  congr 1
  rw [← Complex.ofReal_neg, Complex.coe_smul]
theorem kmsInner_eq_gibbsKMS {n : ℕ} (β : ℝ) (X Y : Op n) :
    kmsInner β X Y = gibbsKMS (Hn n) β X Y := by
  have hZ : partition β n = thermalPartition (Hn n) β := by
    rw [partition, exp_eq_thermalWeight, thermalPartition]
  have he : NormedSpace.exp ((-(((1 / 2 : ℝ) * β : ℝ) : ℂ)) • Hn n) =
      thermalWeight (Hn n) (β / 2) := by rw [exp_eq_thermalWeight, one_div_mul_eq_div]
  simp only [kmsInner, rhoPow, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Real.rpow_add (partition_pos n β)]
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, hZ, gibbsKMS,
    Complex.ofReal_inv]
  simp only [div_eq_inv_mul]
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram
private def AtFrequency {n : ℕ} (w : ℝ) (A : Op n) : Prop :=
  Hn n * A - A * Hn n = w • A
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl
private theorem AtFrequency.mul {n : ℕ} {w v : ℝ} {A B : Op n}
    (ha : AtFrequency w A) (hb : AtFrequency v B) : AtFrequency (w + v) (A * B) := by
  calc
    _ = (Hn n * A - A * Hn n) * B + A * (Hn n * B - B * Hn n) := by noncomm_ring
    _ = _ := by rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_smul]
private theorem AtFrequency.adj {n : ℕ} {w : ℝ} {A : Op n} (ha : AtFrequency w A) :
    AtFrequency (-w) Aᴴ := by
  have h := congrArg Matrix.conjTranspose (show Hn n * A - A * Hn n = w • A from ha)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, (Hn_isHermitian n).eq,
    Matrix.conjTranspose_smul, star_trivial] at h
  change _ - _ = (-w) • Aᴴ
  rw [neg_smul, ← h, neg_sub]
end PhaseDiagram
end
section
open Set
namespace MFHeisGibbs
end MFHeisGibbs
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem filtered_eigenvector_norm_sq {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ)
    (ε : ℝ) (x : EuclideanSpace ℂ d) (hx : H.toEuclideanLin x = (ε : ℂ) • x)
    (c : ℝ → ℂ) :
    ‖(∑ w ∈ bohrFrequencies H hH, c w • bohrComponent H hH w A).toEuclideanLin x‖^2 =
      ∑ w ∈ bohrFrequencies H hH, ‖c w‖^2 * ‖(bohrComponent H hH w A).toEuclideanLin x‖^2 := by
  let T := H.toEuclideanLin
  let Z (w : ℝ) := (bohrComponent H hH w A).toEuclideanLin x
  let S := bohrFrequencies H hH
  let e (w : ℝ) : ℂ := ↑(ε+w)
  have prod (B C : Matrix d d ℂ) : (B*C).toEuclideanLin x = B.toEuclideanLin (C.toEuclideanLin x) := by
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
  have eig (w : ℝ) : Z w ∈ Module.End.eigenspace T (e w) := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := congrArg (fun B : Matrix d d ℂ => B.toEuclideanLin x)
      (hamiltonian_commutator_bohrComponent H hH w A)
    rw [← Complex.coe_smul w] at h
    simp only [map_sub, LinearMap.sub_apply, prod, hx, map_smul, LinearMap.smul_apply] at h
    change T (Z w) - (ε : ℂ) • Z w = (w : ℂ) • Z w at h
    change T (Z w) = _ • Z w
    rw [sub_eq_iff_eq_add.mp h]
    simp [e, add_smul, add_comm]
  have inj : Function.Injective e := by intro u v h; exact add_left_cancel (Complex.ofReal_injective h)
  have orth := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).orthogonalFamily_eigenspaces.comp inj
  let z (w : ℝ) : Module.End.eigenspace T (e w) := ⟨Z w, eig w⟩
  have weighted : (∑ w ∈ S, c w • bohrComponent H hH w A).toEuclideanLin x = ∑ w ∈ S, c w • Z w := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Z]
  rw [weighted, show ‖∑ w ∈ S, c w • Z w‖^2 = ∑ w ∈ S, ‖c w • Z w‖^2 from
    orth.norm_sum (fun w => c w • z w) S]
  simp [S, Z, norm_smul, mul_pow]
theorem filter_bound_on_eigenvector {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ)
    (ε : ℝ) (x : EuclideanSpace ℂ d) (hx : H.toEuclideanLin x = (ε : ℂ) • x)
    (c : ℝ → ℂ) {m : ℝ} (hm : 0 ≤ m)
    (hc : ∀ w ∈ bohrFrequencies H hH, bohrComponent H hH w A ≠ 0 → m ≤ ‖c w‖) :
    m^2 * ‖A.toEuclideanLin x‖^2 ≤
      ‖(∑ w ∈ bohrFrequencies H hH, c w • bohrComponent H hH w A).toEuclideanLin x‖^2 := by
  have hu := filtered_eigenvector_norm_sq H hH A ε x hx (fun _ => 1)
  simp only [one_smul, norm_one, one_pow, one_mul, sum_bohrComponent] at hu
  rw [filtered_eigenvector_norm_sq H hH A ε x hx c, hu, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  by_cases hz : bohrComponent H hH w A = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm (hc w hw hz) 2) (sq_nonneg _)
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs Papers.arxiv_2607_21798
theorem mission_bohr_frequencies (n : ℕ) :
    bohrFrequencies (Hn n) (Hn_isHermitian n) = bohr n := by
  have lev : energyLevels (Hn n) (Hn_isHermitian n) = specFinset (Hn_isHermitian n) := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  change Finset.univ.image (fun p : energyLevels (Hn n) (Hn_isHermitian n) × energyLevels (Hn n) (Hn_isHermitian n) => (p.1 : ℝ) - (p.2 : ℝ)) = _
  rw [lev]
  exact (HeisenbergPort.bohrFrequencies_subtype _).symm
theorem sum_pauli_components {n : ℕ} (i : Fin n) (a : Fin 3) : ∑ ν ∈ bohr n, sig i a ν = pauliAt i a := by
  have h := sum_bohrComponent (Hn n) (Hn_isHermitian n) (pauliAt i a)
  rw [mission_bohr_frequencies] at h
  simpa only [sig, mission_bohr_component] using h
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
theorem pauli_eq_twice {n : ℕ} (i : Fin n) (a : Fin 3) :
    pauliAt i a = (2 : ℂ) • spinAt i a := by
  ext x y
  simp only [pauliAt, spinAt, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp <;> ring
theorem sig_twice {n : ℕ} (i : Fin n) (a : Fin 3) (ν : ℝ) :
    sig i a ν = (2 : ℂ) • bohrComp (Hn_isHermitian n) (spinAt i a) ν := by
  rw [sig, pauli_eq_twice]
  simp only [bohrComp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro E' _
  apply Finset.sum_congr rfl
  intro E hE
  split_ifs <;> simp
end PhaseDiagram
end
section
namespace DaviesPort.Twirl
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
local notation "BitObs[" n "]" => Op n
noncomputable abbrev siteSpin {n : ℕ} (a : Fin 3) (i : Fin n) := spinAt i a
noncomputable def collectiveSpin (n : ℕ) (a : Fin 3) := ∑ i : Fin n, siteSpin a i
noncomputable def totalSpinSquared (n : ℕ) := ∑ a : Fin 3, collectiveSpin n a ^ 2
theorem collectiveSpin_eq (n : ℕ) (a : Fin 3) : collectiveSpin n a = Stot n a := by
  simp only [collectiveSpin, siteSpin, spinAt_eq_half, ← Finset.smul_sum, Stot]
theorem totalSpinSquared_eq (n : ℕ) : totalSpinSquared n = S2tot n := by
  simp only [totalSpinSquared, collectiveSpin_eq, S2tot, pow_two]
theorem siteSpin_commute_of_ne {n : ℕ} (a b : Fin 3) {i j : Fin n} (hij : i ≠ j) :
    Commute (siteSpin a i) (siteSpin b j) := DaviesPort.siteOp_commute hij _ _
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i ^ 2 = (1 / 4 : ℂ) • (1 : Op n) := localSpin_sq i a
theorem site_casimir {n : ℕ} (i : Fin n) : ∑ a, siteSpin a i ^ 2 = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian :=
  localSpin_hermitian i a
theorem siteSpin_mul_cyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i * siteSpin (a + 1) i = (Complex.I / 2) • siteSpin (a + 2) i := by
  have h : pauli a * pauli (a + 1) = Complex.I • pauli (a + 2) := by
    fin_cases a
    · change pauli 0 * pauli 1 = Complex.I • pauli 2
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool]
    · change pauli 1 * pauli 2 = Complex.I • pauli 0
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool]
    · change pauli 2 * pauli 0 = Complex.I • pauli 1
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I]
  have hp : pauliAt i a * pauliAt i (a + 1) = Complex.I • pauliAt i (a + 2) := by
    change siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, h]
    ext x y
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  simp only [siteSpin, spinAt_eq_half, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1
  ring
theorem siteSpin_mul_anticyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin (a + 1) i * siteSpin a i = (-Complex.I / 2) • siteSpin (a + 2) i := by
  have h := congrArg Matrix.conjTranspose (siteSpin_mul_cyclic a i)
  simpa [Matrix.conjTranspose_mul, (siteSpin_isHermitian _ _).eq] using h
private noncomputable def chain_CasimirTwirl_otherSpin {n : ℕ} (i : Fin n) (a : Fin 3) : BitObs[n] :=
  ∑ j ∈ Finset.univ.erase i, siteSpin a j
private noncomputable def chain_CasimirTwirl_otherCasimir {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, chain_CasimirTwirl_otherSpin i a ^ 2
private noncomputable def chain_CasimirTwirl_siteCoupling {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, chain_CasimirTwirl_otherSpin i a * siteSpin a i
private theorem chain_CasimirTwirl_site_other_commute {n : ℕ} (i : Fin n) (a b : Fin 3) :
    Commute (siteSpin a i) (chain_CasimirTwirl_otherSpin i b) :=
  Commute.sum_right _ _ _ fun _ hj ↦ siteSpin_commute_of_ne a b (Finset.ne_of_mem_erase hj).symm
private theorem chain_CasimirTwirl_site_otherCasimir_commute {n : ℕ} (i : Fin n) (a : Fin 3) :
    Commute (siteSpin a i) (chain_CasimirTwirl_otherCasimir i) :=
  Commute.sum_right _ _ _ fun b _ ↦ (chain_CasimirTwirl_site_other_commute i a b).pow_right 2
private theorem chain_CasimirTwirl_other_add_site {n : ℕ} (i : Fin n) (a : Fin 3) :
    chain_CasimirTwirl_otherSpin i a + siteSpin a i = collectiveSpin n a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)
private theorem chain_CasimirTwirl_casimir_split {n : ℕ} (i : Fin n) :
    totalSpinSquared n = chain_CasimirTwirl_otherCasimir i + (3 / 4 : ℂ) • 1 + (2 : ℂ) • chain_CasimirTwirl_siteCoupling i := by
  have h (a : Fin 3) : collectiveSpin n a ^ 2 =
      chain_CasimirTwirl_otherSpin i a ^ 2 + siteSpin a i ^ 2 + (2 : ℂ) • (chain_CasimirTwirl_otherSpin i a * siteSpin a i) := by
    rw [← chain_CasimirTwirl_other_add_site i a, pow_two, add_mul, mul_add, mul_add, (chain_CasimirTwirl_site_other_commute i a a).eq]
    simp only [sq, two_smul]
    abel
  unfold totalSpinSquared
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, site_casimir i]
  rfl
private theorem chain_CasimirTwirl_otherSpin_commutator {n : ℕ} (i : Fin n) (a : Fin 3) :
    chain_CasimirTwirl_otherSpin i a * chain_CasimirTwirl_otherSpin i (a + 1) - chain_CasimirTwirl_otherSpin i (a + 1) * chain_CasimirTwirl_otherSpin i a =
      Complex.I • chain_CasimirTwirl_otherSpin i (a + 2) := by
  let s := Finset.univ.erase i
  have h (j k : Fin n) :
      siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j =
        if k = j then Complex.I • siteSpin (a + 2) j else 0 := by
    by_cases hkj : k = j
    · subst k
      rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, if_pos rfl]
      module
    · rw [if_neg hkj, sub_eq_zero]
      exact (siteSpin_commute_of_ne a (a + 1) (Ne.symm hkj)).eq
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s,
        (siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j) := by
      simp only [chain_CasimirTwirl_otherSpin, s, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ siteSpin (a + 1) k * siteSpin a j)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ s, Complex.I • siteSpin (a + 2) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [h, Finset.sum_ite_eq', hj, ite_true]
    _ = _ := (Finset.smul_sum ..).symm
private theorem chain_CasimirTwirl_coupling_square {n : ℕ} (i : Fin n) :
    chain_CasimirTwirl_siteCoupling i ^ 2 = (1 / 4 : ℂ) • chain_CasimirTwirl_otherCasimir i - (1 / 2 : ℂ) • chain_CasimirTwirl_siteCoupling i := by
  let r := chain_CasimirTwirl_otherSpin i
  let s := fun a ↦ siteSpin a i
  let p := fun a b ↦ (r a * s a) * (r b * s b)
  have h (a b : Fin 3) : p a b = (r a * r b) * (s a * s b) := by
    change (r a * s a) * (r b * s b) = _
    rw [mul_assoc, ← mul_assoc (s a) (r b) _, (chain_CasimirTwirl_site_other_commute i a b).eq]
    simp only [mul_assoc]
    rfl
  have hdiag (a : Fin 3) : p a a = (1 / 4 : ℂ) • r a ^ 2 := by
    rw [h, ← sq, show s a * s a = (1 / 4 : ℂ) • 1 by simpa only [sq] using siteSpin_sq a i,
      Matrix.mul_smul, mul_one]
  have hcross (a : Fin 3) : p a (a + 1) + p (a + 1) a =
      (-1 / 2 : ℂ) • (r (a + 2) * s (a + 2)) := by
    rw [h, h]
    change (_ * _) * (siteSpin a i * siteSpin (a + 1) i) +
      (_ * _) * (siteSpin (a + 1) i * siteSpin a i) = _
    rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, Matrix.mul_smul, Matrix.mul_smul]
    calc
      _ = (Complex.I / 2) • ((r a * r (a + 1) - r (a + 1) * r a) * s (a + 2)) := by
        rw [sub_mul]
        dsimp only [s]
        module
      _ = _ := by
        change (Complex.I / 2) • ((chain_CasimirTwirl_otherSpin i a * chain_CasimirTwirl_otherSpin i (a + 1) -
          chain_CasimirTwirl_otherSpin i (a + 1) * chain_CasimirTwirl_otherSpin i a) * _) = _
        rw [chain_CasimirTwirl_otherSpin_commutator, Matrix.smul_mul, smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
  have hsum : ∑ a, ∑ b, p a b =
      ∑ a, p a a + ∑ a, (p a (a + 1) + p (a + 1) a) := by
    simp only [Fin.sum_univ_three]
    change p 0 0 + p 0 1 + p 0 2 + (p 1 0 + p 1 1 + p 1 2) + (p 2 0 + p 2 1 + p 2 2) =
      p 0 0 + p 1 1 + p 2 2 + ((p 0 1 + p 1 0) + (p 1 2 + p 2 1) + (p 2 0 + p 0 2))
    abel
  have hcyc : ∑ a : Fin 3, r (a + 2) * s (a + 2) = chain_CasimirTwirl_siteCoupling i := by
    simp only [chain_CasimirTwirl_siteCoupling, Fin.sum_univ_three]
    change r 2 * s 2 + r 0 * s 0 + r 1 * s 1 = r 0 * s 0 + r 1 * s 1 + r 2 * s 2
    abel
  calc
    _ = ∑ a, ∑ b, p a b := by rw [chain_CasimirTwirl_siteCoupling, sq, Fintype.sum_mul_sum]
    _ = _ := by
      rw [hsum]
      simp_rw [hdiag, hcross, ← Finset.smul_sum, hcyc]
      change (1 / 4 : ℂ) • chain_CasimirTwirl_otherCasimir i + _ = _
      module
theorem exists_siteComplementCasimir {n : ℕ} (i : Fin n) :
    ∃ Q : BitObs[n], (∀ a, Commute (siteSpin a i) Q) ∧ Commute (totalSpinSquared n) Q ∧
      Q ^ 2 = (2 : ℂ) • (totalSpinSquared n * Q) + (1 / 2 : ℂ) • Q - totalSpinSquared n ^ 2 +
        (1 / 2 : ℂ) • totalSpinSquared n + (3 / 16 : ℂ) • 1 := by
  let K := chain_CasimirTwirl_siteCoupling i
  let Q := chain_CasimirTwirl_otherCasimir i
  have hk : K * K = (1 / 4 : ℂ) • Q - (1 / 2 : ℂ) • K := by
    simpa only [sq] using chain_CasimirTwirl_coupling_square i
  have hq : Q = (4 : ℂ) • (K * K) + (2 : ℂ) • K := by rw [hk]; module
  have hc : Commute K Q := by
    rw [hq]
    exact (((Commute.refl K).mul_right (Commute.refl K)).smul_right _).add_right
      ((Commute.refl K).smul_right _)
  refine ⟨Q, chain_CasimirTwirl_site_otherCasimir_commute i, ?_, ?_⟩
  · rw [chain_CasimirTwirl_casimir_split i]
    exact ((Commute.refl Q).add_left ((Commute.one_left _).smul_left _)).add_left (hc.smul_left _)
  · rw [chain_CasimirTwirl_casimir_split i]
    change Q ^ 2 = (2 : ℂ) • ((Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) * Q) +
      (1 / 2 : ℂ) • Q - (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) ^ 2 +
      (1 / 2 : ℂ) • (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) + (3 / 16 : ℂ) • 1
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, hk]
    module
end DaviesPort.Twirl
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix.Norms.L2Operator
theorem spinProj_eq_cfc (n : ℕ) (s : ℝ) :
    Pi n s = cfc (Set.indicator {s * (s + 1)} (1 : ℝ → ℝ)) (S2tot n) := by
  classical
  let h := S2tot_isHermitian n
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Pi, specProj]
  congr 2
  apply congrArg diagonal
  funext i
  by_cases he : h.eigenvalues i = s * (s + 1) <;> simp [he, Function.comp_def] at *
theorem casimir_mul_Pi (n : ℕ) (s : ℝ) :
    S2tot n * Pi n s = (s * (s + 1)) • Pi n s := by
  rw [spinProj_eq_cfc]
  conv_lhs => lhs; rw [← cfc_id' ℝ (S2tot n) (S2tot_isHermitian n).isSelfAdjoint]
  rw [← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _),
    ← cfc_smul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases h : x = s * (s + 1) <;> simp [h]
end DaviesPort
end
section
namespace DaviesPort.Twirl
open Matrix MFHeisGibbs DaviesMFHeis
local notation "BitObs[" n "]" => Op n
noncomputable abbrev spinProjector (n j : ℕ) := Pi n ((j : ℝ) / 2)
theorem spinProjector_commutes (n j : ℕ) : Commute (spinProjector n j) (S2tot n) := by
  rw [spinProjector, spinProj_eq_cfc]
  exact (Commute.refl _).cfc_real _
private theorem chain_LocalSelection_quadratic_selection {n : ℕ} {Q Y R : BitObs[n]} {s t : ℂ}
    (hY : Y * Q ^ 2 = (2 * t + 1 / 2) • (Y * Q) - (t ^ 2 - t / 2 - 3 / 16) • Y)
    (hR : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R) :
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) • (Y * R) = 0 := by
  have l₀ := congrArg (fun B ↦ B * R) hY
  have r₀ := congrArg (fun B ↦ Y * B) hR
  have l₁ := congrArg (fun B ↦ B * Q * R) hY
  have r₁ := congrArg (fun B ↦ Y * Q * B) hR
  simp only [sq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    at l₀ r₀ l₁ r₁
  linear_combination (norm := module)
    (4 * (t - s)) • l₀ + (2 : ℂ) • (l₁ - r₁) +
      (t + s - 1 / 2 - 2 * (2 * t + 1 / 2)) • (l₀ - r₀)
private theorem chain_LocalSelection_local_selection_polynomial {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ) :
    let t : ℂ := (j : ℂ) / 2 * (j / 2 + 1)
    let s : ℂ := (k : ℂ) / 2 * (k / 2 + 1)
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) •
      (spinProjector n j * siteSpin a i * spinProjector n k) = 0 := by
  intro t s
  let C := totalSpinSquared n
  let P := spinProjector n j
  let R := spinProjector n k
  let S := siteSpin a i
  have hp : P * C = t • P := by
    change spinProjector n j * totalSpinSquared n = _
    rw [totalSpinSquared_eq, (spinProjector_commutes n j).eq]
    have h := casimir_mul_Pi n ((j : ℝ) / 2)
    rw [← Complex.coe_smul (((j : ℝ) / 2) * (j / 2 + 1))] at h
    push_cast at h
    exact h
  have hr : C * R = s • R := by
    change totalSpinSquared n * spinProjector n k = _
    rw [totalSpinSquared_eq]
    have h := casimir_mul_Pi n ((k : ℝ) / 2)
    rw [← Complex.coe_smul (((k : ℝ) / 2) * (k / 2 + 1))] at h
    push_cast at h
    exact h
  obtain ⟨Q, hSQ, hCQ, hQ⟩ := exists_siteComplementCasimir i
  change Q ^ 2 = (2 : ℂ) • (C * Q) + (1 / 2 : ℂ) • Q - C ^ 2 +
    (1 / 2 : ℂ) • C + (3 / 16 : ℂ) • 1 at hQ
  change Commute C Q at hCQ
  have hS : Commute S Q := hSQ a
  have hl : P * Q ^ 2 = (2 * t + 1 / 2) • (P * Q) - (t ^ 2 - t / 2 - 3 / 16) • P := by
    rw [hQ]
    simp only [mul_add, mul_sub, Matrix.mul_smul, sq, ← mul_assoc, hp, Matrix.smul_mul, mul_one]
    module
  have hrl : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R := by
    rw [hQ, hCQ.eq]
    simp only [add_mul, sub_mul, Matrix.smul_mul, sq, mul_assoc, hr, Matrix.mul_smul, one_mul]
    module
  apply chain_LocalSelection_quadratic_selection (Q := Q) (Y := P * S) _ hrl
  calc
    _ = (P * Q ^ 2) * S := by rw [mul_assoc, (hS.pow_right 2).eq, ← mul_assoc]
    _ = _ := by rw [hl]; simp only [sub_mul, Matrix.smul_mul, mul_assoc, hS.eq]
theorem siteSpin_block_eq_zero_of_nonadjacent {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * siteSpin a i * spinProjector n k = 0 := by
  have h := chain_LocalSelection_local_selection_polynomial i a j k
  dsimp only at h
  have hd : (j : ℂ) - k ≠ 0 := by exact_mod_cast (show (j : ℤ) - k ≠ 0 by omega)
  have hm : (j : ℂ) - k - 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k - 2 ≠ 0 by omega)
  have hp : (j : ℂ) - k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k + 2 ≠ 0 by omega)
  have hs : (j : ℂ) + k ≠ 0 := by exact_mod_cast (show (j : ℤ) + k ≠ 0 by omega)
  have h₂ : (j : ℂ) + k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 2 ≠ 0 by omega)
  have h₄ : (j : ℂ) + k + 4 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 4 ≠ 0 by omega)
  apply (smul_eq_zero.mp h).resolve_left
  have hf : ((j : ℂ) - k) * (j + k + 2) * (j - k - 2) * (j - k + 2) *
      (j + k) * (j + k + 4) / 64 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hd h₂) hm) hp) hs) h₄) (by norm_num)
  convert hf using 1
  ring_nf
end DaviesPort.Twirl
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
abbrev BitSpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)
private theorem update_eq_iff {n : ℕ} (i : Fin n) (x y : Fin n → Bool) (b : Bool) :
    Function.update x i b = y ↔ (∀ j ≠ i, x j = y j) ∧ b = y i := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => by simp [hj], by simp⟩
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hj : j = i <;> simp_all
private theorem siteOp_entry {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    siteOp i A x y = ∑ b : Bool, if Function.update x i b = y then A (x i) b else 0 := by
  classical
  simp only [siteOp, Matrix.of_apply, update_eq_iff]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.sum_eq_single (y i)]
    · rw [if_pos ⟨h, rfl⟩]
    · intro b _ hb
      exact if_neg fun hc => hb hc.2
    · simp
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun b _ => if_neg fun hc => h hc.1
theorem pauliAt_apply {n : ℕ} (a : Fin 3) (i : Fin n) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (pauliAt i a) v).ofLp x =
      ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  classical
  change (∑ y : Fin n → Bool, siteOp i (pauli a) x y * v.ofLp y) = _
  simp_rw [siteOp_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_mul]
theorem Stot_apply {n : ℕ} (a : Fin 3) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (Stot n a) v).ofLp x =
      ∑ i : Fin n, (1 / 2 : ℂ) * ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  calc
    _ = (1 / 2 : ℂ) * ∑ i : Fin n, (toEuclideanLin (pauliAt i a) v).ofLp x := by
      simp [Stot, map_smul, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    _ = _ := by simp only [Finset.mul_sum, pauliAt_apply]
end DaviesPort.Spin
end
section
namespace Papers.arxiv_2607_21798
section
def spinMultiplicity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j =>
    (2 * (k + 1) + j).choose (k + 1) - (2 * (k + 1) + j).choose k
theorem spinMultiplicity_eq_binomialDifference (k j : ℕ) :
    spinMultiplicity k j = (2 * k + j).choose k -
      (if k = 0 then 0 else (2 * k + j).choose (k - 1)) := by
  cases k <;> simp [spinMultiplicity]
def spinSectorDimension (k j : ℕ) : ℕ :=
  (j + 1) * spinMultiplicity k j
theorem spinSectorDimension_def (k j : ℕ) :
    spinSectorDimension k j = (j + 1) * spinMultiplicity k j := by
  simp [spinSectorDimension]
theorem spinSectorDimension_mul (k j : ℕ) :
    spinSectorDimension k j * (k + j + 1) = (j + 1) ^ 2 * (2 * k + j).choose k := by
  cases k with
  | zero => simp [spinSectorDimension, spinMultiplicity, sq]
  | succ k =>
    let n := 2 * (k + 1) + j
    have hle : n.choose k ≤ n.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have hratio := Nat.choose_succ_right_eq n k
    have hn : n - k = k + 1 + j + 1 := by dsimp [n]; omega
    rw [hn] at hratio
    change ((j + 1) * (n.choose (k + 1) - n.choose k)) * _ = _ * n.choose (k + 1)
    have hd := Nat.sub_add_cancel hle
    have h : (n.choose (k + 1) - n.choose k) * (k + 1 + j + 1) =
        (j + 1) * n.choose (k + 1) := by
      let d := n.choose (k + 1) - n.choose k
      change d * _ = _
      have he : d * (k + 1 + j + 1) + n.choose k * (k + 1 + j + 1) =
          n.choose (k + 1) * (k + 1 + j + 1) := by
        rw [← Nat.add_mul, hd]
      nlinarith only [he, hratio]
    calc
      _ = (j + 1) * ((n.choose (k + 1) - n.choose k) * (k + 1 + j + 1)) := by ring
      _ = _ := by rw [h]; ring
theorem spinSectorDimension_pos (k j : ℕ) : 0 < spinSectorDimension k j := by
  have h := spinSectorDimension_mul k j
  have hb : 0 < (2 * k + j).choose k := Nat.choose_pos (by omega)
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, Nat.zero_mul] at h
  have : 0 < (j + 1) ^ 2 * (2 * k + j).choose k := by positivity
  omega
end
end Papers.arxiv_2607_21798
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section StarRepAndCasimir
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]
namespace IsSl2StarRep
variable {Sz Sp Sm : V →ₗ[ℂ] V}
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module
end IsSl2StarRep
end StarRepAndCasimir
section SectorAndLadder
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity
namespace IsSl2StarRep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl
private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _
private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]
section InvariantOperator
variable {E : V →ₗ[ℂ] V}
end InvariantOperator
section FiniteDimensionalSpectrum
private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩
variable [FiniteDimensional ℂ V]
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega
end FiniteDimensionalSpectrum
end IsSl2StarRep
end SectorAndLadder
section SpinHalfWitness
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring
end SpinHalfWitness
end Sl2StarRep
end
end
section
section
namespace TauCeti.SU2
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)
theorem ballotMultiplicity_def (n k : ℕ) :
    ballotMultiplicity n k = if k = 0 then 1 else n.choose k - n.choose (k - 1) :=
  (rfl)
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]
theorem choose_pred_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.choose (k - 1) < n.choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt
theorem ballotMultiplicity_pos {n k : ℕ} (hkn : 2 * k ≤ n) :
    0 < ballotMultiplicity n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, if_neg hk]
    exact Nat.sub_pos_of_lt (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn)
end TauCeti.SU2
end
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section SpinHalfTensor
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl
private def countDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card
private theorem two_mul_spinHalfSzWeight {n : ℕ} (σ : Fin n → Fin 2) :
    2 * spinHalfSzWeight n σ = ((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) :=
    fun i ↦ by
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]; norm_num
  have hsum :
      2 * spinHalfSzWeight n σ = ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [spinHalfSzWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, countDown]
  push_cast
  ring
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl
private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  invFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  left_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
  right_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
private theorem spinHalfSzWeight_update {n : ℕ} (σ : Fin n → Fin 2) {i : Fin n} (b c : Fin 2)
    (hb : σ i = b) :
    spinHalfSzWeight n (Function.update σ i c) =
      spinHalfSzWeight n σ - (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if c = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rw [spinHalfSzWeight_apply, spinHalfSzWeight_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (if Function.update σ i c j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, (if σ j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self, hb]
  ring
theorem spinHalfTensorStarRep (n : ℕ) :
    IsSl2StarRep (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSz_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  sp_adjoint_sm x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSp_apply,
      spinHalfTensorSm_apply]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (flipAt i) _ _ fun σ ↦ ?_
    rcases (by omega : σ i = 0 ∨ σ i = 1) with hσ | hσ
    · have hfl1 : flipAt i σ i = 1 := by simp [flipAt, hσ]
      have hfl2 : Function.update σ i 1 = flipAt i σ := by ext j; simp [flipAt, hσ]
      have hfl3 : Function.update (flipAt i σ) i 0 = σ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [flipAt, Function.update_of_ne hj]
      simp [hσ, hfl1, hfl2, hfl3]
    · simp [hσ, show flipAt i σ i = 0 by simp [flipAt, hσ]]
  comm_sp_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, spinHalfTensorSp_apply, spinHalfTensorSm_apply,
      spinHalfTensorSz_apply, spinHalfSzWeight_apply, Complex.ofReal_sum, Finset.sum_mul]
    let off : Fin n → Fin n → ℂ := fun i j ↦
      if i = j then 0 else if σ i = 0 ∧ σ j = 1 then
        v (Function.update (Function.update σ i 1) j 0) else 0
    have hsp : (∑ i : Fin n, if σ i = 0 then ∑ j : Fin n,
        if Function.update σ i 1 j = 1 then
          v (Function.update (Function.update σ i 1) j 0) else 0 else 0) =
        (∑ i : Fin n, if σ i = 0 then v σ else 0) +
          ∑ i : Fin n, ∑ j : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : σ i = 0
      · have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j =
            f i + ∑ j : Fin n, if i = j then 0 else f j := fun f ↦ by
          rw [show f i = ∑ j : Fin n, if i = j then f i else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h0, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ i 1) i 0 = σ by
            ext k; by_cases hk : k = i <;> simp [hk, h0]]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h0, Function.update_of_ne (Ne.symm hij)]
      · simp [h0, off]
    have hsm : (∑ j : Fin n, if σ j = 1 then ∑ i : Fin n,
        if Function.update σ j 0 i = 0 then
          v (Function.update (Function.update σ j 0) i 1) else 0 else 0) =
        (∑ j : Fin n, if σ j = 1 then v σ else 0) +
          ∑ j : Fin n, ∑ i : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : σ j = 1
      · have hsplit : ∀ f : Fin n → ℂ, ∑ i : Fin n, f i =
            f j + ∑ i : Fin n, if i = j then 0 else f i := fun f ↦ by
          rw [show f j = ∑ i : Fin n, if i = j then f j else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h1, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ j 0) j 1 = σ by
            ext k; by_cases hk : k = j <;> simp [hk, h1]]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h1, Function.update_comm hij]
      · simp [h1, off]
    rw [hsp, hsm, Finset.sum_comm (f := off)]
    have hsub : (∑ i : Fin n, if σ i = 0 then v σ else 0) -
        (∑ i : Fin n, if σ i = 1 then v σ else 0) =
        (2 : ℂ) * ∑ i : Fin n,
          ((if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v σ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]
    rw [add_sub_add_comm, sub_self, add_zero, hsub]
  comm_sz_sp := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, spinHalfTensorSz_apply,
      spinHalfTensorSp_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : σ i = 0
    · simp only [h0, ↓reduceIte, spinHalfSzWeight_update σ 0 1 h0]
      push_cast
      ring
    · simp only [h0, ↓reduceIte, mul_zero, sub_self]
  comm_sz_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      PiLp.neg_apply, spinHalfTensorSz_apply, spinHalfTensorSm_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : σ i = 1
    · simp only [h1, ↓reduceIte, spinHalfSzWeight_update σ 1 0 h1]
      push_cast
      ring
    · simp only [h1, ↓reduceIte, mul_zero, sub_self, neg_zero]
theorem finrank_eigenspace_spinHalfTensorSz (n : ℕ) (twoM : ℤ) :
    Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ)) =
      if 0 ≤ (n : ℤ) - twoM ∧ Even ((n : ℤ) - twoM) then
        n.choose (((n : ℤ) - twoM).toNat / 2)
      else 0 := by
  let S := { σ : Fin n → Fin 2 // ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM }
  have hmem : ∀ v : EuclideanSpace ℂ (Fin n → Fin 2),
      v ∈ Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ↔
        ∀ σ : Fin n → Fin 2, ((n : ℤ) - 2 * (countDown σ : ℤ)) ≠ twoM → v σ = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun σ ↦ ?_
    have hdiag : ((2 : ℂ) • spinHalfTensorSz n) v σ =
        (((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) : ℂ) * v σ := by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, spinHalfTensorSz_apply, smul_eq_mul]
      rw [show (2 : ℂ) * (((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ) =
        (((2 * spinHalfSzWeight n σ : ℝ) : ℂ)) * v σ by push_cast; ring,
        two_mul_spinHalfSzWeight]
      push_cast
      rfl
    rw [hdiag, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h heq ↦ ?_, fun h ↦ by
      by_cases heq : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
      · rw [heq]
      · simp [h heq]⟩
    have hdiff : ((((n : ℤ) - 2 * (countDown σ : ℤ) - twoM : ℤ) : ℂ)) * v σ = 0 := by
      rw [Int.cast_sub, sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr heq))
  let e : Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v σ ↦ v.1 σ.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun σ ↦ if hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM then
          f ⟨σ, hs⟩ else 0, (hmem _).mpr fun σ hne ↦ by simp [hne]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun σ ↦ by
        by_cases hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
        · simp [hs]
        · simp [hs, (hmem v.1).mp v.2 σ hs]
      right_inv := fun f ↦ funext fun ⟨σ, hs⟩ ↦ by simp [hs] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  split_ifs with hpar
  · let k := ((n : ℤ) - twoM).toNat / 2
    have hk : twoM = (n : ℤ) - 2 * (k : ℤ) := by rcases hpar.2 with ⟨r, hr⟩; omega
    let equiv : S ≃ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Finset.univ.filter fun i ↦ σ i = 1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by change countDown σ = k; omega⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
          have hcd : countDown (fun i ↦ if i ∈ s then 1 else 0) = s.card := by
            simp only [countDown]
            congr 1
            ext i
            simp
          rw [hcd, (Finset.mem_powersetCard.mp hs).2, ← hk]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1
          · exact h1.symm
          · exact Fin.ext (by omega)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by ext i; simp }
    rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨σ, hσ⟩ ↦ hpar
      ⟨by have hcd_le : countDown σ ≤ n := by
            simpa [countDown] using
              Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ σ i = 1)
          omega, ⟨(countDown σ : ℤ), by omega⟩⟩⟩
theorem finrank_sector_top_spinHalfTensor (n twoS : ℕ) :
    Module.finrank ℂ
        (sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n)
          twoS (twoS : ℤ)) =
      if twoS ≤ n ∧ Even (n - twoS) then
        TauCeti.SU2.ballotMultiplicity n ((n - twoS) / 2)
      else 0 := by
  have hrn := (spinHalfTensorStarRep n).finrank_sector_top_add_finrank_eigenspace twoS
  have hw0 := finrank_eigenspace_spinHalfTensorSz n (twoS : ℤ)
  have hw2 := finrank_eigenspace_spinHalfTensorSz n ((twoS : ℤ) + 2)
  rw [show (twoS : ℂ) + 2 = (((twoS : ℤ) + 2 : ℤ) : ℂ) by push_cast; rfl,
    show (twoS : ℂ) = ((twoS : ℤ) : ℂ) by norm_cast] at hrn
  rw [hw0, hw2] at hrn
  split_ifs with hpar
  · have hcond0 : 0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS) := by
      rcases hpar.2 with ⟨r, hr⟩
      exact ⟨by omega, ⟨r, by omega⟩⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h),
      show ((n : ℤ) - twoS).toNat / 2 = (n - twoS) / 2 by omega] at hrn
    rcases eq_or_ne twoS n with hEq | hne
    · subst twoS
      have hcond2 : ¬ (0 ≤ (n : ℤ) - ((n : ℤ) + 2) ∧ Even ((n : ℤ) - ((n : ℤ) + 2))) := by
        intro h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2)] at hrn
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, add_zero] at hrn
      rw [Nat.sub_self, Nat.zero_div, TauCeti.SU2.ballotMultiplicity_zero]
      omega
    · have hlt : twoS < n := lt_of_le_of_ne hpar.1 hne
      have hcond2 :
          0 ≤ (n : ℤ) - ((twoS : ℤ) + 2) ∧ Even ((n : ℤ) - ((twoS : ℤ) + 2)) := by
        rcases hpar.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r - 1, by omega⟩⟩
      have hkpos : 1 ≤ (n - twoS) / 2 := by rcases hpar.2 with ⟨r, hr⟩; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
        show ((n : ℤ) - ((twoS : ℤ) + 2)).toNat / 2 = (n - twoS) / 2 - 1 by omega,
        hk, Nat.add_sub_cancel, ← hk] at hrn
      rw [hk, TauCeti.SU2.ballotMultiplicity_succ, ← hk]
      omega
  · have hcond0 : ¬ (0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS)) := by
      rintro ⟨h0, ⟨r, hr⟩⟩
      exact hpar ⟨by omega, ⟨r.toNat, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0)] at hrn
    omega
end SpinHalfTensor
open TauCeti.SU2
theorem ballotMultiplicity_tensor_spin (n twoS : ℕ) (hle : twoS ≤ n) (heven : Even (n - twoS)) :
    0 < ballotMultiplicity n ((n - twoS) / 2) ∧
      ballotMultiplicity n ((n - twoS) / 2) =
        if twoS = n then 1
        else n.choose ((n - twoS) / 2) - n.choose ((n - twoS) / 2 - 1) := by
  refine ⟨ballotMultiplicity_pos (by omega), ?_⟩
  rw [ballotMultiplicity_def]
  rcases heven with ⟨r, hr⟩
  split_ifs <;> first | rfl | omega
end Sl2StarRep
end
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
theorem spinBits_apply {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    spinBits σ i = finTwoEquiv (σ i) := by rfl
noncomputable def spinBasis (n : ℕ) :
    BitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)
theorem spinBasis_apply {n : ℕ} (v : BitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl
private theorem update_bit {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2) :
    spinBits (Function.update σ i c) = Function.update (spinBits σ) i (finTwoEquiv c) := by
  funext j
  by_cases h : j = i <;> simp [spinBits, h]
theorem cartesian_z {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, Stot_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hu : Function.update (spinBits σ) i false = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]
  · have hu : Function.update (spinBits σ) i true = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]
private theorem spinModel_TensorSpectrum_cartesian_raise {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v +
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring
private theorem spinModel_TensorSpectrum_cartesian_lower {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v -
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : BitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
private theorem spinModel_TensorSpectrum_inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)
private theorem spinModel_TensorSpectrum_cartesian_casimir (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    S2tot n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  simp only [S2tot, ← pow_two]
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (Stot n 0 + Complex.I • Stot n 1) = spinHalfTensorSp n := by
  apply spinModel_TensorSpectrum_inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (spinModel_TensorSpectrum_cartesian_raise (n := n))
theorem inSpinBasis_S2tot (n : ℕ) :
    inSpinBasis n (S2tot n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (Stot n 2) = spinHalfTensorSz n := spinModel_TensorSpectrum_inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (Stot n 0 - Complex.I • Stot n 1) =
      spinHalfTensorSm n := by
    apply spinModel_TensorSpectrum_inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (spinModel_TensorSpectrum_cartesian_lower (n := n))
  rw [spinModel_TensorSpectrum_cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (BitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (S2tot n)) (casimirEigenvalue j)
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_S2tot, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_S2tot]
    exact mem_casimirSector_iff.mp hw
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
theorem trace_specProj {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (h : H.IsHermitian) (r : ℝ) :
    (specProj h r).trace = (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) : ℂ) := by
  classical
  have hcard : (Finset.univ.filter (fun i : d => h.eigenvalues i = r)).card =
      Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) := by
    rw [← (isSymmetric_toEuclideanLin_iff.mpr h).card_filter_eigenvalues_eq finrank_euclideanSpace]
    apply Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (h.eigenvalues i = r) ↔ ((h.eigenvalues i : ℂ) = (r : ℂ))
    exact Complex.ofReal_inj.symm
  rw [← hcard, specProj, Matrix.trace_mul_cycle]
  change ((star h.eigenvectorUnitary : Matrix d d ℂ) * (h.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal _).trace = _
  rw [Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Finset.sum_boole]
end DaviesPort.Spin
end
section
namespace Papers.arxiv_2607_21798
section
abbrev SpinLevel (n : ℕ+) := Fin ((n : ℕ) / 2 + 1)
def twiceSectorSpin (n : ℕ+) (k : SpinLevel n) : ℕ := (n : ℕ) - 2 * (k : ℕ)
theorem twiceSectorSpin_add (n : ℕ+) (k : SpinLevel n) :
    2 * (k : ℕ) + twiceSectorSpin n k = (n : ℕ) := by
  have := k.isLt
  unfold twiceSectorSpin
  omega
end
end Papers.arxiv_2607_21798
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
private noncomputable def grid (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2
private theorem grid_cast (n : ℕ+) (u : SpinLevel n) :
    ((grid n u * (grid n u + 1) : ℝ) : ℂ) = casimirEigenvalue (twiceSectorSpin n u) := by
  simp [grid, casimirEigenvalue_def]
theorem trace_Pi_grid (n : ℕ+) (u : SpinLevel n) :
    (Pi n ((twiceSectorSpin n u : ℝ) / 2)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [Pi, trace_specProj]
  change (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (S2tot n))
    ((grid n u * (grid n u + 1) : ℝ) : ℂ)) : ℂ) = _
  rw [grid_cast]
  change (Module.finrank ℂ (physicalSpinSector n (twiceSectorSpin n u)) : ℂ) = _
  exact_mod_cast ((congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _))
private theorem grid_inj (n : ℕ+) :
    Function.Injective (fun u : SpinLevel n => grid n u * (grid n u + 1)) := by
  intro u v h
  have he := congrArg Complex.ofReal h
  rw [grid_cast, grid_cast] at he
  have hj := casimirEigenvalue_inj he
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  exact Fin.ext (by omega)
private theorem eigenvalues_in_grid (n : ℕ+) (i : Fin (n : ℕ) → Bool) :
    ∃ u : SpinLevel n, (S2tot_isHermitian n).eigenvalues i = grid n u * (grid n u + 1) := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let r := h.eigenvalues i
  let T := toEuclideanLin (S2tot n)
  let v := h.eigenvectorBasis i
  have heig : v ∈ Module.End.eigenspace T (r : ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext x
    simpa [T, v, r, Matrix.toLpLin_apply, Complex.coe_smul] using congrFun (h.mulVec_eigenvectorBasis i) x
  by_contra hno
  have hperp : v ∈ (⨆ j, physicalSpinSector n j)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    apply (Submodule.mem_iInf _).mpr
    intro j w hw
    by_cases hvalid : j ≤ (n : ℕ) ∧ Even ((n : ℕ) - j)
    · have hdiff : casimirEigenvalue j ≠ (r : ℂ) := by
        intro hsame
        obtain ⟨hle, k, hk⟩ := hvalid
        let u : SpinLevel n := ⟨k, by omega⟩
        have hj : twiceSectorSpin n u = j := by
          have hu := twiceSectorSpin_add n u
          change 2 * k + _ = _ at hu
          omega
        apply hno
        refine ⟨u, Complex.ofReal_injective ?_⟩
        rw [grid_cast, hj]
        exact hsame.symm
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).orthogonalFamily_eigenspaces hdiff ⟨w, hw⟩ ⟨v, heig⟩
    · have hz : Module.finrank ℂ (physicalSpinSector n j) = 0 := by
        rw [finrank_physicalSpinSector, if_neg hvalid, mul_zero]
      have : w = 0 := by simpa [Submodule.finrank_eq_zero.mp hz] using hw
      simp [this]
  rw [iSup_physicalSpinSector, Submodule.top_orthogonal_eq_bot] at hperp
  exact (h.eigenvectorBasis.toBasis.ne_zero i) (by simpa [v] using hperp)
theorem sum_Pi_grid (n : ℕ+) :
    (∑ u : SpinLevel n, Pi n ((twiceSectorSpin n u : ℝ) / 2)) = 1 := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let U : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ := h.eigenvectorUnitary
  change ∑ u : SpinLevel n, (U * Matrix.diagonal (fun i =>
    if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0) * Uᴴ) = 1
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag (i : Fin (n : ℕ) → Bool) :
      (∑ u : SpinLevel n, (if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0)) = 1 := by
    obtain ⟨v,hv⟩ := eigenvalues_in_grid n i
    change h.eigenvalues i = _ at hv
    simp [hv, (grid_inj n).eq_iff]
  have hfun : (∑ u : SpinLevel n, (fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
      then (1 : ℂ) else 0)) = (fun _ => (1 : ℂ)) := by funext i; simpa using hdiag i
  have hsum := map_sum (Matrix.diagonalAddMonoidHom (Fin (n : ℕ) → Bool) ℂ)
    (fun u : SpinLevel n => fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
        then (1 : ℂ) else 0) Finset.univ
  change Matrix.diagonal _ = ∑ u : SpinLevel n, Matrix.diagonal _ at hsum
  rw [← hsum, hfun, Matrix.diagonal_one, mul_one]
  exact h.eigenvectorUnitary.property.2
end DaviesPort.Spin
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
private theorem variance_PhysicalMoment_casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hzx hyz
end DaviesPort
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
open Papers.arxiv_2607_21798
namespace DaviesPort
end DaviesPort
end
section
namespace DaviesPort
open MFHeisGibbs DaviesMFHeis Matrix Papers.arxiv_2607_21798
noncomputable def gridSpin (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2
theorem gridSpin_eq (n : ℕ+) (u : SpinLevel n) :
    gridSpin n u = (n : ℝ) / 2 - u := by
  have h : 2 * (u : ℝ) + twiceSectorSpin n u = (n : ℝ) := by
    exact_mod_cast twiceSectorSpin_add n u
  unfold gridSpin
  linarith
end DaviesPort
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
variable {ι d a : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [Fintype a]
omit [DecidableEq d] in
theorem projector_component (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    P v * sectorComponent E P J ω =
      ∑ u, if E v - E u = ω then P v * J * P u else 0 := by
  classical
  simp only [sectorComponent, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero,
    ← mul_assoc, hP, ite_mul, zero_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
omit [DecidableEq d] in
private theorem component_gain (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    let B := sectorComponent E P J ω
    Bᴴ * P v * B =
      ∑ u, if E v - E u = ω then P u * (Jᴴ * P v * J) * P u else 0 := by
  classical
  intro B
  have hpp (A : Matrix d d ℂ) : P v * (P v * A) = P v * A := by
    rw [← mul_assoc, hP, if_pos rfl]
  have heq : Bᴴ * P v * B = (P v * B)ᴴ * (P v * B) := by
    simp only [Matrix.conjTranspose_mul, hstar, mul_assoc, hpp]
  rw [heq]
  change (P v * sectorComponent E P J ω)ᴴ * (P v * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E v - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (k : ι) : E v - E k = ω ↔ k = u := by
      constructor
      · intro hk
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, hpp]
  · push Not at hex
    simp [hex]
omit [DecidableEq ι] [Fintype d] [DecidableEq d] in
private theorem frequency_sum (E : ι → ℝ) (f : ι → ℝ)
    (hf : ∀ u, f u ∈ sectorFrequencies E) (w : ℝ → ℝ) (X : a → ι → Matrix d d ℂ) :
    ∑ ω ∈ sectorFrequencies E, w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, w (f u) • ∑ q, X q u := by
  classical
  have hex (ω : ℝ) : w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, if f u = ω then w ω • (∑ q, X q u) else 0 := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : f u = ω <;> simp [hu]
  simp_rw [hex]
  rw [Finset.sum_comm]
  simp [hf]
omit [DecidableEq d] in
private theorem component_gain_block (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (k : ι) (X : Matrix d d ℂ)
    (hL : P k * X = X) (hR : X * P k = X) (J : Matrix d d ℂ) (ω : ℝ) :
    let B := sectorComponent E P J ω
    Bᴴ * X * B = ∑ u, if E k - E u = ω then P u * (Jᴴ * X * J) * P u else 0 := by
  intro B
  have heq : Bᴴ * X * B = (P k * B)ᴴ * X * (P k * B) := by
    rw [Matrix.conjTranspose_mul, hstar, mul_assoc Bᴴ (P k) X, hL,
      ← mul_assoc (Bᴴ * X) (P k) B, mul_assoc Bᴴ X (P k), hR]
  rw [heq]
  change (P k * sectorComponent E P J ω)ᴴ * X * (P k * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E k - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (v : ι) : E k - E v = ω ↔ v = u := by
      constructor
      · intro hv
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, ← mul_assoc X (P k), hR, hL]
  · push Not at hex
    simp [hex]
end
end Papers.arxiv_2607_21798
end
section
namespace DaviesPort.Radial
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable abbrev spinLevelEnergy (n : ℕ+) (u : SpinLevel n) := energy n (gridSpin n u)
noncomputable abbrev spinLevelProjector (n : ℕ+) (u : SpinLevel n) := Pi n (gridSpin n u)
theorem spinLevelEnergy_injective (n : ℕ+) : Function.Injective (spinLevelEnergy n) := by
  intro u v h
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  change -(gridSpin n u * (gridSpin n u + 1)) / (n : ℕ) =
    -(gridSpin n v * (gridSpin n v + 1)) / (n : ℕ) at h
  have he := (div_left_inj' hn).mp h
  have hnnu : 0 ≤ gridSpin n u := by unfold gridSpin; positivity
  have hnnv : 0 ≤ gridSpin n v := by unfold gridSpin; positivity
  have hz : (gridSpin n u - gridSpin n v) * (gridSpin n u + gridSpin n v + 1) = 0 := by
    nlinarith only [he]
  have hspin := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))
  rw [gridSpin_eq, gridSpin_eq] at hspin
  apply Fin.ext
  exact_mod_cast (show (u : ℝ) = v by linarith)
theorem Hn_eigenspaceProj (n : ℕ+) (s : ℝ) :
    PaperLib.Matrix.eigenspaceProj (Hn n) (energy n s) = Pi n s := by
  let r : ℝ := -((n : ℕ) : ℝ)⁻¹
  have hr : r ≠ 0 := by dsimp [r]; exact neg_ne_zero.mpr (inv_ne_zero (by exact_mod_cast n.ne_zero))
  have hH : Hn n = r • S2tot n := by
    change (-((n : ℕ) : ℂ)⁻¹) • S2tot n = r • S2tot n
    rw [← Complex.coe_smul]
    simp [r]
  have hE : energy n s = r * (s * (s + 1)) := by unfold energy r; ring
  rw [PaperLib.Matrix.eigenspaceProj_def, hH, hE, spinProj_eq_cfc,
    ← cfc_comp_const_mul r _ _ (((S2tot n).finite_real_spectrum.image _).continuousOn _)
      (S2tot_isHermitian n).isSelfAdjoint]
  apply cfc_congr
  intro t _
  simp [Set.indicator, mul_right_inj' hr]
private theorem energyProjector_mul (n : ℕ+) (x y : ℝ) :
    PaperLib.Matrix.eigenspaceProj (Hn n) x * PaperLib.Matrix.eigenspaceProj (Hn n) y =
      if x = y then PaperLib.Matrix.eigenspaceProj (Hn n) x else 0 := by
  classical
  simp only [PaperLib.Matrix.eigenspaceProj_def]
  rw [← cfc_mul _ _ _ ((Hn n).finite_real_spectrum.continuousOn _)
    ((Hn n).finite_real_spectrum.continuousOn _)]
  split_ifs with he
  · subst y
    apply cfc_congr
    intro t _
    by_cases ht : t = x <;> simp [ht]
  · rw [← cfc_zero ℝ (Hn n)]
    apply cfc_congr
    intro t _
    by_cases ht : t = x <;> simp [ht, he]
theorem spinLevelProjector_mul (n : ℕ+) (u v : SpinLevel n) :
    spinLevelProjector n u * spinLevelProjector n v =
      if u = v then spinLevelProjector n u else 0 := by
  change Pi n _ * Pi n _ = if u = v then Pi n _ else 0
  simp only [← Hn_eigenspaceProj, energyProjector_mul]
  exact if_congr (spinLevelEnergy_injective n).eq_iff rfl rfl
theorem energy_mem_iff (n : ℕ+) (μ : ℝ) :
    μ ∈ energyLevels (Hn n) (Hn_isHermitian n) ↔ ∃ u, spinLevelEnergy n u = μ := by
  classical
  let H := Hn (n : ℕ)
  have hH : H.IsHermitian := Hn_isHermitian n
  change μ ∈ (energyLevels H hH : Set ℝ) ↔ _
  rw [energyLevels_eq_spectrum]
  constructor
  · intro hμ
    by_contra! hnone
    have hz : PaperLib.Matrix.eigenspaceProj H μ = 0 := by
      calc
        _ = PaperLib.Matrix.eigenspaceProj H μ * (∑ u : SpinLevel n, Pi n (gridSpin n u)) := by
          have hs : (∑ u : SpinLevel n, Pi n (gridSpin n u)) = 1 := Spin.sum_Pi_grid n
          rw [hs, mul_one]
        _ = 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_eq_zero
          intro u _
          change PaperLib.Matrix.eigenspaceProj (Hn n) μ * Pi n (gridSpin n u) = 0
          rw [← Hn_eigenspaceProj, energyProjector_mul, if_neg (Ne.symm (hnone u))]
    rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H] at hz
    have he := cfc_eq_cfc_iff_eqOn (ha := hH.isSelfAdjoint)
      (hf := H.finite_real_spectrum.continuousOn _)
      (hg := H.finite_real_spectrum.continuousOn _) |>.mp hz
    simpa using he hμ
  · rintro ⟨u, rfl⟩
    by_contra hno
    have hz : PaperLib.Matrix.eigenspaceProj H (spinLevelEnergy n u) = 0 := by
      rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H]
      apply cfc_congr
      intro x hx
      have hne : x ≠ spinLevelEnergy n u := by rintro rfl; exact hno hx
      simp [hne]
    change PaperLib.Matrix.eigenspaceProj (Hn n) (energy n (gridSpin n u)) = 0 at hz
    rw [Hn_eigenspaceProj] at hz
    have ht := Spin.trace_Pi_grid n u
    change (Pi n (gridSpin n u)).trace = _ at ht
    rw [hz, Matrix.trace_zero] at ht
    exact (Nat.cast_ne_zero.mpr (spinSectorDimension_pos u _).ne' : (spinSectorDimension u
      (twiceSectorSpin n u) : ℂ) ≠ 0) ht.symm
noncomputable def spinLevelEnergyEquiv (n : ℕ+) : SpinLevel n ≃ energyLevels (Hn n) (Hn_isHermitian n) :=
  Equiv.ofBijective (fun u ↦ ⟨spinLevelEnergy n u, (energy_mem_iff n _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ spinLevelEnergy_injective n (congrArg Subtype.val h), fun μ ↦ by
      obtain ⟨u, hu⟩ := (energy_mem_iff n μ.val).mp μ.property
      exact ⟨u, Subtype.ext hu⟩⟩
end DaviesPort.Radial
end
section
namespace DaviesPort.Bandwidth
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
private theorem grid_mem (n : ℕ+) (u : SpinLevel n) : gridSpin n u ∈ spins n := by
  rw [gridSpin_eq]
  exact Finset.mem_image.mpr ⟨u.val, Finset.mem_range.mpr u.isLt, rfl⟩
theorem bohr_zero_of_adjacent_bound (n : ℕ+) {Ω : ℝ} (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ s ∈ spins n, s + 1 ∈ spins n → |energy n (s + 1) - energy n s| ≤ Ω)
    (i : Fin (n : ℕ)) (a : Fin 3) (ω : ℝ) (hω : Ω < |ω|) :
    bohrComp (Hn_isHermitian n) (spinAt i a) ω = 0 := by
  classical
  have adj {u v : SpinLevel n} (h : twiceSectorSpin n u + 2 = twiceSectorSpin n v) :
      |Radial.spinLevelEnergy n v - Radial.spinLevelEnergy n u| ≤ Ω := by
    have h' : gridSpin n v = gridSpin n u + 1 := by
      unfold gridSpin
      rw [← h, Nat.cast_add, Nat.cast_ofNat]
      ring
    simpa only [Radial.spinLevelEnergy, ← h'] using
      hΩ (gridSpin n u) (grid_mem n u) (h' ▸ grid_mem n v)
  unfold bohrComp
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  split_ifs with hxy
  · obtain ⟨u, rfl⟩ := (Radial.energy_mem_iff n x).mp hx
    obtain ⟨v, rfl⟩ := (Radial.energy_mem_iff n y).mp hy
    have hp (w : SpinLevel n) :
        specProj (Hn_isHermitian n) (Radial.spinLevelEnergy n w) = Pi n (gridSpin n w) := by
      rw [HeisenbergPort.specProj_cfc]
      exact Radial.Hn_eigenspaceProj n _
    rw [hp, hp]
    apply Twirl.siteSpin_block_eq_zero_of_nonadjacent
    · intro hj
      have hz : Radial.spinLevelEnergy n u = Radial.spinLevelEnergy n v := by
        simp only [Radial.spinLevelEnergy, gridSpin, hj]
      rw [hz, sub_self] at hxy
      subst ω
      simp at hω
      linarith
    · intro hj
      have hle := adj hj
      rw [abs_sub_comm, hxy] at hle
      linarith
    · intro hj
      have hle := adj hj
      rw [hxy] at hle
      linarith
  · rfl
theorem adjacent_energy_le_one (n : ℕ+) (s : ℝ) (hs : s ∈ spins n)
    (hs' : s + 1 ∈ spins n) : |energy n (s + 1) - energy n s| ≤ 1 := by
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hs'
  obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hs
  change (n : ℝ) / 2 - (j : ℝ) = s + 1 at he
  change (n : ℝ) / 2 - (k : ℝ) = s at hk'
  have hk₁ : 2 * k ≤ (n : ℕ) := by
    have := Finset.mem_range.mp hk
    omega
  have hs0 : 0 ≤ s := by
    have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk₁
    linarith
  have hn : 0 < (n : ℝ) := by positivity
  have e : energy n (s + 1) - energy n s = -((2*s + 2) / n) := by
    unfold energy
    ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_one hn]
  linarith [Nat.cast_nonneg (α := ℝ) j]
theorem spin_bandwidth (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (a : Fin 3) (ω : ℝ)
    (hω : bohrComp (Hn_isHermitian n) (spinAt i a) ω ≠ 0) : |ω| ≤ 1 := by
  by_contra! h
  exact hω (bohr_zero_of_adjacent_bound ⟨n, hn⟩ zero_le_one
    (adjacent_energy_le_one ⟨n, hn⟩) i a ω h)
end DaviesPort.Bandwidth
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem band_filter_floor {n : ℕ} (β : ℝ) (hβ : 0 ≤ β) (f : ℝ → ℂ)
    (A : Op n) (hA : ∀ w : ℝ, bohrComp (Hn_isHermitian n) A w ≠ 0 → |w| ≤ 1)
    (ε : ℝ) (x : EuclideanSpace ℂ (Fin n → Bool))
    (hx : (Hn n).toEuclideanLin x = (ε : ℂ) • x) :
    mf β f ^ 2 * ‖A.toEuclideanLin x‖^2 ≤
      ‖(bohrFilter (Hn_isHermitian n) (fun w => fTilde f (β*w)) A).toEuclideanLin x‖^2 := by
  have hm : 0 ≤ mf β f := Real.sInf_nonneg (by rintro _ ⟨_,_,rfl⟩; positivity)
  have bound (w : ℝ) (hw : bohrComponent (Hn n) (Hn_isHermitian n) w A ≠ 0) :
      mf β f ≤ ‖fTilde f (β*w)‖ := by
    have hw' := hA w (mission_bohr_component w A ▸ hw)
    have hband : |β*w| ≤ β := by rw [abs_mul, abs_of_nonneg hβ]; simpa using mul_le_mul_of_nonneg_left hw' hβ
    exact csInf_le ⟨0, by rintro _ ⟨_,_,rfl⟩; positivity⟩ ⟨β*w,abs_le.mp hband,rfl⟩
  have h := filter_bound_on_eigenvector (Hn n) (Hn_isHermitian n) A ε x hx _ hm (fun w _ => bound w)
  rw [mission_bohr_frequencies] at h
  simpa only [bohrFilter, bohr, mission_bohr_component] using h
theorem pair_bohr_add {n : ℕ} (A B : Op n) (w : ℝ) : bohrComp (Hn_isHermitian n) (A+B) w =
    bohrComp (Hn_isHermitian n) A w + bohrComp (Hn_isHermitian n) B w := by
  simp only [bohrComp, mul_add, add_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp
theorem pair_filter_floor {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (hβ : 0 ≤ β) (f : ℝ → ℂ)
    (i j : Fin n) (a : Fin 3) (ε : ℝ) (x : EuclideanSpace ℂ (Fin n → Bool))
    (hx : (Hn n).toEuclideanLin x = (ε : ℂ) • x) :
    mf β f ^ 2 * ‖(pauliAt i a + pauliAt j a).toEuclideanLin x‖^2 ≤
      ‖(Bjump β f i a + Bjump β f j a).toEuclideanLin x‖^2 := by
  have hband (w : ℝ) (hw : bohrComp (Hn_isHermitian n) (pauliAt i a + pauliAt j a) w ≠ 0) : |w| ≤ 1 := by
    by_contra! h
    have zero (k : Fin n) : sig k a w = 0 := by
      rw [sig_twice]
      have z := not_imp_not.mpr (DaviesPort.Bandwidth.spin_bandwidth n hn k a w) (not_le.mpr h)
      simp [not_ne_iff.mp z]
    rw [pair_bohr_add, show bohrComp _ (pauliAt i a) w = 0 from zero i,
      show bohrComp _ (pauliAt j a) w = 0 from zero j, add_zero] at hw
    exact hw rfl
  have h := band_filter_floor β hβ f _ hband ε x hx
  simpa only [Bjump, sigFilter, bohrFilter, pair_bohr_add, smul_add, Finset.sum_add_distrib] using h
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort DaviesPort.SpinSymmetry
namespace PhaseDiagram
theorem pair_pauli_square {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ a : Fin 3, (pauliAt i a + pauliAt j a)^2 = (4 : ℂ) • ((1 : Op n) + swapOp i j) := by
  have twice (i : Fin n) (a : Fin 3) : pauliAt i a = (2 : ℂ) • spinAt i a := by
    rw [spinAt_eq_half, smul_smul]
    norm_num
  have localSum (k : Fin n) : ∑ a : Fin 3, spinAt k a * spinAt k a = (3/4 : ℂ) • (1 : Op n) := by
    simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have swap : swapOp j i = swapOp i j := by rw [swapOp, swapOp, Equiv.swap_comm]
  simp only [twice, ← smul_add, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum, add_mul, mul_add, Finset.sum_add_distrib, localSum,
    pair_spin hij, pair_spin hij.symm, swap]
  module
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped InnerProductSpace
namespace PhaseDiagram
theorem pair_pauli_norm_form {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℂ (Fin n → Bool)) :
    ∑ a : Fin 3, ‖(pauliAt i a + pauliAt j a).toEuclideanLin x‖^2 =
      (inner ℂ x (((4 : ℂ) • ((1 : Op n) + swapOp i j)).toEuclideanLin x)).re := by
  let A (a : Fin 3) := pauliAt i a + pauliAt j a
  have dot (a : Fin 3) : ‖(A a).toEuclideanLin x‖^2 =
      (inner ℂ x (((A a)^2).toEuclideanLin x)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr ((pauliAt_isHermitian i a).add (pauliAt_isHermitian j a))
    have square : ((A a)^2).toEuclideanLin x = (A a).toEuclideanLin ((A a).toEuclideanLin x) := by
      simp [sq, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
    exact congrArg Complex.re ((h x ((A a).toEuclideanLin x)).trans (by rw [square]))
  change (∑ a, ‖(A a).toEuclideanLin x‖^2) = _
  simp only [dot, ← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, ← map_sum]
  rw [show (∑ a, (A a)^2) = (4 : ℂ) • ((1 : Op n) + swapOp i j) from pair_pauli_square hij]
theorem triplet_pauli_norm {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℂ (Fin n → Bool)) (hx : (swapOp i j).toEuclideanLin x = x) :
    ∑ a : Fin 3, ‖(pauliAt i a + pauliAt j a).toEuclideanLin x‖^2 = 8 * ‖x‖^2 := by
  rw [pair_pauli_norm_form hij]
  have one : (1 : Op n).toEuclideanLin x = x := by simp [Matrix.toEuclideanLin_apply]
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, one, hx, inner_smul_right,
    inner_add_right, Complex.mul_re, Complex.add_re, inner_self_eq_norm_sq]
  norm_num [← Complex.ofReal_pow]
  <;> ring
theorem filtered_triplet_lower {n : ℕ} {i j : Fin n} (hij : i ≠ j) (hn : 1 ≤ n)
    (β : ℝ) (hβ : 0 ≤ β) (f : ℝ → ℂ) (ε : ℝ) (x : EuclideanSpace ℂ (Fin n → Bool))
    (he : (Hn n).toEuclideanLin x = (ε : ℂ) • x) (hs : (swapOp i j).toEuclideanLin x = x) :
    8 * mf β f ^ 2 * ‖x‖^2 ≤ ∑ a : Fin 3, ‖(Bjump β f i a + Bjump β f j a).toEuclideanLin x‖^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => pair_filter_floor hn β hβ f i j a ε x he)
  rw [← Finset.mul_sum, triplet_pauli_norm hij x hs] at h
  linarith only [h]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis HeisenbergPort
namespace PhaseDiagram
variable {d J : Type} [Fintype d] [DecidableEq d] [Fintype J]
noncomputable def pairedGain (A B : J → Matrix d d ℂ) (X : Matrix d d ℂ) := ∑ j, (A j)ᴴ * X * B j
private theorem spectral_pair_gain {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : J → Matrix d d ℂ)
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let D := fun w => ((specFinset hH).product (specFinset hH)).filter (fun p ↦ p.1 - p.2 = w)
    let P := specProj hH
    pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X =
      ∑ q ∈ D μ, ∑ p ∈ D ν, (P p.2)ᴴ * jumpTwirl A ((P p.1)ᴴ * X * P q.1) * P q.2 := by
  classical
  intro D P
  have hc (j : J) (w : ℝ) : bohrComp hH (A j) w = ∑ p ∈ D w, P p.1 * A j * P p.2 := by
    simp only [D, P, Finset.sum_filter, bohrComp]
    exact (Finset.sum_product' _ _ _).symm
  simp only [pairedGain, jumpTwirl, hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
theorem frequency_pair_covariant (U : Matrix.unitaryGroup d ℂ) {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (A : J → Matrix d d ℂ) (hHU : Commute H U.val)
    (hT : ∀ Y, (Unitary.conjStarAlgAut ℂ _ U) (jumpTwirl A Y) = jumpTwirl A ((Unitary.conjStarAlgAut ℂ _ U) Y))
    (ν μ : ℝ) (X : Matrix d d ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ U
    φ (pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) X) =
      pairedGain (fun j ↦ bohrComp hH (A j) ν) (fun j ↦ bohrComp hH (A j) μ) (φ X) := by
  intro φ
  change ∀ Y, φ (jumpTwirl A Y) = jumpTwirl A (φ Y) at hT
  have hP (e : ℝ) : φ (specProj hH e) = specProj hH e := by
    change U.val * specProj hH e * U.valᴴ = _
    have h : Commute (specProj hH e) U.val := by rw [specProj_cfc]; exact hHU.cfc_real _
    rw [← h.eq, mul_assoc, (show U.val * U.valᴴ = 1 from U.property.2), mul_one]
  have hpstar (e : ℝ) : φ (specProj hH e)ᴴ = (specProj hH e)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [spectral_pair_gain, spectral_pair_gain, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem bohr_filter_sandwich {d : Type} [Fintype d] [DecidableEq d]
    {H X Y : Matrix d d ℂ} (hH : H.IsHermitian) (hX : Commute H X) (hY : Commute H Y)
    (A : Matrix d d ℂ) (f : ℝ → ℂ) :
    X * bohrFilter hH f A * Y = bohrFilter hH f (X*A*Y) := by
  have proj {Z : Matrix d d ℂ} (hZ : Commute H Z) (u : ℝ) : Commute (specProj hH u) Z := by
    rw [HeisenbergPort.specProj_cfc]; exact hZ.cfc_real _
  have block (u v : ℝ) :
      X * (specProj hH u * A * specProj hH v) * Y = specProj hH u * (X*A*Y) * specProj hH v := by
    simp only [mul_assoc]
    rw [(proj hX u).symm.left_comm, (proj hY v).eq]
  simp only [bohrFilter, bohrComp, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_ite, ite_mul, mul_zero, zero_mul, block]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped InnerProductSpace
namespace PhaseDiagram
theorem bohr_filter_annihilator {d : Type} [Fintype d] [DecidableEq d]
    {H A Q : Matrix d d ℂ} (hH : H.IsHermitian) (hQ : Commute H Q)
    (hA : A * Q = 0) (f : ℝ → ℂ) : bohrFilter hH f A * Q = 0 := by
  have h := bohr_filter_sandwich hH (Commute.one_right H) hQ A f
  simpa only [one_mul, hA, bohrFilter, bohrComp, mul_zero, zero_mul, ite_self,
    Finset.sum_const_zero, smul_zero] using h
theorem singlet_pauli_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℂ (Fin n → Bool)) (hx : (swapOp i j).toEuclideanLin x = -x) (a : Fin 3) :
    (pauliAt i a + pauliAt j a).toEuclideanLin x = 0 := by
  have one : (1 : Op n).toEuclideanLin x = x := by simp
  have h := pair_pauli_norm_form hij x
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, one, hx,
    add_neg_cancel, smul_zero, inner_zero_right, Complex.zero_re] at h
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp h a (Finset.mem_univ _)
  simpa only [map_add, LinearMap.add_apply] using norm_eq_zero.mp (sq_eq_zero_iff.mp z)
theorem pair_filter_singlet {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a : Fin 3)
    (β : ℝ) (f : ℝ → ℂ) :
    (Bjump β f i a + Bjump β f j a) * (1 - swapOp i j) = 0 := by
  let S := swapOp i j
  have hS : Sᴴ = S := by
    rw [show S = swapOp i j from rfl, swapOp, DaviesPort.SpinSymmetry.permU_adjoint, Equiv.swap_inv]
  have sqS : S * S = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (DaviesPort.SpinSymmetry.permU_unitary (Equiv.swap i j))
    change S * Sᴴ = 1 at h
    rwa [hS] at h
  have hH : Commute (Hn n) S :=
    (DaviesPort.SpinSymmetry.permU_commutes_casimir (Equiv.swap i j)).symm.smul_left _
  have raw : (pauliAt i a + pauliAt j a) * (1-S) = 0 := by
    apply Matrix.toEuclideanLin.injective
    ext x : 1
    have prod (A B : Op n) : (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
    have anti : S.toEuclideanLin ((1-S).toEuclideanLin x) = -((1-S).toEuclideanLin x) := by
      rw [← prod, mul_sub, mul_one, sqS, ← neg_sub, map_neg, LinearMap.neg_apply]
    rw [prod, singlet_pauli_zero hij _ anti, map_zero, LinearMap.zero_apply]
  have z := bohr_filter_annihilator (Hn_isHermitian n) ((Commute.one_right _).sub_right hH) raw
    (fun w => fTilde f (β*w))
  simpa only [Bjump, sigFilter, bohrFilter, pair_bohr_add, smul_add, Finset.sum_add_distrib] using z
end PhaseDiagram
end
section
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensor (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensor_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensor A * tensor B = tensor (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem tensor_adjoint (A : Fin n → Matrix Bool Bool ℂ) :
    (tensor A)ᴴ = tensor (fun i ↦ (A i)ᴴ) := by
  ext x y
  simp [tensor, Matrix.conjTranspose_apply]
private theorem siteOp_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensor (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensor, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
private theorem tensor_update_apply (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (B : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    tensor (Function.update A i B) x y =
      (∏ j ∈ Finset.univ.erase i, A j (x j) (y j)) * B (x i) (y i) := by
  unfold tensor
  rw [Matrix.of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
private noncomputable def depolarize (B : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  (B.trace / 2) • 1 - (1 / 4 : ℂ) • B
private theorem local_conjugations (B : Matrix Bool Bool ℂ) :
    ∑ a : Fin 3, ((1 / 2 : ℂ) • pauli a) * (B * ((1 / 2 : ℂ) • pauli a)) = depolarize B := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Fin.sum_univ_three, depolarize, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_bool, pauli, Matrix.one_apply, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring
private theorem twirl_tensor (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (tensor A) = ∑ i, tensor (Function.update A i (depolarize (A i))) := by
  simp only [pauliTwirl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  apply Finset.sum_congr rfl
  intro i _
  have conjugate (a : Fin 3) : spinAt i a * (tensor A * spinAt i a) =
      tensor (Function.update A i (((1/2 : ℂ) • pauli a) * (A i * ((1/2 : ℂ) • pauli a)))) := by
    rw [spinAt, siteOp_tensor, tensor_mul, tensor_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [conjugate]
  ext x y
  rw [Matrix.sum_apply]
  simp only [tensor_update_apply, ← Finset.mul_sum]
  congr 1
  simpa only [Matrix.sum_apply] using congrFun (congrFun (local_conjugations (A i)) (x i)) (y i)
private theorem depolarize_covariant (U : Matrix.specialUnitaryGroup Bool ℂ) (B : Matrix Bool Bool ℂ) :
    depolarize ((U : Matrix Bool Bool ℂ) * B * (U : Matrix Bool Bool ℂ)ᴴ) =
      (U : Matrix Bool Bool ℂ) * depolarize B * (U : Matrix Bool Bool ℂ)ᴴ := by
  let g : Matrix Bool Bool ℂ := U
  have h₁ : gᴴ * g = 1 := U.property.1.1
  have h₂ : g * gᴴ = 1 := U.property.1.2
  change depolarize (g * B * gᴴ) = g * depolarize B * gᴴ
  rw [depolarize, Matrix.trace_mul_cycle, h₁, one_mul, depolarize]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    Matrix.smul_mul, h₂]
private theorem perm_conjugate_apply (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X * (permU π)ᴴ) x y = X (x ∘ π) (y ∘ π) := by
  have mul_left (x z : Fin n → Bool) : (permU π * X) x z = X (x ∘ π) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
    · simp [permU, Function.comp_def]
    · intro w _ hw
      have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
      simp [permU, h]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · rw [mul_left]
    simp [Matrix.conjTranspose_apply, permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, y k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [Matrix.conjTranspose_apply, permU, h]
  · simp
private theorem delta_tensor (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    Delta g π (tensor A) = tensor (fun i ↦ g * A (π.symm i) * gᴴ) := by
  have hp : permU π * tensor A * (permU π)ᴴ = tensor (fun i ↦ A (π.symm i)) := by
    ext x y
    rw [perm_conjugate_apply]
    change (∏ i, A i (x (π i)) (y (π i))) = ∏ i, A (π.symm i) (x i) (y i)
    simpa using Equiv.prod_comp π (fun i ↦ A (π.symm i) (x i) (y i))
  change (tensor (fun _ ↦ g) * permU π) * tensor A * (tensor (fun _ ↦ g) * permU π)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = tensor (fun _ : Fin n ↦ g) * (permU π * tensor A * (permU π)ᴴ) *
          (tensor (fun _ : Fin n ↦ g))ᴴ := by simp only [mul_assoc]
    _ = _ := by rw [hp, tensor_adjoint, tensor_mul, tensor_mul]
private theorem commute_tensor (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (A : Fin n → Matrix Bool Bool ℂ) :
    pauliTwirl n (Delta U.val π (tensor A)) = Delta U.val π (pauliTwirl n (tensor A)) := by
  rw [delta_tensor, twirl_tensor, twirl_tensor, map_sum]
  rw [← Equiv.sum_comp π (fun i ↦ tensor (Function.update (fun k ↦ U.val * A (π.symm k) * U.valᴴ)
    i (depolarize (U.val * A (π.symm i) * U.valᴴ))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [delta_tensor, π.symm_apply_apply, depolarize_covariant]
  congr 1
  funext j
  by_cases h : j = π i
  · simp [h]
  · have hj : π.symm j ≠ i := fun he ↦ h (by rw [← he, π.apply_symm_apply])
    simp [h, hj]
private theorem tensor_single (x y : Fin n → Bool) :
    tensor (fun i ↦ Matrix.single (x i) (y i) (1 : ℂ)) = Matrix.single x y 1 := by
  ext a b
  classical
  by_cases h : x = a ∧ y = b
  · rcases h with ⟨rfl,rfl⟩
    simp [tensor, Matrix.single]
  · have hi : ∃ i, x i ≠ a i ∨ y i ≠ b i := by
      by_contra! hg
      exact h ⟨funext fun i ↦ (hg i).1, funext fun i ↦ (hg i).2⟩
    obtain ⟨i,hi⟩ := hi
    rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
    change (∏ j, Matrix.single (x j) (y j) (1 : ℂ) (a j) (b j)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ha | hb <;> simp_all
theorem lemma_B_4 (n : ℕ) (U : Matrix.specialUnitaryGroup Bool ℂ) (σ : Equiv.Perm (Fin n))
    (X : Op n) :
    pauliTwirl n (Delta U.val σ X) = Delta U.val σ (pauliTwirl n X) := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry (i j : Fin n → Bool) (z : ℂ) :
      pauliTwirl n (Delta U.val σ (Matrix.single i j z)) =
        Delta U.val σ (pauliTwirl n (Matrix.single i j z)) := by
    rw [single, ← tensor_single]
    simp only [map_smul, commute_tensor U σ]
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, hentry]
end DaviesPort.TwirlCovariance
namespace DaviesPort.TwirlCovariance
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort.TwirlCovariance
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry DaviesPort.TwirlCovariance
namespace PhaseDiagram
variable {n : ℕ}
abbrev PhaseCovariant (T : Module.End ℂ (Op n)) : Prop := ∀ (g : Matrix.specialUnitaryGroup Bool ℂ)
    (π : Equiv.Perm (Fin n)) (X : Op n), T (Delta g.val π X) = Delta g.val π (T X)
private abbrev atom (n : ℕ) (j : Fin n × Fin 3) : Op n := pauliAt j.1 j.2
private theorem raw_gain (X : Op n) : jumpTwirl (atom n) X = (4:ℂ) • pauliTwirl n X := by
  simp only [atom, jumpTwirl, Fintype.sum_prod_type, pauliTwirl, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Finset.smul_sum,
    DaviesMissionPort.spinAt_eq_half, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (pauliAt_isHermitian _ _).eq, mul_assoc]
  norm_num
theorem pauli_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) (X : Op n) :
    jumpTwirl (atom n) (Delta g.val π X) = Delta g.val π (jumpTwirl (atom n) X) := by
  rw [raw_gain, raw_gain, map_smul, lemma_B_4]
noncomputable def frequencyTransition (k : ℝ → ℝ → ℂ) (n : ℕ) : Module.End ℂ (Op n) :=
  ∑ j : Fin n × Fin 3, ∑ ν ∈ bohr n, ∑ μ ∈ bohr n,
    k ν μ • conjMap (sig j.1 j.2 ν)ᴴ (sig j.1 j.2 μ)
theorem frequency_apply (k : ℝ → ℝ → ℂ) (X : Op n) : frequencyTransition k n X =
    ∑ ν ∈ bohr n, ∑ μ ∈ bohr n, k ν μ • pairedGain
      (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X := by
  simp only [frequencyTransition, LinearMap.sum_apply, LinearMap.smul_apply, pairedGain, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_comm
theorem fixed_pair_gain_covariant (g : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n))
    (ν μ : ℝ) (X : Op n) :
    pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) (Delta g.val π X) =
      Delta g.val π (pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 ν) (fun j : Fin n × Fin 3 => sig j.1 j.2 μ) X) := by
  let U := symmetryRep n (g,π)
  let φ := Unitary.conjStarAlgAut ℂ _ U
  have base (Y : Op n) : φ (jumpTwirl (atom n) Y) = jumpTwirl (atom n) (φ Y) :=
    (pauli_gain_covariant g π Y).symm
  exact (frequency_pair_covariant U (Hn_isHermitian n) (atom n) (Hn_commutes _ _) base ν μ X).symm
theorem frequency_transition_covariant (k : ℝ → ℝ → ℂ) (n : ℕ) : PhaseCovariant (frequencyTransition k n) := by
  intro g π X
  simp only [frequency_apply, map_sum, map_smul, fixed_pair_gain_covariant]
theorem coherent_transition (h : ℝ → ℂ) : transC h n = frequencyTransition (fun ν μ => star (h ν) * h μ) n := by
  classical
  ext1 X
  simp only [transC, frequencyTransition, Fintype.sum_prod_type, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  change (sigFilter h i a)ᴴ * X * sigFilter h i a = _
  simp only [sigFilter, bohrFilter, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sig, bohr, conjMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  simp only [mul_comm (h _) (star (h _))]
end PhaseDiagram
end
section
namespace MFHeisGibbs
open Matrix DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry DaviesMissionPort
theorem rotation_sector_commutes {n : ℕ} : Rn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • ∑ a : Fin 3, Stot n a * Stot n a)
  apply Commute.smul_right
  apply Commute.sum_right
  intro a _
  exact (show Commute X (Stot n a) from hX a).mul_right (hX a)
theorem permutation_sector_commutes {n : ℕ} : Pn n ⊆ commH n := by
  intro X hX
  change Commute X ((-(n : ℂ)⁻¹) • S2tot n)
  apply Commute.smul_right
  have spinsum (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
    simp only [Stot, spinAt_eq_half, Finset.smul_sum]
  have pairs : S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
    simp only [S2tot, ← spinsum, Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [pairs]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [pair_spin hij.ne]
    exact ((show Commute X (swapOp i j) from hX i j hij).smul_right _).sub_right ((Commute.one_right _).smul_right _)
  · simp only [← sq, localSpin_sq, Finset.sum_const, Finset.card_fin]
    exact ((Commute.one_right _).smul_right _).smul_right _
  · rw [pair_spin hji.ne', show swapOp i j = swapOp j i by rw [swapOp, swapOp, Equiv.swap_comm]]
    exact ((show Commute X (swapOp j i) from hX j i hji).smul_right _).sub_right ((Commute.one_right _).smul_right _)
end MFHeisGibbs
end
section
open Matrix MFHeisGibbs DaviesPort.SpinSymmetry
namespace PhaseDiagram
variable {n : ℕ}
theorem covariant_rate_commutes (T : Op n → Op n)
    (h : ∀ (π : Equiv.Perm (Fin n)) X, T (Delta 1 π X) = Delta 1 π (T X)) : Commute (Hn n) (T 1) := by
  apply Commute.symm
  apply permutation_sector_commutes
  intro i j _
  let P := permU (Equiv.swap i j)
  have hu := permU_unitary (Equiv.swap i j)
  have h1 : P * Pᴴ = 1 := hu.2
  have h2 : Pᴴ * P = 1 := hu.1
  have e := h (Equiv.swap i j) 1
  change T ((tensorPow n 1 * P) * 1 * (tensorPow n 1 * P)ᴴ) = (tensorPow n 1 * P) * T 1 * (tensorPow n 1 * P)ᴴ at e
  rw [tensorPow_one, one_mul, mul_one, h1] at e
  change T 1 * P = P * T 1
  simpa [mul_assoc, h2] using congrArg (· * P) e
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem sig_reflect {n : ℕ} (i : Fin n) (a : Fin 3) (u : ℝ) :
    sig i a (-u) = (sig i a u)ᴴ := by
  simp only [sig, mission_bohr_component, bohrComponent]
  have h := sectorComponent_adjoint (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ))
    (fun μ => PaperLib.Matrix.eigenspaceProj (Hn n) μ.val)
    (fun μ => PaperLib.Matrix.isHermitian_eigenspaceProj (Hn n) μ.val) (pauliAt i a) u
  rw [(pauliAt_isHermitian i a).eq] at h
  exact h.symm
theorem bohr_closed_neg (n : ℕ) (u : ℝ) : -u ∈ bohr n ↔ u ∈ bohr n := by
  rw [bohr, HeisenbergPort.bohrFrequencies_subtype]
  exact neg_mem_sectorFrequencies _ _
end PhaseDiagram
end
section
open MFHeisGibbs Complex
open scoped ComplexConjugate
namespace PhaseDiagram
theorem symmetrized_reflect {f : ℝ → ℂ} (hf : KMSRel f) (x : ℝ) :
    fTilde f (-x) = conj (fTilde f x) := by
  rw [fTilde, fTilde, hf.2 (-x), neg_neg]
  simp only [map_mul, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped InnerProductSpace ComplexConjugate
namespace PhaseDiagram
theorem filtered_pauli_hermitian {n : ℕ} (β : ℝ) {f : ℝ → ℂ} (hf : KMSRel f)
    (i : Fin n) (a : Fin 3) : (Bjump β f i a).IsHermitian := by
  change (∑ u ∈ bohr n, fTilde f (β*u) • sig i a u)ᴴ = _
  change _ = ∑ u ∈ bohr n, fTilde f (β*u) • sig i a u
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_equiv (Equiv.neg ℝ) (bohr_closed_neg n · |>.symm)
  intro u _
  simp only [Equiv.neg_apply, Matrix.conjTranspose_smul, sig_reflect, mul_neg, symmetrized_reflect hf]
  rfl
noncomputable def pairEnergy {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (i j : Fin n) : Op n :=
  (1 / 2 : ℂ) • ∑ a : Fin 3, (Bjump β f i a + Bjump β f j a)^2
theorem pair_energy_hermitian {n : ℕ} (β : ℝ) {f : ℝ → ℂ} (hf : KMSRel f) (i j : Fin n) :
    (pairEnergy β f i j).IsHermitian := by
  change (pairEnergy β f i j)ᴴ = _
  simp only [pairEnergy, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, sq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_add, (filtered_pauli_hermitian β hf _ _).eq,
    star_div₀, star_one, star_ofNat]
theorem pair_energy_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) (β : ℝ) {f : ℝ → ℂ} (hf : KMSRel f) :
    pairEnergy β f i j * swapOp i j = pairEnergy β f i j ∧
    swapOp i j * pairEnergy β f i j = pairEnergy β f i j := by
  have annih : pairEnergy β f i j * (1 - swapOp i j) = 0 := by
    simp only [pairEnergy, Matrix.smul_mul, Finset.sum_mul, sq, mul_assoc, pair_filter_singlet hij,
      mul_zero, Finset.sum_const_zero, smul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at annih
  have h := congrArg Matrix.conjTranspose annih.symm
  have hs : (swapOp i j)ᴴ = swapOp i j := by
    rw [swapOp, DaviesPort.SpinSymmetry.permU_adjoint, Equiv.swap_inv]
  exact ⟨annih.symm, by simpa only [Matrix.conjTranspose_mul, hs, (pair_energy_hermitian β hf i j).eq] using h⟩
theorem pair_energy_sectors {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (β : ℝ) (hβ : 0 ≤ β) {f : ℝ → ℂ} (hf : KMSRel f) :
    pairEnergy β f i j * ((1 / 2 : ℂ) • (1-swapOp i j)) = 0 ∧
    ∀ (ε : ℝ) (x : EuclideanSpace ℂ (Fin n → Bool)),
      (Hn n).toEuclideanLin x = (ε : ℂ) • x → (swapOp i j).toEuclideanLin x = x →
      4 * mf β f ^ 2 * ‖x‖ ^ 2 ≤ (inner ℂ x ((pairEnergy β f i j).toEuclideanLin x)).re := by
  constructor
  · simp only [pairEnergy, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, sq, mul_assoc,
      pair_filter_singlet hij, mul_zero, Finset.sum_const_zero, smul_zero]
  · intro ε x he hs
    let A (a : Fin 3) := Bjump β f i a + Bjump β f j a
    have hj (a : Fin 3) : (inner ℂ x (((A a)^2).toEuclideanLin x)).re =
        ‖(A a).toEuclideanLin x‖^2 := by
      have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr
        ((filtered_pauli_hermitian β hf i a).add (filtered_pauli_hermitian β hf j a))
      have prod : ((A a)^2).toEuclideanLin x = (A a).toEuclideanLin ((A a).toEuclideanLin x) := by
        simp [sq, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
      rw [prod, ← h x ((A a).toEuclideanLin x)]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have bound := filtered_triplet_lower hij (by have := i.isLt; omega) β hβ f ε x he hs
    change 8 * mf β f ^ 2 * ‖x‖^2 ≤ ∑ a, ‖(A a).toEuclideanLin x‖^2 at bound
    change _ ≤ (inner ℂ x (((1/2 : ℂ) • ∑ a, (A a)^2).toEuclideanLin x)).re
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right,
      inner_sum, Complex.mul_re, Complex.re_sum, hj]
    norm_num
    linarith
end PhaseDiagram
end
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem eigenspaceProj_mul_eigenspaceProj_of_ne (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
end PaperLib.Matrix
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped InnerProductSpace
theorem zero_mem_bohr {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) : 0 ∈ bohrFrequencies H hH := by
  let j := Classical.arbitrary d
  let μ : energyLevels H hH := ⟨hH.eigenvalues j, by
    change hH.eigenvalues j ∈ (energyLevels H hH : Set ℝ)
    rw [energyLevels_eq_spectrum]
    exact hH.eigenvalues_mem_spectrum_real j⟩
  exact Finset.mem_image.mpr ⟨(μ, μ), Finset.mem_univ _, sub_self _⟩
theorem commuting_bohr_eq {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (A : Matrix d d ℂ) (h : Commute H A) (ω : ℝ) :
    bohrComponent H hH ω A = if ω = 0 then A else 0 := by
  classical
  have hn {ν : ℝ} (hν : ν ≠ 0) : bohrComponent H hH ν A = 0 := by
    unfold bohrComponent sectorComponent
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · change (p.1 : ℝ) - p.2 = ν at hp
      have hne : (p.1 : ℝ) ≠ p.2 := by intro he; rw [he, sub_self] at hp; exact hν hp.symm
      rw [(PaperLib.Matrix.commute_eigenspaceProj_of_commute h _).eq, mul_assoc,
        PaperLib.Matrix.eigenspaceProj_mul_eigenspaceProj_of_ne H hne, mul_zero]
    · rfl
  split_ifs with hw
  · subst ω
    calc
      _ = ∑ ν ∈ bohrFrequencies H hH, bohrComponent H hH ν A := by
        symm
        exact Finset.sum_eq_single 0 (fun i _ hi ↦ hn hi) (fun h ↦ (h (zero_mem_bohr H hH)).elim)
      _ = A := sum_bohrComponent H hH A
  · exact hn hw
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMissionPort
namespace PhaseDiagram
variable {n : ℕ}
noncomputable def bohrFilterMap (n : ℕ) (h : ℝ → ℂ) : Module.End ℂ (Op n) :=
  ∑ w ∈ bohr n, h w • ∑ b ∈ specFinset (Hn_isHermitian n), ∑ a ∈ specFinset (Hn_isHermitian n),
    if b - a = w then conjMap (specProj (Hn_isHermitian n) b) (specProj (Hn_isHermitian n) a) else 0
theorem bohrFilterMap_apply (h : ℝ → ℂ) (X : Op n) :
    bohrFilterMap n h X = bohrFilter (Hn_isHermitian n) h X := by
  classical
  simp only [bohrFilterMap, bohrFilter, bohrComp, LinearMap.sum_apply, LinearMap.smul_apply, bohr]
  apply Finset.sum_congr rfl
  intro w _
  apply congrArg (h w • ·)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl
private theorem zero_mem (n : ℕ) : 0 ∈ bohr n := by
  let H := Hn_isHermitian n
  let e := H.eigenvalues (fun _ => false)
  have he : e ∈ specFinset H := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  exact Finset.mem_image.mpr ⟨(e,e),Finset.mem_product.mpr ⟨he,he⟩,sub_self _⟩
theorem sum_pauli (n : ℕ) (a : Fin 3) : ∑ i : Fin n, pauliAt i a = (2 : ℂ) • Stot n a := by
  simp [Stot, smul_smul]
theorem sum_filtered (n : ℕ) (a : Fin 3) (h : ℝ → ℂ) :
    ∑ i : Fin n, sigFilter h i a = (2 * h 0) • Stot n a := by
  classical
  change ∑ i : Fin n, bohrFilter (Hn_isHermitian n) h (pauliAt i a) = _
  simp_rw [← bohrFilterMap_apply]
  rw [← map_sum, sum_pauli, map_smul, bohrFilterMap_apply]
  have hc : Commute (Hn n) (Stot n a) := (DaviesPort.casimir_commutes n a).smul_left _
  simp only [bohrFilter, mission_bohr_component, commuting_bohr_eq _ _ _ hc]
  rw [Finset.sum_eq_single 0]
  · simp [smul_smul]
  · intro b _ hb; simp [hb]
  · exact fun h => (h (zero_mem n)).elim
private theorem heis_sum (t : ℝ) (F : Fin n → Op n) :
    ∑ i, heisEvol t (F i) = heisEvol t (∑ i, F i) := by
  simp [heisEvol, Finset.mul_sum, Finset.sum_mul]
open scoped Matrix.Norms.L2Operator in
theorem sum_evolved_Bjump (β t : ℝ) (f : ℝ → ℂ) (a : Fin 3) :
    ∑ i : Fin n, heisEvol t (Bjump β f i a) = (2 * f 0) • Stot n a := by
  rw [heis_sum]
  simp only [Bjump, sum_filtered, mul_zero, fTilde, zero_div, Real.exp_zero,
    Complex.ofReal_one, one_mul, heisEvol, Matrix.mul_smul, Matrix.smul_mul]
  apply congrArg (_ • ·)
  have hc : Commute (Stot n a) (Hn n) := ((DaviesPort.casimir_commutes n a).smul_left _).symm
  have h : Commute (Stot n a) ((-(Complex.I * (t : ℂ))) • Hn n) := hc.smul_right _
  let : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℂ _
  simpa only [neg_smul, neg_neg] using h.exp_neg_mul_mul_exp_eq_self
end PhaseDiagram
end
section
section
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section CommutatorSemiringAlgebra
namespace QuantumInformation
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
end QuantumInformation
end CommutatorRingAlgebra
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliZOp_comp_pauliXOp_same (i : Fin n) :
    pauliZOp i ∘ₗ pauliXOp i = Complex.I • pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [h, ← mul_assoc]
lemma pauliXOp_comp_pauliYOp_same (i : Fin n) :
    pauliXOp i ∘ₗ pauliYOp i = Complex.I • pauliZOp i := by ext ψ x; cases h : x i <;> simp [h]
lemma pauliYOp_comp_pauliZOp_same (i : Fin n) :
    pauliYOp i ∘ₗ pauliZOp i = Complex.I • pauliXOp i := by ext ψ x; cases h : x i <;> simp [h]
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
lemma commutatorOp_pauliZOp_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliZOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij]
lemma commutatorOp_pauliXOp_pauliYOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliYOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm j i x]
lemma commutatorOp_pauliYOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliYOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]; ring
end QuantumInformation
end
end
section
section
namespace XXXSpinChain
open QuantumInformation
open scoped BigOperators InnerProductSpace
section SiteSwap
def bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool := fun k ↦ x (Equiv.swap i j k)
@[simp, grind =] lemma bitSwap_apply {N : ℕ} (i j : Fin N) (x : Fin N → Bool) (k : Fin N) :
    bitSwap i j x k = x (Equiv.swap i j k) := by rfl
private lemma bitSwap_of_eq {N : ℕ} {i j : Fin N} {x : Fin N → Bool} (h : x i = x j) :
    bitSwap i j x = x := by
  ext k; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
def siteSwapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitSwap i j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] lemma siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (siteSwapOp i j ψ).ofLp x = ψ.ofLp (bitSwap i j x) := by rfl
end SiteSwap
section SpinLadderAndDot
noncomputable def pauliDotOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j
@[simp, grind =] lemma pauliDotOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    pauliDotOp i j ψ =
      pauliXOp i (pauliXOp j ψ) + pauliYOp i (pauliYOp j ψ) + pauliZOp i (pauliZOp j ψ) := by rfl
private lemma bitFlip_bitFlip_eq_bitSwap {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : Fin N → Bool} (hneq : x i ≠ x j) : bitFlip j (bitFlip i x) = bitSwap i j x := by
  ext m; by_cases hmi : m = i
  · rw [hmi]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
  · by_cases hmj : m = j
    · rw [hmj]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
    · simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]
end SpinLadderAndDot
section Symmetries
end Symmetries
end XXXSpinChain
end
end
section
section
open Polynomial RCLike
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {x : EuclideanSpace 𝕜 n} (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin (cfc f A) x = (f μ : 𝕜) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  classical
  set s : Finset ℝ := (finite_real_spectrum (A := A)).toFinset ∪ {μ}
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval : toEuclideanLin (aeval A (q.map (algebraMap ℝ 𝕜))) =
      aeval (toEuclideanLin A) (q.map (algebraMap ℝ 𝕜)) :=
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis) A _).symm
  rw [hcfc, haeval,
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩]
  rw [← hq μ (by simp [s]), ofReal_eval, eval_map_algebraMap]
end Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation XXXSpinChain
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped InnerProductSpace
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
noncomputable def spinBasis (n : ℕ) :
    QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)
theorem spinBasis_apply {n : ℕ} (v : QubitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl
private theorem update_flip {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2)
    (h : finTwoEquiv c = !(finTwoEquiv (σ i))) :
    spinBits (Function.update σ i c) = bitFlip i (spinBits σ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [spinBits, bitFlip] using h
  · simp [spinBits, bitFlip, hj]
private theorem cartesian_apply {n : ℕ} (a : Fin 3) (v : QubitSpace n) (b : Fin n → Bool) :
    (toEuclideanLin (collectiveSpin n a) v).ofLp b =
      ∑ i : Fin n, (1 / 2 : ℂ) * (toEuclideanLin (sitePauli a i) v).ofLp b := by
  simp [collectiveSpin, siteSpin, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
private theorem cartesian_z {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, cartesian_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [sitePauli_z, toEuclideanLin_pauliSiteZ, pauliZOp_apply, spinBasis_apply, spinBits, h,
      bitSpin, finTwoEquiv]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_raise {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v +
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hf := update_flip σ i 1 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_lower {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v -
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
  · have hf := update_flip σ i 0 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : QubitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    totalSpinSquared n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  change (∑ a : Fin 3, collectiveSpin n a ^ 2) = _
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (collectiveSpin n 0 + Complex.I • collectiveSpin n 1) = spinHalfTensorSp n := by
  apply Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (Papers_arxiv_2607_21798_TensorSpectrum_cartesian_raise (n := n))
theorem inSpinBasis_totalSpinSquared (n : ℕ) :
    inSpinBasis n (totalSpinSquared n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (collectiveSpin n 2) = spinHalfTensorSz n := Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (collectiveSpin n 0 - Complex.I • collectiveSpin n 1) =
      spinHalfTensorSm n := by
    apply Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (Papers_arxiv_2607_21798_TensorSpectrum_cartesian_lower (n := n))
  rw [Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (QubitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (totalSpinSquared n)) (casimirEigenvalue j)
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_totalSpinSquared, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_totalSpinSquared]
    exact mem_casimirSector_iff.mp hw
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end Papers.arxiv_2607_21798
end
end
section
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem spectral_projectors_orthogonal (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
theorem eigenspaceProj_eq_zero_of_notMem_spectrum {A : Matrix d d 𝕜} {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) : eigenspaceProj A μ = 0 := by
  rw [eigenspaceProj_def, ← cfc_zero ℝ A]
  exact cfc_congr fun x hx ↦ Set.indicator_of_notMem (by simp [ne_of_mem_of_not_mem hx hμ]) 1
theorem eigenspaceProj_mul_self (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ * eigenspaceProj A μ = eigenspaceProj A μ := by
  rw [eigenspaceProj_def, ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem isStarProjection_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    IsStarProjection (eigenspaceProj A μ) :=
  ⟨eigenspaceProj_mul_self A μ, (isHermitian_eigenspaceProj A μ).isSelfAdjoint⟩
set_option maxHeartbeats 1500000 in
theorem IsHermitian.toEuclideanLin_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) :
    toEuclideanLin (eigenspaceProj A μ) =
      (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection := by
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  let v := hA.eigenvectorBasis i
  have he : toEuclideanLin A v = ((hA.eigenvalues i : ℝ) : 𝕜) • v := by
    ext j
    simpa [v, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hA.mulVec_eigenvectorBasis i) j
  change toEuclideanLin (eigenspaceProj A μ) v = (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v
  rw [eigenspaceProj_def]
  rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ he]
  by_cases h : hA.eigenvalues i = μ
  · have hv : v ∈ Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜) :=
      Module.End.mem_eigenspace_iff.mpr (h ▸ he)
    simpa [h, v] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · have hv : v ∈ (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜))ᗮ := by
      intro w hw
      exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces
        (show (μ : 𝕜) ≠ (hA.eigenvalues i : 𝕜) from fun heq ↦ h (RCLike.ofReal_injective heq.symm)) ⟨w, hw⟩ ⟨v, Module.End.mem_eigenspace_iff.mpr he⟩
    simpa [h, v] using ((Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection_apply_eq_zero_iff.mpr hv).symm
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def doubledSpins (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ Even (n - j)
theorem mem_doubledSpins {n j : ℕ} : j ∈ doubledSpins n ↔ j ≤ n ∧ Even (n - j) := by
  simp [doubledSpins]
noncomputable def spinProjector (n j : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  PaperLib.Matrix.eigenspaceProj (totalSpinSquared n) ((j / 2 : ℝ) * (j / 2 + 1))
theorem spinProjector_isStarProjection (n j : ℕ) : IsStarProjection (spinProjector n j) :=
  PaperLib.Matrix.isStarProjection_eigenspaceProj _ _
theorem spinProjector_toEuclideanLin (n j : ℕ) :
    toEuclideanLin (spinProjector n j) = (physicalSpinSector n j).starProjection := by
  rw [spinProjector, PaperLib.Matrix.IsHermitian.toEuclideanLin_eigenspaceProj
    (totalSpinSquared_isHermitian n)]
  simp [physicalSpinSector, casimirEigenvalue_def]
theorem spinProjector_on_spinSector {n j k : ℕ} {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n k) :
    toEuclideanLin (spinProjector n j) v = if j = k then v else 0 := by
  rw [spinProjector_toEuclideanLin]
  by_cases hj : j = k
  · subst k
    simpa using (Submodule.starProjection_eq_self_iff.mpr hv)
  · rw [if_neg hj]
    apply (physicalSpinSector n j).starProjection_apply_eq_zero_iff.mpr
    intro w hw
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (totalSpinSquared_isHermitian n)
    exact h.orthogonalFamily_eigenspaces (casimirEigenvalue_inj.ne hj) ⟨w, hw⟩ ⟨v, hv⟩
private theorem ext_spinSectors {n : ℕ} {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : ∀ j (v : QubitSpace n), v ∈ physicalSpinSector n j →
      toEuclideanLin A v = toEuclideanLin B v) : A = B := by
  apply Matrix.toEuclideanLin.injective
  have hker : ⊤ ≤ LinearMap.ker (toEuclideanLin A - toEuclideanLin B) := by
    rw [← iSup_physicalSpinSector n]
    exact iSup_le fun j v hv ↦ sub_eq_zero.mpr (h j v hv)
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (hker (Submodule.mem_top (x := v)))
private theorem zero_in_missing_sector {n k : ℕ} (hk : k ∉ doubledSpins n)
    {v : QubitSpace n} (hv : v ∈ physicalSpinSector n k) : v = 0 := by
  have hdim : Module.finrank ℂ (physicalSpinSector n k) = 0 := by
    rw [finrank_physicalSpinSector, if_neg (fun h ↦ hk (mem_doubledSpins.mpr h)), mul_zero]
  simpa [Submodule.finrank_eq_zero.mp hdim] using hv
theorem workingHamiltonian_on_spinSector (n : ℕ+) (j : ℕ) {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n j) :
    toEuclideanLin (workingHamiltonian n) v = (workingEnergy n (j / 2) : ℂ) • v := by
  have he := Module.End.mem_eigenspace_iff.mp hv
  rw [workingHamiltonian_def, map_smul, LinearMap.smul_apply, he, smul_smul, workingEnergy_def,
    casimirEigenvalue_def]
  push_cast
  congr 1
  ring
theorem workingHamiltonian_cfc_resolution (n : ℕ+) (f : ℝ → ℝ) :
    cfc f (workingHamiltonian n) =
      ∑ j ∈ doubledSpins n, (f (workingEnergy n (j / 2)) : ℂ) • spinProjector n j := by
  apply ext_spinSectors
  intro k v hv
  rw [Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (hamiltonians_isHermitian n).2 f (μ := workingEnergy n (k / 2))
    (workingHamiltonian_on_spinSector n k hv), map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [smul_ite, hk]
  · simp [zero_in_missing_sector hk hv]
theorem trace_spinProjector (n j : ℕ) :
    (spinProjector n j).trace = (Module.finrank ℂ (physicalSpinSector n j) : ℂ) := by
  have h : LinearMap.IsProj (physicalSpinSector n j)
      (toEuclideanLin (spinProjector n j)) := by
    rw [spinProjector_toEuclideanLin]
    exact ⟨(physicalSpinSector n j).starProjection_apply_mem,
      fun _ hv ↦ Submodule.starProjection_eq_self_iff.mpr hv⟩
  rw [← h.trace, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
theorem spinProjector_mul_casimir (n j : ℕ) :
    spinProjector n j * totalSpinSquared n =
      (((j / 2 : ℝ) * (j / 2 + 1) : ℝ) : ℂ) • spinProjector n j :=
  PaperLib.Matrix.IsHermitian.eigenspaceProj_mul (totalSpinSquared_isHermitian n) _
theorem spinProjector_mul (n j k : ℕ) :
    spinProjector n j * spinProjector n k = if j = k then spinProjector n j else 0 := by
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
  · rw [if_neg h]
    apply PaperLib.Matrix.spectral_projectors_orthogonal
    intro he
    apply h
    apply Sl2StarRep.casimirEigenvalue_inj
    simpa [Sl2StarRep.casimirEigenvalue_def] using congrArg Complex.ofReal he
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem sum_doubledSpins_eq_sum_levels {M : Type*} [AddCommMonoid M] (n : ℕ+) (f : ℕ → M) :
    ∑ j ∈ doubledSpins n, f j = ∑ u : SpinLevel n, f (twiceSectorSpin n u) := by
  symm
  apply Finset.sum_bij (fun u _ ↦ twiceSectorSpin n u)
  · intro u _
    have hu := twiceSectorSpin_add n u
    exact mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
  · intro a _ b _ hab
    have ha := twiceSectorSpin_add n a
    have hb := twiceSectorSpin_add n b
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hj, k, hk⟩ := mem_doubledSpins.mp hj
    let u : SpinLevel n := ⟨k, by omega⟩
    refine ⟨u, Finset.mem_univ _, ?_⟩
    have hu := twiceSectorSpin_add n u
    change 2 * k + twiceSectorSpin n u = _ at hu
    omega
  · intro _ _
    rfl
theorem trace_spinProjector_level (n : ℕ+) (u : SpinLevel n) :
    (spinProjector n (twiceSectorSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [trace_spinProjector]
  congr 1
  exact (congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _)
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
noncomputable def spinAdjoint {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    Module.End ℂ (Matrix d d ℂ) :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
@[simp] theorem spinAdjoint_apply {d : Type*} [Fintype d] (A X : Matrix d d ℂ) :
    spinAdjoint A X = A * X - X * A := rfl
noncomputable def observableCasimir (n : ℕ) :
    Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  ∑ a, (spinAdjoint (collectiveSpin n a)) ^ 2
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem siteSpin_commute_of_ne {n : ℕ} (a b : Fin 3) {i j : Fin n} (hij : i ≠ j) :
    Commute (siteSpin a i) (siteSpin b j) := by
  have hp : Commute (sitePauli a i) (sitePauli b j) := by
    change _ * _ = _ * _
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    · simp only [sitePauli_x, toEuclideanLin_pauliSiteX]
      exact sub_eq_zero.mp (commutatorOp_pauliXOp i j)
    · simp only [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY]
      exact sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij)
    · simp only [sitePauli_x, sitePauli_z, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteZ]
      exact (sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij.symm)).symm
    · simp only [sitePauli_y, sitePauli_x, toEuclideanLin_pauliSiteY, toEuclideanLin_pauliSiteX]
      exact (sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm)).symm
    · simp only [sitePauli_y, toEuclideanLin_pauliSiteY]
      exact sub_eq_zero.mp (commutatorOp_pauliYOp i j)
    · simp only [sitePauli_y, sitePauli_z, toEuclideanLin_pauliSiteY, toEuclideanLin_pauliSiteZ]
      exact sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij)
    · simp only [sitePauli_z, sitePauli_x, toEuclideanLin_pauliSiteZ, toEuclideanLin_pauliSiteX]
      exact sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij)
    · simp only [sitePauli_z, sitePauli_y, toEuclideanLin_pauliSiteZ, toEuclideanLin_pauliSiteY]
      exact (sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij.symm)).symm
    · simp only [sitePauli_z, toEuclideanLin_pauliSiteZ]
      exact sub_eq_zero.mp (commutatorOp_pauliZOp i j)
  change _ * _ = _ * _
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp.eq]
theorem siteSpin_mul_cyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i * siteSpin (a + 1) i = (Complex.I / 2) • siteSpin (a + 2) i := by
  have hp : sitePauli a i * sitePauli (a + 1) i = Complex.I • sitePauli (a + 2) i := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, map_smul]
    fin_cases a
    · exact (toEuclideanLin_pauliSiteX i) ▸ (toEuclideanLin_pauliSiteY i) ▸
        (toEuclideanLin_pauliSiteZ i) ▸ pauliXOp_comp_pauliYOp_same i
    · exact (toEuclideanLin_pauliSiteY i) ▸ (toEuclideanLin_pauliSiteZ i) ▸
        (toEuclideanLin_pauliSiteX i) ▸ pauliYOp_comp_pauliZOp_same i
    · exact (toEuclideanLin_pauliSiteZ i) ▸ (toEuclideanLin_pauliSiteX i) ▸
        (toEuclideanLin_pauliSiteY i) ▸ pauliZOp_comp_pauliXOp_same i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1
  ring
theorem siteSpin_mul_anticyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin (a + 1) i * siteSpin a i = (-Complex.I / 2) • siteSpin (a + 2) i := by
  have h := congrArg Matrix.conjTranspose (siteSpin_mul_cyclic a i)
  simpa [Matrix.conjTranspose_mul, (siteSpin_isHermitian _ _).eq] using h
private noncomputable def Papers_arxiv_2607_21798_CasimirTwirl_otherSpin {n : ℕ} (i : Fin n) (a : Fin 3) : BitObs[n] :=
  ∑ j ∈ Finset.univ.erase i, siteSpin a j
private noncomputable def Papers_arxiv_2607_21798_CasimirTwirl_otherCasimir {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a ^ 2
private noncomputable def Papers_arxiv_2607_21798_CasimirTwirl_siteCoupling {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a * siteSpin a i
private theorem Papers_arxiv_2607_21798_CasimirTwirl_site_other_commute {n : ℕ} (i : Fin n) (a b : Fin 3) :
    Commute (siteSpin a i) (Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i b) :=
  Commute.sum_right _ _ _ fun _ hj ↦ siteSpin_commute_of_ne a b (Finset.ne_of_mem_erase hj).symm
private theorem Papers_arxiv_2607_21798_CasimirTwirl_site_otherCasimir_commute {n : ℕ} (i : Fin n) (a : Fin 3) :
    Commute (siteSpin a i) (Papers_arxiv_2607_21798_CasimirTwirl_otherCasimir i) :=
  Commute.sum_right _ _ _ fun b _ ↦ (Papers_arxiv_2607_21798_CasimirTwirl_site_other_commute i a b).pow_right 2
private theorem Papers_arxiv_2607_21798_CasimirTwirl_other_add_site {n : ℕ} (i : Fin n) (a : Fin 3) :
    Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a + siteSpin a i = collectiveSpin n a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)
private theorem Papers_arxiv_2607_21798_CasimirTwirl_casimir_split {n : ℕ} (i : Fin n) :
    totalSpinSquared n = Papers_arxiv_2607_21798_CasimirTwirl_otherCasimir i + (3 / 4 : ℂ) • 1 + (2 : ℂ) • Papers_arxiv_2607_21798_CasimirTwirl_siteCoupling i := by
  have h (a : Fin 3) : collectiveSpin n a ^ 2 =
      Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a ^ 2 + siteSpin a i ^ 2 + (2 : ℂ) • (Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a * siteSpin a i) := by
    rw [← Papers_arxiv_2607_21798_CasimirTwirl_other_add_site i a, pow_two, add_mul, mul_add, mul_add, (Papers_arxiv_2607_21798_CasimirTwirl_site_other_commute i a a).eq]
    simp only [sq, two_smul]
    abel
  unfold totalSpinSquared
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, site_casimir i]
  rfl
private theorem Papers_arxiv_2607_21798_CasimirTwirl_otherSpin_commutator {n : ℕ} (i : Fin n) (a : Fin 3) :
    Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a * Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i (a + 1) - Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i (a + 1) * Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a =
      Complex.I • Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i (a + 2) := by
  let s := Finset.univ.erase i
  have h (j k : Fin n) :
      siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j =
        if k = j then Complex.I • siteSpin (a + 2) j else 0 := by
    by_cases hkj : k = j
    · subst k
      rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, if_pos rfl]
      module
    · rw [if_neg hkj, sub_eq_zero]
      exact (siteSpin_commute_of_ne a (a + 1) (Ne.symm hkj)).eq
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s,
        (siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j) := by
      simp only [Papers_arxiv_2607_21798_CasimirTwirl_otherSpin, s, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ siteSpin (a + 1) k * siteSpin a j)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ s, Complex.I • siteSpin (a + 2) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [h, Finset.sum_ite_eq', hj, ite_true]
    _ = _ := (Finset.smul_sum ..).symm
private theorem Papers_arxiv_2607_21798_CasimirTwirl_coupling_square {n : ℕ} (i : Fin n) :
    Papers_arxiv_2607_21798_CasimirTwirl_siteCoupling i ^ 2 = (1 / 4 : ℂ) • Papers_arxiv_2607_21798_CasimirTwirl_otherCasimir i - (1 / 2 : ℂ) • Papers_arxiv_2607_21798_CasimirTwirl_siteCoupling i := by
  let r := Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i
  let s := fun a ↦ siteSpin a i
  let p := fun a b ↦ (r a * s a) * (r b * s b)
  have h (a b : Fin 3) : p a b = (r a * r b) * (s a * s b) := by
    change (r a * s a) * (r b * s b) = _
    rw [mul_assoc, ← mul_assoc (s a) (r b) _, (Papers_arxiv_2607_21798_CasimirTwirl_site_other_commute i a b).eq]
    simp only [mul_assoc]
    rfl
  have hdiag (a : Fin 3) : p a a = (1 / 4 : ℂ) • r a ^ 2 := by
    rw [h, ← sq, show s a * s a = (1 / 4 : ℂ) • 1 by simpa only [sq] using siteSpin_sq a i,
      Matrix.mul_smul, mul_one]
  have hcross (a : Fin 3) : p a (a + 1) + p (a + 1) a =
      (-1 / 2 : ℂ) • (r (a + 2) * s (a + 2)) := by
    rw [h, h]
    change (_ * _) * (siteSpin a i * siteSpin (a + 1) i) +
      (_ * _) * (siteSpin (a + 1) i * siteSpin a i) = _
    rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, Matrix.mul_smul, Matrix.mul_smul]
    calc
      _ = (Complex.I / 2) • ((r a * r (a + 1) - r (a + 1) * r a) * s (a + 2)) := by
        rw [sub_mul]
        dsimp only [s]
        module
      _ = _ := by
        change (Complex.I / 2) • ((Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a * Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i (a + 1) -
          Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i (a + 1) * Papers_arxiv_2607_21798_CasimirTwirl_otherSpin i a) * _) = _
        rw [Papers_arxiv_2607_21798_CasimirTwirl_otherSpin_commutator, Matrix.smul_mul, smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
  have hsum : ∑ a, ∑ b, p a b =
      ∑ a, p a a + ∑ a, (p a (a + 1) + p (a + 1) a) := by
    simp only [Fin.sum_univ_three]
    change p 0 0 + p 0 1 + p 0 2 + (p 1 0 + p 1 1 + p 1 2) + (p 2 0 + p 2 1 + p 2 2) =
      p 0 0 + p 1 1 + p 2 2 + ((p 0 1 + p 1 0) + (p 1 2 + p 2 1) + (p 2 0 + p 0 2))
    abel
  have hcyc : ∑ a : Fin 3, r (a + 2) * s (a + 2) = Papers_arxiv_2607_21798_CasimirTwirl_siteCoupling i := by
    simp only [Papers_arxiv_2607_21798_CasimirTwirl_siteCoupling, Fin.sum_univ_three]
    change r 2 * s 2 + r 0 * s 0 + r 1 * s 1 = r 0 * s 0 + r 1 * s 1 + r 2 * s 2
    abel
  calc
    _ = ∑ a, ∑ b, p a b := by rw [Papers_arxiv_2607_21798_CasimirTwirl_siteCoupling, sq, Fintype.sum_mul_sum]
    _ = _ := by
      rw [hsum]
      simp_rw [hdiag, hcross, ← Finset.smul_sum, hcyc]
      change (1 / 4 : ℂ) • Papers_arxiv_2607_21798_CasimirTwirl_otherCasimir i + _ = _
      module
theorem exists_siteComplementCasimir {n : ℕ} (i : Fin n) :
    ∃ Q : BitObs[n], (∀ a, Commute (siteSpin a i) Q) ∧ Commute (totalSpinSquared n) Q ∧
      Q ^ 2 = (2 : ℂ) • (totalSpinSquared n * Q) + (1 / 2 : ℂ) • Q - totalSpinSquared n ^ 2 +
        (1 / 2 : ℂ) • totalSpinSquared n + (3 / 16 : ℂ) • 1 := by
  let K := Papers_arxiv_2607_21798_CasimirTwirl_siteCoupling i
  let Q := Papers_arxiv_2607_21798_CasimirTwirl_otherCasimir i
  have hk : K * K = (1 / 4 : ℂ) • Q - (1 / 2 : ℂ) • K := by
    simpa only [sq] using Papers_arxiv_2607_21798_CasimirTwirl_coupling_square i
  have hq : Q = (4 : ℂ) • (K * K) + (2 : ℂ) • K := by rw [hk]; module
  have hc : Commute K Q := by
    rw [hq]
    exact (((Commute.refl K).mul_right (Commute.refl K)).smul_right _).add_right
      ((Commute.refl K).smul_right _)
  refine ⟨Q, Papers_arxiv_2607_21798_CasimirTwirl_site_otherCasimir_commute i, ?_, ?_⟩
  · rw [Papers_arxiv_2607_21798_CasimirTwirl_casimir_split i]
    exact ((Commute.refl Q).add_left ((Commute.one_left _).smul_left _)).add_left (hc.smul_left _)
  · rw [Papers_arxiv_2607_21798_CasimirTwirl_casimir_split i]
    change Q ^ 2 = (2 : ℂ) • ((Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) * Q) +
      (1 / 2 : ℂ) • Q - (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) ^ 2 +
      (1 / 2 : ℂ) • (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) + (3 / 16 : ℂ) • 1
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, hk]
    module
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem Papers_arxiv_2607_21798_LocalSpinSelection_quadratic_selection {n : ℕ} {Q Y R : BitObs[n]} {s t : ℂ}
    (hY : Y * Q ^ 2 = (2 * t + 1 / 2) • (Y * Q) - (t ^ 2 - t / 2 - 3 / 16) • Y)
    (hR : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R) :
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) • (Y * R) = 0 := by
  have l₀ := congrArg (fun B ↦ B * R) hY
  have r₀ := congrArg (fun B ↦ Y * B) hR
  have l₁ := congrArg (fun B ↦ B * Q * R) hY
  have r₁ := congrArg (fun B ↦ Y * Q * B) hR
  simp only [sq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    at l₀ r₀ l₁ r₁
  linear_combination (norm := module)
    (4 * (t - s)) • l₀ + (2 : ℂ) • (l₁ - r₁) +
      (t + s - 1 / 2 - 2 * (2 * t + 1 / 2)) • (l₀ - r₀)
private theorem Papers_arxiv_2607_21798_LocalSpinSelection_local_selection_polynomial {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ) :
    let t : ℂ := (j : ℂ) / 2 * (j / 2 + 1)
    let s : ℂ := (k : ℂ) / 2 * (k / 2 + 1)
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) •
      (spinProjector n j * siteSpin a i * spinProjector n k) = 0 := by
  intro t s
  let C := totalSpinSquared n
  let P := spinProjector n j
  let R := spinProjector n k
  let S := siteSpin a i
  have hp : P * C = t • P := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat] using spinProjector_mul_casimir n j
  have hr : C * R = s • R := by
    have h := congrArg Matrix.conjTranspose (spinProjector_mul_casimir n k)
    have hs : (spinProjector n k)ᴴ = spinProjector n k :=
      (spinProjector_isStarProjection n k).isSelfAdjoint
    simpa [Matrix.conjTranspose_mul, (totalSpinSquared_isHermitian n).eq, hs] using h
  obtain ⟨Q, hSQ, hCQ, hQ⟩ := exists_siteComplementCasimir i
  change Q ^ 2 = (2 : ℂ) • (C * Q) + (1 / 2 : ℂ) • Q - C ^ 2 +
    (1 / 2 : ℂ) • C + (3 / 16 : ℂ) • 1 at hQ
  change Commute C Q at hCQ
  have hS : Commute S Q := hSQ a
  have hl : P * Q ^ 2 = (2 * t + 1 / 2) • (P * Q) - (t ^ 2 - t / 2 - 3 / 16) • P := by
    rw [hQ]
    simp only [mul_add, mul_sub, Matrix.mul_smul, sq, ← mul_assoc, hp, Matrix.smul_mul, mul_one]
    module
  have hrl : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R := by
    rw [hQ, hCQ.eq]
    simp only [add_mul, sub_mul, Matrix.smul_mul, sq, mul_assoc, hr, Matrix.mul_smul, one_mul]
    module
  apply Papers_arxiv_2607_21798_LocalSpinSelection_quadratic_selection (Q := Q) (Y := P * S) _ hrl
  calc
    _ = (P * Q ^ 2) * S := by rw [mul_assoc, (hS.pow_right 2).eq, ← mul_assoc]
    _ = _ := by rw [hl]; simp only [sub_mul, Matrix.smul_mul, mul_assoc, hS.eq]
theorem siteSpin_block_eq_zero_of_nonadjacent {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * siteSpin a i * spinProjector n k = 0 := by
  have h := Papers_arxiv_2607_21798_LocalSpinSelection_local_selection_polynomial i a j k
  dsimp only at h
  have hd : (j : ℂ) - k ≠ 0 := by exact_mod_cast (show (j : ℤ) - k ≠ 0 by omega)
  have hm : (j : ℂ) - k - 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k - 2 ≠ 0 by omega)
  have hp : (j : ℂ) - k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k + 2 ≠ 0 by omega)
  have hs : (j : ℂ) + k ≠ 0 := by exact_mod_cast (show (j : ℤ) + k ≠ 0 by omega)
  have h₂ : (j : ℂ) + k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 2 ≠ 0 by omega)
  have h₄ : (j : ℂ) + k + 4 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 4 ≠ 0 by omega)
  apply (smul_eq_zero.mp h).resolve_left
  have hf : ((j : ℂ) - k) * (j + k + 2) * (j - k - 2) * (j - k + 2) *
      (j + k) * (j + k + 4) / 64 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hd h₂) hm) hp) hs) h₄) (by norm_num)
  convert hf using 1
  ring_nf
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Sl2StarRep
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
noncomputable def spinLevelEnergy (n : ℕ+) (u : SpinLevel n) : ℝ :=
  workingEnergy n (twiceSectorSpin n u / 2)
theorem spinLevelEnergy_injective (n : ℕ+) : Function.Injective (spinLevelEnergy n) := by
  intro u v h
  let s : ℝ := twiceSectorSpin n u / 2
  let t : ℝ := twiceSectorSpin n v / 2
  change -(s * (s + 1)) / (n : ℕ) = -(t * (t + 1)) / (n : ℕ) at h
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have he := (div_left_inj' hn).mp h
  have hst : 0 < s + t + 1 := by dsimp [s, t]; positivity
  have hz : (s - t) * (s + t + 1) = 0 := by nlinarith only [he]
  have hsame := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hst.ne')
  have hj : twiceSectorSpin n u = twiceSectorSpin n v := by
    exact_mod_cast (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hsame
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  apply Fin.ext
  omega
private theorem projector_resolution_at (n : ℕ+) (μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) μ =
      ∑ u : SpinLevel n, if spinLevelEnergy n u = μ then spinProjector n (twiceSectorSpin n u)
        else 0 := by
  classical
  rw [PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_cfc_resolution,
    sum_doubledSpins_eq_sum_levels]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : spinLevelEnergy n u = μ
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
theorem workingHamiltonian_eigenspaceProj_level (n : ℕ+) (u : SpinLevel n) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) (spinLevelEnergy n u) =
      spinProjector n (twiceSectorSpin n u) := by
  rw [projector_resolution_at]
  simp [(spinLevelEnergy_injective n).eq_iff]
theorem working_energy_mem_iff (n : ℕ+) (μ : ℝ) :
    μ ∈ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 ↔
      ∃ u, spinLevelEnergy n u = μ := by
  let H := workingHamiltonian n
  have hH : H.IsHermitian := (hamiltonians_isHermitian n).2
  change μ ∈ (energyLevels H hH : Set ℝ) ↔ _
  rw [energyLevels_eq_spectrum]
  constructor
  · intro hμ
    by_contra! hnone
    have hz := projector_resolution_at n μ
    simp only [hnone, ite_false, Finset.sum_const_zero] at hz
    change PaperLib.Matrix.eigenspaceProj H μ = 0 at hz
    rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H] at hz
    have he := cfc_eq_cfc_iff_eqOn (ha := hH.isSelfAdjoint)
      (hf := H.finite_real_spectrum.continuousOn _)
      (hg := H.finite_real_spectrum.continuousOn _) |>.mp hz
    simpa using he hμ
  · rintro ⟨u, rfl⟩
    by_contra hμ
    have hz := PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum hμ
    change PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) _ = 0 at hz
    rw [workingHamiltonian_eigenspaceProj_level] at hz
    have htrace := trace_spinProjector_level n u
    rw [hz, Matrix.trace_zero] at htrace
    have hpos := spinSectorDimension_pos u (twiceSectorSpin n u)
    exact (Nat.cast_ne_zero.mpr hpos.ne' : (spinSectorDimension u (twiceSectorSpin n u) : ℂ) ≠ 0)
      htrace.symm
noncomputable def spinLevelEnergyEquiv (n : ℕ+) :
    SpinLevel n ≃ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 :=
  Equiv.ofBijective
    (fun u ↦ ⟨spinLevelEnergy n u, (working_energy_mem_iff n _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ spinLevelEnergy_injective n (congrArg Subtype.val h), fun μ ↦ by
      obtain ⟨u, hu⟩ := (working_energy_mem_iff n μ.val).mp μ.property
      exact ⟨u, Subtype.ext hu⟩⟩
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
noncomputable def spinLevelProjector (n : ℕ+) (u : SpinLevel n) :
    Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ :=
  spinProjector n (twiceSectorSpin n u)
theorem spinLevelProjector_mul (n : ℕ+) (u v : SpinLevel n) :
    spinLevelProjector n u * spinLevelProjector n v =
      if u = v then spinLevelProjector n u else 0 := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have he : twiceSectorSpin n u = twiceSectorSpin n v ↔ u = v := by
    constructor
    · intro h
      apply Fin.ext
      omega
    · rintro rfl
      rfl
  simp [spinLevelProjector, spinProjector_mul, he]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem collective_siteSpin_cyclic {n : ℕ} (i : Fin n) (a : Fin 3) :
    spinAdjoint (collectiveSpin n a) (siteSpin (a+1) i) = Complex.I • siteSpin (a+2) i ∧
    spinAdjoint (collectiveSpin n a) (siteSpin (a+2) i) = -Complex.I • siteSpin (a+1) i := by
  have hf (a b : Fin 3) : spinAdjoint (collectiveSpin n a) (siteSpin b i) =
      spinAdjoint (siteSpin a i) (siteSpin b i) := by
    simp only [spinAdjoint_apply, collectiveSpin]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      exact sub_eq_zero.mpr (siteSpin_commute_of_ne a b hji).eq
    · simp
  have h (a : Fin 3) : spinAdjoint (siteSpin a i) (siteSpin (a+1) i) =
      Complex.I • siteSpin (a+2) i := by
    rw [spinAdjoint_apply, siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  rw [hf, hf]
  refine ⟨h a, ?_⟩
  have h₁ : a + 2 + 1 = a := by fin_cases a <;> rfl
  have h₂ : a + 2 + 2 = a + 1 := by fin_cases a <;> rfl
  have hx := h (a+2)
  rw [h₁, h₂] at hx
  rw [show spinAdjoint (siteSpin a i) (siteSpin (a+2) i) =
    -spinAdjoint (siteSpin (a+2) i) (siteSpin a i)
    by simp only [spinAdjoint_apply]; abel, hx, neg_smul]
end
end Papers.arxiv_2607_21798
end
section
namespace PhaseDiagram
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 HeisenbergPort
theorem filtered_pauli_rotation {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (i : Fin n) (a : Fin 3) :
    let D := spinAdjoint (Stot n a)
    D (Bjump β f i a) = 0 ∧
    D (Bjump β f i (a+1)) = Complex.I • Bjump β f i (a+2) ∧
    D (Bjump β f i (a+2)) = -Complex.I • Bjump β f i (a+1) := by
  let h := fun w : ℝ => fTilde f (β*w)
  let F := bohrFilterMap n h
  let S := Stot n a
  let D := spinAdjoint S
  have hs : Commute (Hn n) S := (DaviesPort.casimir_commutes n a).smul_left _
  have intertwine (A : Op n) : D (F A) = F (D A) := by
    have left := bohr_filter_sandwich (Hn_isHermitian n) hs (Commute.one_right _) A h
    have right := bohr_filter_sandwich (Hn_isHermitian n) (Commute.one_right _) hs A h
    simp only [mul_one, one_mul, ← bohrFilterMap_apply] at left right
    change S * F A - F A * S = F (S*A - A*S)
    rw [map_sub, ← left, ← right]
  have twice (b : Fin 3) : pauliAt i b = (2 : ℂ) • siteSpin b i := by
    rw [← spinAt_eq_siteSpin, DaviesMissionPort.spinAt_eq_half, smul_smul]
    norm_num
  have pauli (b : Fin 3) : Bjump β f i b = F ((2 : ℂ) • siteSpin b i) := by
    rw [← twice]
    exact (bohrFilterMap_apply h _).symm
  have dc : D = spinAdjoint (collectiveSpin n a) := by
    change spinAdjoint (Stot n a) = _
    rw [Stot_eq_collectiveSpin]
  have eqaxis : D (siteSpin a i) = 0 := by
    rw [dc, spinAdjoint_apply, collectiveSpin, Finset.sum_mul, Finset.mul_sum]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ => (siteSpin_commute a j i).eq)
  obtain ⟨h₁,h₂⟩ := collective_siteSpin_cyclic i a
  rw [← dc] at h₁ h₂
  change D _ = 0 ∧ D _ = _ ∧ D _ = _
  simp only [pauli, intertwine, map_smul, eqaxis, h₁, h₂, smul_zero, map_zero, smul_comm (2 : ℂ), and_self]
theorem pair_energy_commutes_spin {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (i j : Fin n) :
    pairEnergy β f i j ∈ Rn n := by
  intro a
  let D := spinAdjoint (Stot n a)
  let B := fun b : Fin 3 => Bjump β f i b + Bjump β f j b
  obtain ⟨hi,hi1,hi2⟩ := filtered_pauli_rotation β f i a
  obtain ⟨hj,hj1,hj2⟩ := filtered_pauli_rotation β f j a
  have e₀ : D (B a) = 0 := by simp only [D,B,map_add,hi,hj,add_zero]
  have e₁ : D (B (a+1)) = Complex.I • B (a+2) := by simp only [D,B,map_add,hi1,hj1,smul_add]
  have e₂ : D (B (a+2)) = -Complex.I • B (a+1) := by simp only [D,B,map_add,hi2,hj2,smul_add]
  have square (X : Op n) : D (X^2) = D X * X + X * D X := by
    simp only [D, spinAdjoint_apply, sq]; noncomm_ring
  have axes (g : Fin 3 → Op n) : ∑ b, g b = g a + g (a+1) + g (a+2) := by
    rw [Fin.sum_univ_three]
    fin_cases a
    · rfl
    · change g 0 + g 1 + g 2 = g 1 + g 2 + g 0
      abel
    · change g 0 + g 1 + g 2 = g 2 + g 0 + g 1
      abel
  have zero : D (pairEnergy β f i j) = 0 := by
    change D ((1/2 : ℂ) • ∑ b, (B b)^2) = 0
    rw [map_smul, axes, map_add, map_add, square, square, square, e₀, e₁, e₂]
    simp only [Matrix.mul_smul, Matrix.smul_mul, neg_smul, mul_zero, zero_mul, zero_add]
    abel_nf
    simp
  exact (sub_eq_zero.mp zero).symm
theorem pair_energy_commutes_hamiltonian {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (i j : Fin n) :
    Commute (pairEnergy β f i j) (Hn n) :=
  rotation_sector_commutes (pair_energy_commutes_spin β f i j)
end PhaseDiagram
end
section
namespace PaperLib
open LinearMap Module.End
open scoped Function
theorem exists_joint_orthonormal_eigenbasis {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι]
    (T : ι → Module.End 𝕜 E) (hT : ∀ a, (T a).IsSymmetric)
    (hcomm : Pairwise (Commute on T)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E)
      (r : Fin (Module.finrank 𝕜 E) → ι → ℝ),
      ∀ i a, T a (b i) = (r i a : 𝕜) • b i := by
  classical
  let J := (a : ι) → Eigenvalues (T a)
  let embed (j : J) := fun a => (j a : 𝕜)
  let W (j : J) := ⨅ a, eigenspace (T a) (embed j a)
  have inj : Function.Injective embed := by
    intro j k hj
    exact funext fun a => Subtype.ext (congrFun hj a)
  have orth := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT).comp inj
  have top : ⨆ j, W j = ⊤ := by
    apply top_unique
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hcomm]
    refine iSup_le fun χ => ?_
    by_cases he : ∀ a, HasEigenvalue (T a) (χ a)
    · exact le_iSup W (fun a => ⟨χ a, he a⟩)
    · obtain ⟨a,ha⟩ := not_forall.mp he
      have bot : eigenspace (T a) (χ a) = ⊥ := not_ne_iff.mp ha
      exact (iInf_le _ a).trans (bot ▸ bot_le)
  have decomp : DirectSum.IsInternal W := orth.isInternal_iff.mpr (by rw [top, Submodule.top_orthogonal_eq_bot])
  let b := decomp.subordinateOrthonormalBasis rfl orth
  let j := fun i => decomp.subordinateOrthonormalBasisIndex rfl i orth
  refine ⟨b, fun i a => RCLike.re (embed (j i) a), ?_⟩
  intro i a
  have hx : b i ∈ W (j i) := decomp.subordinateOrthonormalBasis_subordinate rfl i orth
  have hr : ((RCLike.re (embed (j i) a) : ℝ) : 𝕜) = embed (j i) a :=
    RCLike.conj_eq_iff_re.mp ((hT a).conj_eigenvalue_eq_self ((j i) a).property)
  rw [hr]
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx a)
end PaperLib
end
section
open Matrix MFHeisGibbs
open scoped InnerProductSpace Function
namespace PhaseDiagram
theorem pair_joint_spectrum {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {β : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℂ} (hf : KMSRel f) :
    let E := EuclideanSpace ℂ (Fin n → Bool)
    let I := Fin (Module.finrank ℂ E)
    ∃ (b : OrthonormalBasis I ℂ E) (e s k : I → ℝ), ∀ p,
      (Hn n).toEuclideanLin (b p) = (e p : ℂ) • b p ∧
      (swapOp i j).toEuclideanLin (b p) = (s p : ℂ) • b p ∧
      (pairEnergy β f i j).toEuclideanLin (b p) = (k p : ℂ) • b p ∧
      ((s p = 1 ∧ 4 * mf β f ^ 2 ≤ k p) ∨ (s p = -1 ∧ k p = 0)) := by
  classical
  let S := swapOp i j
  let K := pairEnergy β f i j
  have hS : Sᴴ = S := by
    rw [show S = swapOp i j from rfl, swapOp, DaviesPort.SpinSymmetry.permU_adjoint, Equiv.swap_inv]
  have square : S * S = 1 := by
    have u := Matrix.mem_unitaryGroup_iff.mp (DaviesPort.SpinSymmetry.permU_unitary (Equiv.swap i j))
    change S * Sᴴ = 1 at u
    rwa [hS] at u
  have hHS : Commute (Hn n) S :=
    (DaviesPort.SpinSymmetry.permU_commutes_casimir (Equiv.swap i j)).symm.smul_left _
  have hKS := pair_energy_swap hij β hf
  let M : Fin 3 → Op n := ![Hn n, S, K]
  have hm : ∀ a, (M a).IsHermitian := by
    intro a; fin_cases a
    · exact Hn_isHermitian _
    · exact hS
    · exact pair_energy_hermitian β hf i j
  have hc : ∀ a c, Commute (M a) (M c) := by
    intro a c; fin_cases a <;> fin_cases c <;>
      first | exact Commute.refl _ | exact hHS | exact hHS.symm |
        exact pair_energy_commutes_hamiltonian β f i j |
        exact (pair_energy_commutes_hamiltonian β f i j).symm |
        exact hKS.1.trans hKS.2.symm | exact hKS.2.trans hKS.1.symm
  let T := fun a => (M a).toEuclideanLin
  have comm : Pairwise (Commute on T) := by
    intro a c _
    exact (hc a c).map (Matrix.toLpLinAlgEquiv 2).toAlgHom
  obtain ⟨b, r, eigen⟩ := PaperLib.exists_joint_orthonormal_eigenbasis T
    (fun a => Matrix.isSymmetric_toEuclideanLin_iff.mpr (hm a)) comm
  refine ⟨b, fun p => r p 0, fun p => r p 1, fun p => r p 2, ?_⟩
  intro p
  have he := eigen p 0
  have hs : S.toEuclideanLin (b p) = (r p 1 : ℂ) • b p := eigen p 1
  have hk : K.toEuclideanLin (b p) = (r p 2 : ℂ) • b p := eigen p 2
  refine ⟨he,hs,hk,?_⟩
  have inj : Function.Injective (fun c : ℂ => c • b p) := smul_left_injective _ (b.toBasis.ne_zero p)
  have prod (A B : Op n) : (A*B).toEuclideanLin (b p) = A.toEuclideanLin (B.toEuclideanLin (b p)) := by
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
  have sqval : (r p 1 : ℂ) * r p 1 = 1 := by
    apply inj
    change ((r p 1 : ℂ) * r p 1) • b p = (1 : ℂ) • b p
    rw [← smul_smul, ← hs, ← map_smul, ← hs, ← prod, square]
    simp
  have sqreal : r p 1 * r p 1 = 1 := by exact_mod_cast sqval
  rcases mul_self_eq_one_iff.mp sqreal with pos | neg
  · left
    refine ⟨pos, ?_⟩
    have lower := (pair_energy_sectors hij β hβ hf).2 _ (b p) he (by simpa [pos] using hs)
    rw [hk, inner_smul_right, inner_self_eq_norm_sq_to_K] at lower
    simpa [b.orthonormal.1 p] using lower
  · right
    refine ⟨neg, ?_⟩
    have eq := congrArg (fun A : Op n => A.toEuclideanLin (b p)) hKS.1
    change (K*S).toEuclideanLin (b p) = K.toEuclideanLin (b p) at eq
    rw [prod, hs, map_smul, hk, smul_smul] at eq
    have r0 := inj eq
    rw [neg] at r0
    have rr := congrArg Complex.re r0
    simp at rr
    linarith
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
end PhaseDiagram
end
section
noncomputable section
open scoped ComplexConjugate Matrix
namespace Matrix
variable {𝕜 m n l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
def frobNormSqOf (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2
theorem frobNormSqOf_def (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl
def frobNormOf (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (frobNormSqOf A)
theorem frobNormOf_def (A : Matrix m n 𝕜) :
    frobNormOf A = Real.sqrt (frobNormSqOf A) := by
  rfl
open scoped Matrix.Norms.Frobenius in
theorem frobNormOf_eq_frobenius_norm (A : Matrix m n 𝕜) :
    frobNormOf A = ‖A‖ := by
  rw [frobNormOf_def, frobNormSqOf_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
theorem re_trace_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = frobNormSqOf A := by
  change RCLike.re (∑ j, ∑ i, conj (A i j) * A i j) = ∑ i, ∑ j, ‖A i j‖ ^ 2
  rw [Finset.sum_comm (f := fun i j ↦ ‖A i j‖ ^ 2)]
  simp only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
@[simp]
theorem frobNormSqOf_conjTranspose (A : Matrix m n 𝕜) : frobNormSqOf Aᴴ = frobNormSqOf A := by
  rw [frobNormSqOf_def, frobNormSqOf_def, Finset.sum_comm]
  simp [conjTranspose_apply]
@[simp]
theorem frobNormOf_conjTranspose (A : Matrix m n 𝕜) : frobNormOf Aᴴ = frobNormOf A := by
  simp [frobNormOf_def]
theorem frobNormOf_add_le (A B : Matrix m n 𝕜) :
    frobNormOf (A + B) ≤ frobNormOf A + frobNormOf B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNormOf_eq_frobenius_norm] using norm_add_le A B
private theorem frobNormSqOf_eq_sum_col_sq (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [frobNormSqOf_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
open scoped Matrix.Norms.L2Operator in
theorem frobNormOf_mul_le_l2OpNorm_mul [DecidableEq n] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ ‖A‖ * frobNormOf B := by
  rw [frobNormOf_def, frobNormOf_def, ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_mul (sq_nonneg ‖A‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSqOf_eq_sum_col_sq (A * B), frobNormSqOf_eq_sum_col_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol :
      WithLp.toLp 2 (fun i : m ↦ (A * B) i k) =
        (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k))) := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  have hbound := A.l2_opNorm_mulVec (WithLp.toLp 2 (fun j : n ↦ B j k))
  calc
    ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k)))‖ ^ 2
        ≤ (‖A‖ * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖ ^ 2 := mul_pow ..
open scoped Matrix.Norms.L2Operator in
theorem frobNormOf_mul_le_mul_l2OpNorm [DecidableEq l] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ frobNormOf A * ‖B‖ := by
  classical
  calc
    frobNormOf (A * B) = frobNormOf (A * B)ᴴ := (frobNormOf_conjTranspose _).symm
    _ = frobNormOf (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * frobNormOf Aᴴ := frobNormOf_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = frobNormOf A * ‖B‖ := by rw [l2_opNorm_conjTranspose, frobNormOf_conjTranspose, mul_comm]
end Matrix
end
end
section
open Matrix MFHeisGibbs DaviesMissionPort
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram
theorem gibbs_power_add (β a b : ℝ) (n : ℕ) :
    rhoPow β a n * rhoPow β b n = rhoPow β (a+b) n := by
  have hc : Commute ((-((a*β:ℝ):ℂ)) • Hn n) ((-((b*β:ℝ):ℂ)) • Hn n) :=
    ((Commute.refl (Hn n)).smul_left _).smul_right _
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), ← Matrix.exp_add_of_commute _ _ hc,
    ← add_smul, add_mul, Complex.ofReal_add, neg_add]
  rw [add_comm (-b) (-a)]
private noncomputable def quarterMap (β a : ℝ) (n : ℕ) := conjMap (rhoPow β a n) (rhoPow β a n)
private theorem quarter_pair {n : ℕ} (β : ℝ) (X Y : Op n) :
    ((quarterMap β (1/4) n X)ᴴ * quarterMap β (1/4) n Y).trace = kmsInner β X Y := by
  let A := rhoPow β (1/4) n
  have adj : Aᴴ = A := (rhoPow_posDef n β (1/4)).isHermitian.eq
  have sq : A*A = rhoPow β (1/2) n := by rw [gibbs_power_add]; norm_num
  change ((A*X*A)ᴴ * (A*Y*A)).trace = _
  rw [conjTranspose_mul, conjTranspose_mul, adj]
  simp only [mul_assoc]
  rw [← mul_assoc A A, sq, ← Matrix.trace_mul_cycle', mul_assoc]
  simp only [kmsInner, mul_assoc]
  rw [Matrix.trace_mul_comm (rhoPow β (1/2) n)]
  simp only [mul_assoc, sq]
theorem kmsNormSq_quarter {n : ℕ} (β : ℝ) (X : Op n) :
    kmsNormSq β X = Matrix.frobNormSqOf (rhoPow β (1/4) n * X * rhoPow β (1/4) n) := by
  rw [← Matrix.re_trace_conjTranspose_mul_self]
  exact congrArg Complex.re (quarter_pair β X X).symm
end PhaseDiagram
end
section
open Matrix
namespace PaperLib
private theorem parity_entry {c s t k l : ℝ} (hc : 0 ≤ c)
    (hp : (s = 1 ∧ c ≤ k) ∨ (s = -1 ∧ k = 0))
    (hq : (t = 1 ∧ c ≤ l) ∨ (t = -1 ∧ l = 0)) (z : ℂ) :
    c^2 * ‖(1/2 : ℂ) * (z - (s : ℂ)*z*t)‖^2 ≤ ‖(k : ℂ)*z - z*l‖^2 := by
  have right : (k : ℂ)*z-z*l = ((k-l : ℝ) : ℂ)*z := by push_cast; ring
  rw [right, norm_mul ((k-l : ℝ) : ℂ) z, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rcases hp with ⟨rfl,hk⟩ | ⟨rfl,rfl⟩ <;> rcases hq with ⟨rfl,hl⟩ | ⟨rfl,rfl⟩
  · simp; positivity
  · have h : (1/2 : ℂ) * (z - (1:ℝ)*z*(-1:ℝ)) = z := by push_cast; ring
    rw [h, sub_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hk 2) (sq_nonneg _)
  · have h : (1/2 : ℂ) * (z - (-1:ℝ)*z*(1:ℝ)) = z := by push_cast; ring
    rw [h, zero_sub, neg_sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hl 2) (sq_nonneg _)
  · simp
theorem parity_commutator_frobenius {d ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d))
    (S K X : Matrix d d ℂ) (s k : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ p, S.toEuclideanLin (b p) = (s p : ℂ) • b p)
    (hk : ∀ p, K.toEuclideanLin (b p) = (k p : ℂ) • b p)
    (gap : ∀ p, (s p = 1 ∧ c ≤ k p) ∨ (s p = -1 ∧ k p = 0)) :
    c^2 * frobNormSqOf ((1/2 : ℂ) • (X - S*X*S)) ≤ frobNormSqOf (K*X-X*K) := by
  let U := (_root_.Matrix.toLpLinAlgEquiv (n := d) (R := ℂ) 2).trans (LinearMap.toMatrixAlgEquiv b.toBasis)
  have entry (A : Matrix d d ℂ) (u : ι → ℝ) (h : ∀ p, A.toEuclideanLin (b p) = (u p : ℂ) • b p) :
      U A = diagonal (fun p => (u p : ℂ)) := by
    ext p q
    change LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin p q = _
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    rw [h, map_smul]
    by_cases hp : p = q <;> simp [_root_.Matrix.diagonal_apply, hp, eq_comm]
  have traceU (A : Matrix d d ℂ) : (U A).trace = A.trace := by
    change (LinearMap.toMatrix b.toBasis b.toBasis _).trace = _
    rw [← LinearMap.trace_eq_matrix_trace]
    exact A.trace_toLin_eq (PiLp.basisFun 2 ℂ d)
  have adj (A : Matrix d d ℂ) : U Aᴴ = (U A)ᴴ := by
    change LinearMap.toMatrix b.toBasis b.toBasis (Aᴴ.toEuclideanLin) = _
    rw [_root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.toMatrix_adjoint]
    rfl
  have iso (A : Matrix d d ℂ) : frobNormSqOf A = frobNormSqOf (U A) := by
    rw [← re_trace_conjTranspose_mul_self, ← re_trace_conjTranspose_mul_self,
      ← adj, ← map_mul, traceU]
  rw [iso ((1/2 : ℂ) • _), iso (K*X-X*K), map_smul, map_sub, map_sub]
  simp only [map_mul, entry S s hs, entry K k hk, frobNormSqOf_def, Finset.mul_sum]
  apply Finset.sum_le_sum; intro p _
  apply Finset.sum_le_sum; intro q _
  simpa only [_root_.Matrix.smul_apply, smul_eq_mul, _root_.Matrix.sub_apply, _root_.Matrix.mul_diagonal, _root_.Matrix.diagonal_mul]
    using parity_entry hc (gap p) (gap q) (U X p q)
end PaperLib
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem pair_commutator_lower {n : ℕ} {i j : Fin n} (hij : i ≠ j) (β : ℝ) (hβ : 0 ≤ β)
    {f : ℝ → ℂ} (hf : KMSRel f) (X : Op n) :
    16 * mf β f ^ 4 * kmsNormSq β ((1/2 : ℂ) • (X - swapOp i j * X * swapOp i j)) ≤
      kmsNormSq β (comm (pairEnergy β f i j) X) := by
  let S := swapOp i j
  let K := pairEnergy β f i j
  let Q := rhoPow β (1/4) n
  have hHS : Commute (Hn n) S :=
    (DaviesPort.SpinSymmetry.permU_commutes_casimir (Equiv.swap i j)).symm.smul_left _
  have commuteQ (A : Op n) (h : Commute A (Hn n)) : Commute A Q :=
    ((h.smul_right _).exp_right).smul_right _
  have transport (A B : Op n) (ha : Commute A Q) (hb : Commute B Q) :
      Q*(A*X*B)*Q = A*(Q*X*Q)*B := by
    simp only [mul_assoc]
    rw [ha.symm.left_comm, hb.eq]
  have hq := commuteQ K (pair_energy_commutes_hamiltonian β f i j)
  have hs := commuteQ S hHS.symm
  obtain ⟨b,e,s,k,h⟩ := pair_joint_spectrum hij hβ hf
  have estimate := PaperLib.parity_commutator_frobenius b S K (Q*X*Q) s k
    (c := 4 * mf β f ^ 2) (by positivity) (fun p => (h p).2.1) (fun p => (h p).2.2.1)
    (fun p => (h p).2.2.2)
  have left : Q * (K*X) * Q = K*(Q*X*Q) := by simpa using transport K 1 hq (Commute.one_left _)
  have right : Q * (X*K) * Q = (Q*X*Q)*K := by simpa using transport 1 K (Commute.one_left _) hq
  rw [kmsNormSq_quarter, kmsNormSq_quarter]
  change _ * frobNormSqOf (Q * ((1/2 : ℂ) • (X - S*X*S)) * Q) ≤ frobNormSqOf (Q*(K*X-X*K)*Q)
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, transport S S hs hs, left, right]
  convert estimate using 2 <;> ring
end PhaseDiagram
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
open SysBathGibbs (hsNorm kmsNorm gibbsPow)
open scoped Matrix Matrix.Norms.L2Operator
private theorem hsNorm_eq_frob {d : Type} [Fintype d] [DecidableEq d] (D : Matrix d d ℂ) :
    hsNorm D = frobNormOf D := by
  rw [hsNorm, frobNormOf_def, ← re_trace_conjTranspose_mul_self]
  rfl
theorem kms_product_bound {d : Type} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (β c : ℝ) (A B X : Matrix d d ℂ)
    (ha : opNorm (NormedSpace.exp ((-((β / 4 : ℝ) : ℂ)) • H) * A *
      NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H)) ≤ c)
    (hb : opNorm (NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H) * B *
      NormedSpace.exp ((-((β / 4 : ℝ) : ℂ)) • H)) ≤ c) :
    kmsNorm β H (A * B * X - X * (A * B)) ^ 2 ≤
      2 * c ^ 2 * (kmsNorm β H (A * X - X * A) ^ 2 + kmsNorm β H (B * X - X * B) ^ 2) := by
  let T := (((β / 4 : ℝ) : ℂ)) • H
  let U := NormedSpace.exp (-T)
  let V := NormedSpace.exp T
  let r := ((((NormedSpace.exp ((-(β : ℂ)) • H)).trace.re ^ (-(1 / 4) : ℝ) : ℝ) : ℂ))
  let Q := gibbsPow β H (1 / 4)
  let D := fun J : Matrix d d ℂ ↦ J * X - X * J
  have hQ : Q = r • U := by simp only [Q, r, U, T, gibbsPow, ← neg_smul, one_div_mul_eq_div]
  have hUV : U * V = 1 := by
    rw [show U * V = NormedSpace.exp (-T + T) from (Matrix.exp_add_of_commute _ _ (Commute.refl T).neg_left).symm,
      neg_add_cancel, NormedSpace.exp_zero]
  have hVU : V * U = 1 := by
    rw [show V * U = NormedSpace.exp (T + -T) from (Matrix.exp_add_of_commute _ _ (Commute.refl T).neg_right).symm,
      add_neg_cancel, NormedSpace.exp_zero]
  have hprod : Q * D (A * B) * Q =
      (U * A * V) * (Q * D B * Q) + (Q * D A * Q) * (V * B * U) := by
    have h₁ : (U * A * V) * (U * D B * U) = (U * A) * (D B * U) := by
      simp only [mul_assoc, ← mul_assoc V U, hVU, one_mul]
    have h₂ : (U * D A * U) * (V * B * U) = (U * D A) * (B * U) := by
      simp only [mul_assoc, ← mul_assoc U V, hUV, one_mul]
    simp only [hQ, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h₁, h₂]
    dsimp [D]
    congr 2
    noncomm_ring
  have ha' : ‖U * A * V‖ ≤ c := by
    simpa only [U, V, T, neg_smul, opNorm, Matrix.l2_opNorm_toEuclideanCLM] using ha
  have hb' : ‖V * B * U‖ ≤ c := by
    simpa only [U, V, T, neg_smul, opNorm, Matrix.l2_opNorm_toEuclideanCLM] using hb
  let f := fun J : Matrix d d ℂ ↦ frobNormOf (Q * D J * Q)
  have hf (J : Matrix d d ℂ) : 0 ≤ f J := Real.sqrt_nonneg _
  have h (J : Matrix d d ℂ) : kmsNorm β H (D J) = f J := hsNorm_eq_frob _
  have hle : f (A * B) ≤ c * (f A + f B) := calc
    _ ≤ frobNormOf ((U * A * V) * (Q * D B * Q)) + frobNormOf ((Q * D A * Q) * (V * B * U)) := by
      unfold f
      rw [hprod]
      exact frobNormOf_add_le _ _
    _ ≤ ‖U * A * V‖ * f B + f A * ‖V * B * U‖ :=
      add_le_add (frobNormOf_mul_le_l2OpNorm_mul _ _) (frobNormOf_mul_le_mul_l2OpNorm _ _)
    _ ≤ c * f B + f A * c := add_le_add (mul_le_mul_of_nonneg_right ha' (hf B))
      (mul_le_mul_of_nonneg_left hb' (hf A))
    _ = _ := by ring
  change kmsNorm β H (D (A * B)) ^ 2 ≤ 2 * c ^ 2 * (kmsNorm β H (D A) ^ 2 + kmsNorm β H (D B) ^ 2)
  simp only [h]
  calc
    _ ≤ (c * (f A + f B)) ^ 2 := pow_le_pow_left₀ (hf (A * B)) hle 2
    _ ≤ _ := by
      rw [mul_pow, mul_assoc 2 (c ^ 2), mul_left_comm 2 (c ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      nlinarith [sq_nonneg (f A - f B)]
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMissionPort
open scoped Matrix.Norms.L2Operator
namespace PhaseDiagram
theorem kmsNormSq_eq_sysBath {n : ℕ} (β : ℝ) (X : Op n) :
    kmsNormSq β X = SysBathGibbs.kmsNorm β (Hn n) X ^ 2 := by
  let Q := rhoPow β (1/4) n
  rw [kmsNormSq_quarter]
  change Matrix.frobNormSqOf (Q*X*Q) = (Real.sqrt ((Q*X*Q)ᴴ*(Q*X*Q)).trace.re)^2
  rw [show ((Q*X*Q)ᴴ*(Q*X*Q)).trace.re = Matrix.frobNormSqOf (Q*X*Q) from
    Matrix.re_trace_conjTranspose_mul_self (Q*X*Q), Real.sq_sqrt]
  simp only [Matrix.frobNormSqOf_def]
  positivity
private theorem modular_conjugate_exp {n : ℕ} (β q : ℝ) (X : Op n) :
    rhoPow β q n * X * rhoPow β (-q) n =
      NormedSpace.exp ((-((q*β : ℝ) : ℂ)) • Hn n) * X *
        NormedSpace.exp (((q*β : ℝ) : ℂ) • Hn n) := by
  simp [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), neg_mul]
theorem kms_product_commutator {n : ℕ} (β c : ℝ) (A B X : Op n)
    (ha : ‖rhoPow β (1/4) n * A * rhoPow β (-(1/4)) n‖ ≤ c)
    (hb : ‖rhoPow β (-(1/4)) n * B * rhoPow β (1/4) n‖ ≤ c) :
    kmsNormSq β (MFHeisGibbs.comm (A*B) X) ≤
      2*c^2*(kmsNormSq β (MFHeisGibbs.comm A X) + kmsNormSq β (MFHeisGibbs.comm B X)) := by
  simp only [kmsNormSq_eq_sysBath, MFHeisGibbs.comm]
  apply kms_product_bound
  · rw [modular_conjugate_exp] at ha
    simpa only [one_div_mul_eq_div, DaviesMFHeis.opNorm, Matrix.cstar_norm_def] using ha
  · have he := modular_conjugate_exp β (-(1/4)) B
    rw [neg_neg] at he
    rw [he] at hb
    simpa only [neg_mul, one_div_mul_eq_div, Complex.ofReal_neg, neg_neg, DaviesMFHeis.opNorm, Matrix.cstar_norm_def] using hb
end PhaseDiagram
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Set Filter Asymptotics Bornology
open scoped Matrix.Norms.L2Operator Topology
variable {d : Type*} [Fintype d] [DecidableEq d]
theorem complexTime_component (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (z : ℂ) (A : Matrix d d ℂ) :
    NormedSpace.exp (z • H) * bohrComponent H hH ω A * NormedSpace.exp (-(z • H)) =
      Complex.exp (z * ω) • bohrComponent H hH ω A := by
  let B := bohrComponent H hH ω A
  let : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : H * B = ω • B + B * H :=
    sub_eq_iff_eq_add.mp (hamiltonian_commutator_bohrComponent H hH ω A)
  have h' : SemiconjBy B (algebraMap ℂ _ (z * ω) + z • H) (z • H) := by
    change B * _ = (z • H) * B
    rw [mul_add, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, Matrix.mul_smul,
      Matrix.smul_mul, h, smul_add, ← Complex.coe_smul, smul_smul]
  have eh := h'.exp_right.eq.symm
  rw [NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left ..),
    ← NormedSpace.map_exp (algebraMap ℂ (Matrix d d ℂ)) (continuous_algebraMap ..),
    ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] at eh
  change NormedSpace.exp (z • H) * B * NormedSpace.exp (-(z • H)) = _
  rw [eh, Matrix.mul_smul, Matrix.smul_mul, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero, mul_one]
theorem complexTime_norm_imaginary (H : Matrix d d ℂ) (hH : H.IsHermitian) (t : ℝ)
    (A : Matrix d d ℂ) :
    ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) * A *
      NormedSpace.exp (-(((t : ℂ) * Complex.I) • H))‖ = ‖A‖ := by
  let : NormedAlgebra ℚ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs : ((t : ℂ) * Complex.I) • H ∈ skewAdjoint (Matrix d d ℂ) :=
    hH.isSelfAdjoint.smul_mem_skewAdjoint (by
      change star ((t : ℂ) * Complex.I) = -_
      simp [mul_comm])
  rw [CStarRing.norm_mul_mem_unitary _ (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    ((skewAdjoint _).neg_mem hs)), CStarRing.norm_mem_unitary_mul _
      (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs)]
end Papers.arxiv_2607_21798
end
end
section
namespace PhaseDiagram
open MFHeisGibbs Matrix Papers.arxiv_2607_21798
open scoped Matrix.Norms.L2Operator
theorem heisEvol_sig {n : ℕ} (t w : ℝ) (i : Fin n) (a : Fin 3) :
    heisEvol t (sig i a w) = Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) • sig i a w := by
  unfold heisEvol sig
  rw [mission_bohr_component]
  simpa only [neg_smul] using
    complexTime_component (Hn n) (Hn_isHermitian n) w (Complex.I * (t : ℂ)) (pauliAt i a)
theorem heisEvol_Bjump {n : ℕ} (t β : ℝ) (f : ℝ → ℂ) (i : Fin n) (a : Fin 3) :
    heisEvol t (Bjump β f i a) =
      ∑ w ∈ bohr n, (fTilde f (β*w) * Complex.exp (Complex.I * (t : ℂ) * (w : ℂ))) • sig i a w := by
  unfold Bjump sigFilter
  change _ * (∑ w ∈ bohr n, _ • sig i a w) * _ = _
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro w _
  change _ • heisEvol t (sig i a w) = _
  rw [heisEvol_sig, smul_smul]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace PhaseDiagram
theorem gibbs_conjugate_sig {n : ℕ} (β a w : ℝ) (i : Fin n) (k : Fin 3) :
    rhoPow β a n * sig i k w * rhoPow β (-a) n =
      (Real.exp (-a*β*w) : ℂ) • sig i k w := by
  have he := complexTime_component (Hn n) (Hn_isHermitian n) w (-(↑(a*β) : ℂ)) (pauliAt i k)
  rw [← mission_bohr_component] at he
  change NormedSpace.exp _ * sig i k w * NormedSpace.exp _ = _ at he
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), neg_neg, neg_mul, Complex.ofReal_neg, neg_smul] at *
  convert he using 2 <;> try push_cast <;> first | rfl | simp
theorem quarter_jump_weights {n : ℕ} (β t : ℝ) {f : ℝ → ℂ} (hf : KMSRel f)
    (i : Fin n) (a : Fin 3) :
    let B := heisEvol t (Bjump β f i a)
    let phase := fun w : ℝ => Complex.exp (Complex.I * (t : ℂ) * (w : ℂ))
    rhoPow β (1/4) n * B * rhoPow β (-(1/4)) n =
      ∑ w ∈ bohr n, (f (β*w) * phase w) • sig i a w ∧
    rhoPow β (-(1/4)) n * B * rhoPow β (1/4) n =
      ∑ w ∈ bohr n, (conj (f (-(β*w))) * phase w) • sig i a w := by
  intro B phase
  have gen (q : ℝ) : rhoPow β q n * B * rhoPow β (-q) n =
      ∑ w ∈ bohr n, ((Real.exp (-q*β*w) : ℂ) * fTilde f (β*w) * phase w) • sig i a w := by
    simp only [B, heisEvol_Bjump, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      gibbs_conjugate_sig, smul_smul, phase]
    apply Finset.sum_congr rfl; intro w _
    congr 1
    ring
  have pos (x : ℝ) : (Real.exp (-x/4) : ℂ) * fTilde f x = f x := by
    rw [fTilde, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp [show -x/4+x/4=0 by ring]
  have neg (x : ℝ) : (Real.exp (x/4) : ℂ) * fTilde f x = conj (f (-x)) := by
    have h := congrArg conj (pos (-x))
    simpa only [map_mul, Complex.conj_ofReal, neg_neg, symmetrized_reflect hf, Complex.conj_conj] using h
  constructor
  · rw [gen]
    apply Finset.sum_congr rfl; intro w _
    rw [show -(1/4:ℝ)*β*w = -(β*w)/4 by ring, pos]
  · have h := gen (-(1/4))
    rw [neg_neg] at h
    rw [h]
    apply Finset.sum_congr rfl; intro w _
    rw [show (1/4:ℝ)*β*w = (β*w)/4 by ring, neg]
end PhaseDiagram
end
section
open Papers.arxiv_2607_21798 (SpinLevel twiceSectorSpin)
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesPort.Radial
namespace PhaseDiagram
def spinNeighbors (n : ℕ+) (u : SpinLevel n) : Finset (SpinLevel n) :=
  Finset.univ.filter fun v => u.val = v.val ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val
theorem spinNeighbors_card (n : ℕ+) (u : SpinLevel n) : (spinNeighbors n u).card ≤ 3 := by
  apply le_trans (Finset.card_le_card_of_injOn (fun v : SpinLevel n => v.val)
    (t := {u.val, u.val+1, u.val-1}) _ Fin.val_injective.injOn) Finset.card_le_three
  intro v hv
  change v ∈ spinNeighbors n u at hv
  simp only [spinNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  omega
theorem pauli_spin_block_zero (n : ℕ+) (i : Fin (n : ℕ)) (a : Fin 3) (u v : SpinLevel n)
    (hv : v ∉ spinNeighbors n u) :
    spinLevelProjector n u * pauliAt i a * spinLevelProjector n v = 0 := by
  have hu := u.isLt
  have hv' := v.isLt
  change u.val < (n : ℕ)/2+1 at hu
  change v.val < (n : ℕ)/2+1 at hv'
  simp only [spinNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv
  have hz := Twirl.siteSpin_block_eq_zero_of_nonadjacent i a (twiceSectorSpin n u) (twiceSectorSpin n v)
    (by unfold twiceSectorSpin; omega) (by unfold twiceSectorSpin; omega) (by unfold twiceSectorSpin; omega)
  have hA : pauliAt i a = (2 : ℂ) • spinAt i a := pauli_eq_twice i a
  rw [hA, Matrix.mul_smul, Matrix.smul_mul]
  exact (congrArg ((2 : ℂ) • ·) hz).trans (smul_zero _)
theorem spinNeighbor_energy_diff (n : ℕ+) (u v : SpinLevel n) (hv : v ∈ spinNeighbors n u) :
    |spinLevelEnergy n u-spinLevelEnergy n v| ≤ 1 := by
  have mem (k : SpinLevel n) : gridSpin n k ∈ spins n := by
    rw [gridSpin_eq]
    exact Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩
  have adj (r s : SpinLevel n) (h : r.val+1=s.val) : |spinLevelEnergy n r-spinLevelEnergy n s| ≤ 1 := by
    have hr : gridSpin n r = gridSpin n s + 1 := by
      rw [gridSpin_eq, gridSpin_eq]
      have hc := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at hc
      linarith
    have he := Bandwidth.adjacent_energy_le_one n (gridSpin n s) (mem s) (hr ▸ mem r)
    simpa only [spinLevelEnergy, ← hr] using he
  simp only [spinNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with h|h|h
  · simp [Fin.ext h]
  · exact adj u v h
  · rw [abs_sub_comm]; exact adj v u h
end PhaseDiagram
end
section
open Papers.arxiv_2607_21798 (SpinLevel twiceSectorSpin)
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesPort.Radial
namespace PhaseDiagram
theorem spin_filter_blocks (n : ℕ+) (A : Op n) (c : ℝ → ℂ) :
    bohrFilter (Hn_isHermitian n) c A =
      ∑ u : SpinLevel n, ∑ v : SpinLevel n,
        c (spinLevelEnergy n u - spinLevelEnergy n v) •
          (spinLevelProjector n u * A * spinLevelProjector n v) := by
  classical
  let hH := Hn_isHermitian n
  let S := specFinset hH
  have levels : Papers.arxiv_2607_21798.energyLevels (Hn n) hH = S := by
    apply Finset.coe_injective
    rw [Papers.arxiv_2607_21798.energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [S, specFinset]
  let e : SpinLevel n ≃ S := (spinLevelEnergyEquiv n).trans (Equiv.setCongr (congrArg (↑· : Finset ℝ → Set ℝ) levels))
  have projector (u : SpinLevel n) : specProj hH (e u) = spinLevelProjector n u := by
    change specProj hH (spinLevelEnergy n u) = _
    rw [HeisenbergPort.specProj_cfc]
    exact Hn_eigenspaceProj n _
  have eval (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) :
      ∑ w ∈ bohrFreqs hH, c w • (if u-v = w then specProj hH u * A * specProj hH v else 0) =
        c (u-v) • (specProj hH u * A * specProj hH v) := by
    have hw : u-v ∈ bohrFreqs hH := Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, rfl⟩
    simp [Finset.sum_ite_eq', smul_ite, hw]
  change ∑ w ∈ bohrFreqs hH, c w • (∑ u ∈ S, ∑ v ∈ S, _) = _
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ S, ∑ v ∈ S, c (u-v) • (specProj hH u * A * specProj hH v) := by
      apply Finset.sum_congr rfl; intro u hu
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v hv => eval u v hu hv)
    _ = _ := by
      rw [← Finset.sum_coe_sort]
      apply (e.sum_comp _).symm.trans
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_coe_sort]
      apply (e.sum_comp _).symm.trans
      apply Finset.sum_congr rfl; intro v _
      rw [projector, projector]
      rfl
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem local_pauli_sq {n : ℕ} (i : Fin n) (a : Fin 3) : pauliAt i a * pauliAt i a = 1 := by
  have h := congrArg ((4:ℂ) • ·) (siteSpin_sq a i)
  rw [HeisenbergPort.pauliAt_eq_sitePauli]
  norm_num [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  exact h
end PhaseDiagram
end
section
namespace PaperLib
open scoped BigOperators
theorem sparse_block_norm_sq_le {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V : ι → Submodule ℂ E) (orth : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (z : ∀ i, κ → V i) (w : ι → κ → ℂ) (active : ι → Finset κ) {q : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (count : ∀ i, (active i).card ≤ q) (support : ∀ i j, j ∉ active i → z i j = 0)
    (weight : ∀ i j, z i j ≠ 0 → ‖w i j‖ ≤ C) :
    ‖∑ i, ∑ j, w i j • (z i j : E)‖ ^ 2 ≤
      q * C^2 * ∑ i, ∑ j, ‖z i j‖^2 := by
  classical
  have row (i : ι) :
      ‖∑ j, w i j • z i j‖ ^ 2 ≤ q * C^2 * ∑ j, ‖z i j‖^2 := by
    let s := active i
    have restrict : ∑ j, w i j • z i j = ∑ j ∈ s, w i j • z i j := by
      exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by simp [support i a ha]).symm
    rw [restrict]
    calc
      _ ≤ (∑ j ∈ s, ‖w i j • z i j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ s.card * ∑ j ∈ s, ‖w i j • z i j‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ q * ∑ j ∈ Finset.univ, C^2 * ‖z i j‖^2 := by
        apply mul_le_mul (by exact_mod_cast count i) _ (by positivity) (by positivity)
        refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => by positivity))
        by_cases hz : z i j = 0
        · simp [hz]
        · rw [norm_smul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (weight i j hz) 2) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  have normrow := orth.norm_sum (fun i => ∑ j, w i j • z i j) Finset.univ
  simp only [map_sum, map_smul, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] at normrow
  rw [normrow, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => row i
end PaperLib
end
section
namespace PaperLib
theorem sparse_projector_filter_bound {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : ι → E →ₗ[ℂ] E) (symm : ∀ i, (P i).IsSymmetric)
    (disj : ∀ i j, i ≠ j → ∀ x, P i (P j x) = 0) (res : ∀ x, ∑ i, P i x = x)
    (A : E →ₗ[ℂ] E) (iso : ∀ x, ‖A x‖ = ‖x‖)
    (w : ι → ι → ℂ) (active : ι → Finset ι) {q : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (count : ∀ i, (active i).card ≤ q)
    (support : ∀ i j, j ∉ active i → ∀ x, P i (A (P j x)) = 0)
    (weight : ∀ i j, (∃ x, P i (A (P j x)) ≠ 0) → ‖w i j‖ ≤ C) (x : E) :
    ‖∑ i, ∑ j, w i j • P i (A (P j x))‖ ^ 2 ≤ q * C^2 * ‖x‖^2 := by
  classical
  let V := fun i => LinearMap.range (P i)
  let block := fun i (y : E) => (⟨P i y, y, rfl⟩ : V i)
  have orth : OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) := by
    intro i j hij v u
    rcases v with ⟨_, v, rfl⟩
    rcases u with ⟨_, u, rfl⟩
    change inner ℂ (P i v) (P j u) = 0
    rw [symm i v, disj i j hij, inner_zero_right]
  have parseval (y : E) : ∑ i, ‖P i y‖^2 = ‖y‖^2 := by
    have h := orth.norm_sum (fun i => block i y) Finset.univ
    change ‖∑ i, P i y‖^2 = ∑ i, ‖P i y‖^2 at h
    rw [res] at h
    exact h.symm
  have h := sparse_block_norm_sq_le V orth (fun i j => block i (A (P j x))) w active hC count
    (fun i j hj => Subtype.ext (support i j hj x))
    (fun i j h => weight i j ⟨x, fun hx => h (Subtype.ext hx)⟩)
  change _ ≤ q * C^2 * ∑ i, ∑ j, ‖P i (A (P j x))‖^2 at h
  have mass : ∑ i, ∑ j, ‖P i (A (P j x))‖^2 = ‖x‖^2 := by
    rw [Finset.sum_comm]
    simp_rw [parseval, iso]
    exact parseval x
  rwa [mass] at h
end PaperLib
end
section
open Papers.arxiv_2607_21798 (SpinLevel twiceSectorSpin)
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesPort.Radial
open scoped Matrix.Norms.L2Operator
namespace PhaseDiagram
theorem site_filter_opNorm (n : ℕ+) (i : Fin (n : ℕ)) (a : Fin 3)
    (c : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ w, |w| ≤ 1 → ‖c w‖ ≤ C) :
    ‖sigFilter c i a‖ ≤ 3 * C := by
  classical
  let P := spinLevelProjector n
  let T := fun u : SpinLevel n => (P u).toEuclideanLin
  let A := (pauliAt i a).toEuclideanLin
  have prod (B D : Op n) (x : EuclideanSpace ℂ (Fin (n : ℕ) → Bool)) :
      (B*D).toEuclideanLin x = B.toEuclideanLin (D.toEuclideanLin x) := by
    simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
  have symm (u) : (T u).IsSymmetric := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    change (Pi n (gridSpin n u))ᴴ = Pi n (gridSpin n u)
    rw [← Hn_eigenspaceProj, PaperLib.Matrix.eigenspaceProj_conjTranspose]
  have disj (u v) (huv : u ≠ v) (x) : T u (T v x) = 0 := by
    change (P u).toEuclideanLin ((P v).toEuclideanLin x) = _
    rw [← prod, spinLevelProjector_mul, if_neg huv, map_zero, LinearMap.zero_apply]
  have res (x) : ∑ u, T u x = x := by
    change ∑ u, (P u).toEuclideanLin x = x
    rw [← LinearMap.sum_apply, ← map_sum, show ∑ u, P u = 1 from Spin.sum_Pi_grid n]
    simp [Matrix.toEuclideanLin_apply]
  have iso (x) : ‖A x‖ = ‖x‖ := by
    have symA := Matrix.isSymmetric_toEuclideanLin_iff.mpr (pauliAt_isHermitian i a)
    have inv : A (A x) = x := by
      change (pauliAt i a).toEuclideanLin ((pauliAt i a).toEuclideanLin x) = x
      rw [← prod, local_pauli_sq]
      simp [Matrix.toEuclideanLin_apply]
    have hs : ‖A x‖^2 = ‖x‖^2 := by
      rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, symA x, inv]
    nlinarith [norm_nonneg (A x), norm_nonneg x]
  have zero (u v) (hv : v ∉ spinNeighbors n u) (x) : T u (A (T v x)) = 0 := by
    change (P u).toEuclideanLin ((pauliAt i a).toEuclideanLin ((P v).toEuclideanLin x)) = _
    rw [← prod, ← prod, pauli_spin_block_zero n i a u v hv, map_zero, LinearMap.zero_apply]
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(bohrFilter _ c (pauliAt i a)).toEuclideanLin x‖ ≤ 3*C*‖x‖
  rw [spin_filter_blocks n]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, prod]
  have h := PaperLib.sparse_projector_filter_bound T symm disj res A iso
    (fun u v => c (spinLevelEnergy n u - spinLevelEnergy n v)) (spinNeighbors n)
    hC (spinNeighbors_card n) zero (fun u v ⟨y,hy⟩ => hc _ (spinNeighbor_energy_diff n u v
      (by by_contra h; exact hy (zero u v h y)))) x
  change ‖∑ u, ∑ v, _ • T u (A (T v x))‖ ≤ _
  norm_num at h
  nlinarith [sq_nonneg (C*‖x‖), mul_nonneg hC (norm_nonneg x)]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace PhaseDiagram
theorem quarter_jump_norm (n : ℕ+) (β t : ℝ) (hβ : 0 ≤ β) {f : ℝ → ℂ} (hf : KMSRel f)
    (i : Fin (n : ℕ)) (a : Fin 3) :
    let B := heisEvol t (Bjump β f i a)
    ‖rhoPow β (1/4) n * B * rhoPow β (-(1/4)) n‖ ≤ 3 * Nf β f ∧
    ‖rhoPow β (-(1/4)) n * B * rhoPow β (1/4) n‖ ≤ 3 * Nf β f := by
  let phase := fun w : ℝ => Complex.exp (Complex.I * (t : ℂ) * (w : ℂ))
  have hphase (w : ℝ) : ‖phase w‖ = 1 := by
    simpa only [phase, Complex.ofReal_mul, mul_assoc] using Complex.norm_exp_I_mul_ofReal (t*w)
  have bound {z : ℝ} (hz : |z| ≤ β) : ‖f z‖ ≤ Nf β f := by
    apply le_csSup ((isCompact_Icc.image (continuous_norm.comp hf.1)).bddAbove)
    exact ⟨z, abs_le.mp hz, rfl⟩
  have hC : 0 ≤ Nf β f := (norm_nonneg (f 0)).trans (bound (by simpa only [abs_zero] using hβ))
  intro B
  obtain ⟨hp,hm⟩ := quarter_jump_weights β t hf i a
  rw [show B = heisEvol t (Bjump β f i a) from rfl, hp, hm]
  have hb (w : ℝ) (hw : |w| ≤ 1) : |β*w| ≤ β := by
    rw [abs_mul, abs_of_nonneg hβ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw hβ
  constructor
  · exact site_filter_opNorm n i a (fun w => f (β*w)*phase w) hC
      (fun w hw => by rw [norm_mul, hphase, mul_one]; exact bound (hb w hw))
  · exact site_filter_opNorm n i a (fun w => conj (f (-(β*w)))*phase w) hC
      (fun w hw => by rw [norm_mul, hphase, mul_one, Complex.norm_conj]; exact bound (by simpa only [abs_neg] using hb w hw))
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMissionPort MeasureTheory
namespace PhaseDiagram
open scoped InnerProductSpace MatrixOrder ComplexOrder
theorem finite_sum_kms {n : ℕ} {ι : Type*} [Fintype ι] (β : ℝ) (Z : ι → Op n) :
    kmsNormSq β (∑ i, Z i) ≤ Fintype.card ι * ∑ i, kmsNormSq β (Z i) := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have hnorm (A : Op n) : kmsNormSq β A = ‖A‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) A
  simp only [hnorm]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖Z i‖))
theorem kmsNormSq_scale {n : ℕ} (β : ℝ) (z : ℂ) (X : Op n) :
    kmsNormSq β (z • X) = ‖z‖ ^ 2 * kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have hnorm (A : Op n) : kmsNormSq β A = ‖A‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) A
  simp only [hnorm, norm_smul, mul_pow]
open scoped Matrix.Norms.L2Operator
theorem norm_heisEvol {n : ℕ} (t : ℝ) (A : Op n) : ‖heisEvol t A‖ = ‖A‖ := by
  simpa only [heisEvol, mul_comm (t : ℂ) Complex.I, neg_smul] using
    Papers.arxiv_2607_21798.complexTime_norm_imaginary (Hn n) (Hn_isHermitian n) t A
set_option maxHeartbeats 850000 in
theorem integrable_commutator_weight {n : ℕ} (β : ℝ) (A X : Op n) {w : ℝ → ℝ}
    (hw : Integrable w) :
    Integrable (fun t => kmsNormSq β (MFHeisGibbs.comm (heisEvol t A) X) * w t) := by
  let F : Op n → ℝ := fun Z => kmsNormSq β (MFHeisGibbs.comm Z X)
  have hc : Continuous F := by
    have hB : Continuous (fun Z : Op n => MFHeisGibbs.comm Z X) :=
      (continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id)
    exact Complex.continuous_re.comp
      ((((continuous_const.mul hB.matrix_conjTranspose).mul continuous_const).mul hB).matrix_trace)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Op n) ‖A‖).bddAbove_image hc.norm.continuousOn
  apply hw.bdd_mul (c := M)
  · apply Continuous.aestronglyMeasurable
    apply hc.comp
    have hs : Continuous (fun t : ℝ => Complex.I * (t : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    let : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℂ _
    have ep : Continuous (NormedSpace.exp : Op n → Op n) := NormedSpace.exp_continuous
    exact ((ep.comp (hs.smul continuous_const)).mul continuous_const).mul
      (ep.comp (hs.neg.smul continuous_const))
  · apply Filter.Eventually.of_forall
    intro t
    exact hM ⟨heisEvol t A, by simp [Metric.mem_closedBall, norm_heisEvol], rfl⟩
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped Matrix.Norms.L2Operator
namespace PhaseDiagram
theorem pair_energy_evolved {n : ℕ} (β t : ℝ) (f : ℝ → ℂ) (i j : Fin n) :
    pairEnergy β f i j = (1/2 : ℂ) • ∑ a : Fin 3,
      (heisEvol t (Bjump β f i a) + heisEvol t (Bjump β f j a))^2 := by
  let T := (Complex.I * (t : ℂ)) • Hn n
  let U := NormedSpace.exp T
  let V := NormedSpace.exp (-T)
  have evol (A : Op n) : heisEvol t A = U*A*V := by simp only [heisEvol, U, V, T, neg_smul]
  have unit : V*U = 1 := by
    rw [show V*U = NormedSpace.exp (-T+T) from (Matrix.exp_add_of_commute _ _ (Commute.refl T).neg_left).symm]
    simp
  have mul (A B : Op n) : U*(A*B)*V = (U*A*V)*(U*B*V) := by
    simp only [mul_assoc, ← mul_assoc V U, unit, one_mul]
  have h := (pair_energy_commutes_hamiltonian β f i j).smul_right (-(Complex.I * (t : ℂ)))
  let : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℂ _
  have fixed : heisEvol t (pairEnergy β f i j) = pairEnergy β f i j := by
    simpa only [heisEvol, neg_smul, neg_neg] using h.exp_neg_mul_mul_exp_eq_self
  rw [← fixed, evol, pairEnergy, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [sq, mul, evol, mul_add, add_mul]
private theorem square_sum_bound {n : ℕ} (β C : ℝ) (U V X : Op n)
    (bound : ∀ L R : Op n, ‖L*U*R‖ ≤ 3*C → ‖L*V*R‖ ≤ 3*C → ‖L*(U+V)*R‖ ≤ 6*C)
    (hu : ‖rhoPow β (1/4) n * U * rhoPow β (-(1/4)) n‖ ≤ 3*C ∧
      ‖rhoPow β (-(1/4)) n * U * rhoPow β (1/4) n‖ ≤ 3*C)
    (hv : ‖rhoPow β (1/4) n * V * rhoPow β (-(1/4)) n‖ ≤ 3*C ∧
      ‖rhoPow β (-(1/4)) n * V * rhoPow β (1/4) n‖ ≤ 3*C) :
    kmsNormSq β (MFHeisGibbs.comm ((U+V)^2) X) ≤
      288*C^2*(kmsNormSq β (MFHeisGibbs.comm U X) + kmsNormSq β (MFHeisGibbs.comm V X)) := by
  let u := MFHeisGibbs.comm U X
  let v := MFHeisGibbs.comm V X
  have add : MFHeisGibbs.comm (U+V) X = u+v := by
    simp only [u,v,MFHeisGibbs.comm, mul_add, add_mul]; abel
  have ht := finite_sum_kms β ![u,v]
  simp only [Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat] at ht
  change kmsNormSq β (u+v) ≤ 2*(kmsNormSq β u+kmsNormSq β v) at ht
  have hp := kms_product_commutator β (6*C) (U+V) (U+V) X
    (bound _ _ hu.1 hv.1) (bound _ _ hu.2 hv.2)
  rw [sq]
  apply hp.trans
  rw [add]
  change 2*(6*C)^2*(kmsNormSq β (u+v) + kmsNormSq β (u+v)) ≤
    288*C^2*(kmsNormSq β u + kmsNormSq β v)
  nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg C)]
theorem pair_commutator_pointwise (n : ℕ+) (β t : ℝ) (hβ : 0 ≤ β) {f : ℝ → ℂ} (hf : KMSRel f)
    (i j : Fin (n : ℕ)) (X : Op n) :
    kmsNormSq β (MFHeisGibbs.comm (pairEnergy β f i j) X) ≤
      216 * Nf β f ^ 2 * ∑ a : Fin 3,
        (kmsNormSq β (MFHeisGibbs.comm (heisEvol t (Bjump β f i a)) X) +
         kmsNormSq β (MFHeisGibbs.comm (heisEvol t (Bjump β f j a)) X)) := by
  let U := fun (k : Fin (n : ℕ)) (a : Fin 3) => heisEvol t (Bjump β f k a)
  let B := fun a => U i a + U j a
  let D := fun Y : Op n => MFHeisGibbs.comm Y X
  have dir (a : Fin 3) : kmsNormSq β (D (B a ^ 2)) ≤
      288 * Nf β f ^ 2 * (kmsNormSq β (D (U i a)) + kmsNormSq β (D (U j a))) := by
    apply square_sum_bound β (Nf β f) (U i a) (U j a) X _ (quarter_jump_norm n β t hβ hf i a)
      (quarter_jump_norm n β t hβ hf j a)
    intro L R hx hy
    rw [mul_add, add_mul]
    exact (norm_add_le _ _).trans (by linarith)
  have sum := finite_sum_kms β (fun a : Fin 3 => D (B a ^ 2))
  simp only [Fintype.card_fin, Nat.cast_ofNat] at sum
  have expand : D (pairEnergy β f i j) = (1/2 : ℂ) • ∑ a, D (B a ^ 2) := by
    rw [pair_energy_evolved β t]
    simp only [D,B,U,MFHeisGibbs.comm, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib, smul_sub]
  change kmsNormSq β (D (pairEnergy β f i j)) ≤ _
  rw [expand, kmsNormSq_scale, norm_div, norm_one]
  norm_num
  have total := Finset.sum_le_sum (s := Finset.univ) (fun a _ => dir a)
  rw [← Finset.mul_sum] at total
  linarith only [total,sum]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs MeasureTheory
namespace PhaseDiagram
noncomputable def pairSiteEnergy {n : ℕ} (β : ℝ) (f : ℝ → ℂ) (i : Fin n) (X : Op n) : ℝ :=
  if β = 0 then (‖f 0‖^2 / 2) * ∑ a : Fin 3, kmsNormSq 0 (MFHeisGibbs.comm (pauliAt i a) X)
  else ∑ a : Fin 3, ∫ t : ℝ, kmsNormSq β (MFHeisGibbs.comm (heisEvol t (Bjump β f i a)) X) *
    (β * Real.cosh (2 * Real.pi * t / β))⁻¹
theorem sum_pairSiteEnergy {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (f : ℝ → ℂ) (X : Op n)
    (hot : dirichlet 0 (LC 0 f n) X = (‖f 0‖^2/2) * ∑ i : Fin n, ∑ a : Fin 3,
      kmsNormSq 0 (MFHeisGibbs.comm (pauliAt i a) X))
    (pos : 0 < β → dirichlet β (LC β f n) X = ∑ i : Fin n, ∑ a : Fin 3, ∫ t : ℝ,
      kmsNormSq β (MFHeisGibbs.comm (heisEvol t (Bjump β f i a)) X) *
        (β * Real.cosh (2 * Real.pi * t / β))⁻¹) :
    ∑ i, pairSiteEnergy β f i X = dirichlet β (LC β f n) X := by
  rcases hβ.eq_or_lt with rfl|hp
  · simp only [pairSiteEnergy, if_true, eq_self, ← Finset.mul_sum, hot]
  · simpa only [pairSiteEnergy, if_neg hp.ne'] using (pos hp).symm
private theorem zero_jump_sq {n : ℕ} (f : ℝ → ℂ) (i : Fin n) (a : Fin 3) (X : Op n) :
    kmsNormSq 0 (MFHeisGibbs.comm (heisEvol 0 (Bjump 0 f i a)) X) =
      ‖f 0‖^2 * kmsNormSq 0 (MFHeisGibbs.comm (pauliAt i a) X) := by
  have hj : Bjump 0 f i a = f 0 • pauliAt i a := by
    change ∑ w ∈ bohr n, fTilde f (0*w) • sig i a w = _
    simp only [zero_mul, fTilde, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul,
      ← Finset.smul_sum, sum_pauli_components]
  simp [heisEvol, hj, MFHeisGibbs.comm, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, kmsNormSq_scale]
theorem pair_commutator_upper (n : ℕ+) (β : ℝ) (hβ : 0 ≤ β) {f : ℝ → ℂ} (hf : KMSRel f)
    (i j : Fin (n : ℕ)) (X : Op n)
    (mass : 0 < β → ∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹ = 1/2) :
    kmsNormSq β (MFHeisGibbs.comm (pairEnergy β f i j) X) ≤
      432 * Nf β f ^ 2 * (pairSiteEnergy β f i X + pairSiteEnergy β f j X) := by
  rcases hβ.eq_or_lt with rfl|hp
  · have h := pair_commutator_pointwise n 0 0 le_rfl hf i j X
    simp only [zero_jump_sq, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    simp only [pairSiteEnergy, if_true, eq_self]
    linarith only [h]
  let w := fun t : ℝ => (β * Real.cosh (2 * Real.pi * t / β))⁻¹
  let K := kmsNormSq β (MFHeisGibbs.comm (pairEnergy β f i j) X)
  let c := 216*Nf β f^2
  let G := fun (k : Fin (n : ℕ)) (a : Fin 3) (t : ℝ) =>
    kmsNormSq β (MFHeisGibbs.comm (heisEvol t (Bjump β f k a)) X) * w t
  have hm : ∫ t, w t = 1/2 := mass hp
  have hint : Integrable w := by
    by_contra h
    rw [integral_undef h] at hm
    norm_num at hm
  have hg (k a) : Integrable (G k a) := integrable_commutator_weight β (Bjump β f k a) X hint
  have point (t : ℝ) : K*w t ≤ c * ∑ a, (G i a t + G j a t) := by
    have h := mul_le_mul_of_nonneg_right (pair_commutator_pointwise n β t hp.le hf i j X)
      (show 0 ≤ w t from inv_nonneg.mpr (mul_nonneg hp.le (Real.cosh_pos _).le))
    simpa only [K,c,G,mul_assoc, Finset.sum_mul, add_mul] using h
  have hi := integral_mono (hint.const_mul K)
    ((integrable_finsetSum _ fun a _ => (hg i a).add (hg j a)).const_mul c) point
  change (∫ t, K*w t) ≤ ∫ t, c*(∑ a, (G i a t + G j a t)) at hi
  rw [integral_const_mul, hm, integral_const_mul, integral_finsetSum Finset.univ (f := fun a t => G i a t + G j a t) fun a _ => (hg i a).add (hg j a)] at hi
  have split (a : Fin 3) : (∫ t, (G i a t + G j a t)) = (∫ t, G i a t) + ∫ t, G j a t :=
    integral_add (hg i a) (hg j a)
  simp_rw [split] at hi
  rw [Finset.sum_add_distrib] at hi
  change K ≤ _
  simp only [pairSiteEnergy, if_neg hp.ne']
  change K ≤ 432*Nf β f^2*((∑ a, ∫ t, G i a t)+(∑ a, ∫ t, G j a t))
  dsimp only [c] at hi
  linarith only [hi]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexConjugate
namespace PhaseDiagram
noncomputable def coherentTest {n : ℕ} (β : ℝ) (X : Op n) : Op n →ₗ[ℂ] ℂ where
  toFun := kmsInner β X
  map_add' A B := by simp [kmsInner, mul_add]
  map_smul' c A := by simp [kmsInner, Matrix.mul_smul]
end PhaseDiagram
end
section
section
namespace PhaseDiagram.Weighted
open Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end PhaseDiagram.Weighted
end
end
section
open Matrix MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798
namespace PhaseDiagram
private theorem trace_pair_shift {n : ℕ} (R J K X Y : Op n) (c d : ℝ)
    (hJ : J * R = c • (R*J)) (hK : R * Kᴴ = d • (Kᴴ*R)) :
    (R * (Jᴴ * X * K)ᴴ * R * Y).trace = ((d*c : ℝ):ℂ) * (R * Xᴴ * R * (J * Y * Kᴴ)).trace := by
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R Kᴴ, hK]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [← mul_assoc J R, hJ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Kᴴ]
  simp only [Complex.ofReal_mul, mul_assoc]
theorem adjoint_gain_term {n : ℕ} (β : ℝ) (i : Fin n) (a : Fin 3) (u v : ℝ) (X Y : Op n) :
    kmsInner β ((sig i a u)ᴴ * X * sig i a v) Y = (Real.exp (β*(u+v)/2):ℂ) *
      kmsInner β X ((sig i a (-u))ᴴ * Y * sig i a (-v)) := by
  let H := Hn n
  let R := thermalWeight H (β/2)
  have hR : Rᴴ = R := (thermalWeight_isHermitian H _).eq
  have left (w : ℝ) : R * sig i a w = Real.exp (-(β/2)*w) • (sig i a w * R) := by
    simp only [R, H, sig, mission_bohr_component, bohrComponent]
    exact thermalWeight_mul_component (Hn n) (Hn_isHermitian n) (β/2) w (pauliAt i a)
  have right (w : ℝ) : sig i a w * R = Real.exp (β*w/2) • (R * sig i a w) := by
    have h := congrArg Matrix.conjTranspose (left (-w))
    simpa only [sig_reflect, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
      star_trivial, hR, neg_mul_neg, show β/2*w=β*w/2 by ring] using h
  have rev : R * (sig i a v)ᴴ = Real.exp (β*v/2) • ((sig i a v)ᴴ * R) := by
    simpa only [sig_reflect, neg_mul_neg, show β/2*v=β*v/2 by ring] using left (-v)
  have h := trace_pair_shift R (sig i a u) (sig i a v) X Y _ _ (right u) rev
  rw [← Real.exp_add, show β*v/2 + β*u/2 = β*(u+v)/2 by ring] at h
  simp only [kmsInner_eq_gibbsKMS, gibbsKMS, sig_reflect, conjTranspose_conjTranspose, ← mul_div_assoc]
  exact congrArg (fun z : ℂ => z / (thermalPartition (Hn n) β : ℂ)) h
private theorem gain_kms_sum {n : ℕ} (β : ℝ) (k : ℝ → ℝ → ℂ) (X Y : Op n) :
    kmsInner β (frequencyTransition k n X) Y =
      ∑ j : Fin n × Fin 3, ∑ u ∈ bohr n, ∑ v ∈ bohr n,
        (star (k u v) * (Real.exp (β*(u+v)/2):ℂ)) *
          kmsInner β X ((sig j.1 j.2 (-u))ᴴ * Y * sig j.1 j.2 (-v)) := by
  simp only [frequencyTransition, kmsInner, LinearMap.sum_apply, LinearMap.smul_apply, conjMap,
    LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sum, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  change star (k u v) * kmsInner β ((sig j.1 j.2 u)ᴴ * X * sig j.1 j.2 v) Y = _
  rw [adjoint_gain_term]
  simp only [mul_assoc, kmsInner]
theorem frequency_gain_balance {n : ℕ} (β : ℝ) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, k (-u) (-v) = star (k u v) * (Real.exp (β*(u+v)/2):ℂ)) (X Y : Op n) :
    kmsInner β X (frequencyTransition k n Y) = kmsInner β (frequencyTransition k n X) Y := by
  rw [gain_kms_sum]
  simp_rw [← hk]
  simp only [frequencyTransition, LinearMap.sum_apply, LinearMap.smul_apply]
  change (coherentTest β X) (∑ j : Fin n × Fin 3, ∑ u ∈ bohr n, ∑ v ∈ bohr n,
    k u v • ((sig j.1 j.2 u)ᴴ * Y * sig j.1 j.2 v)) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_equiv (Equiv.neg ℝ) (bohr_closed_neg n · |>.symm)
  intro u _
  apply Finset.sum_equiv (Equiv.neg ℝ) (bohr_closed_neg n · |>.symm)
  intro v _
  simp [coherentTest]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798
open scoped Matrix
namespace PhaseDiagram
end PhaseDiagram
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped InnerProductSpace
private theorem rayleigh_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} {r : ℝ} {x : E} (hx : x ≠ 0) (he : T x = (r : ℂ) • x) :
    (inner ℂ (T x) x).re / ‖x‖ ^ 2 = r := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (inner ℂ x x).re = ‖x‖ ^ 2
    from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp [hx]
private theorem rayleigh_on_complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {x : E} (hx : x ≠ 0)
    (hxK : x ∈ (LinearMap.ker T)ᗮ) :
    ∃ g : ℝ, IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T (r : ℂ)} g ∧
      IsLeast {r : ℝ | ∃ y : E, y ≠ 0 ∧ y ∈ (LinearMap.ker T)ᗮ ∧
        r = (inner ℂ (T y) y).re / ‖y‖ ^ 2} g := by
  let K := (LinearMap.ker T)ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → T y ∈ K := by
    intro y _ v hv
    rw [← hT, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := T.restrict hinv
  have hs : S.IsSymmetric := hT.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  have : Nonempty {y : K // y ≠ 0} := ⟨⟨⟨x, hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let g := ⨅ y, q y
  have hq : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hp (y : K)) (sq_nonneg _)
  have hle (y : K) (hy : y ≠ 0) : g ≤ (inner ℂ (S y) y).re / ‖y‖ ^ 2 :=
    ciInf_le (f := q) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact hq z⟩ ⟨y, hy⟩
  have hEig : Module.End.HasEigenvalue S (g : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := hEig.exists_hasEigenvector
  have hev : S v = (g : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hev' : T v = (g : ℂ) • (v : E) := congrArg Subtype.val hev
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hg₀ : g ≠ 0 := by
    intro heq
    have hvK : (v : E) ∈ LinearMap.ker T := by simpa [heq, LinearMap.mem_ker] using hev'
    exact hvne (inner_self_eq_zero.mp (v.property v hvK))
  have hpos : 0 < g := lt_of_le_of_ne (le_ciInf hq) hg₀.symm
  have hval : Module.End.HasEigenvalue T (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hev', hvne⟩
  refine ⟨g, ⟨⟨hpos, hval⟩, ?_⟩, ⟨⟨v, hvne, v.property,
    (rayleigh_of_eigen hvne hev').symm⟩, ?_⟩⟩
  · rintro r ⟨hr, he⟩
    obtain ⟨y, hy, hy₀⟩ := he.exists_hasEigenvector
    have hyK : y ∈ K := by
      intro z hz
      apply hT.orthogonalFamily_eigenspaces (show (0 : ℂ) ≠ r from
        Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne')) ⟨z, ?_⟩ ⟨y, hy⟩
      simpa only [Module.End.eigenspace_zero] using hz
    calc g ≤ (inner ℂ (T y) y).re / ‖y‖ ^ 2 :=
            hle ⟨y, hyK⟩ (fun h ↦ hy₀ (congrArg Subtype.val h))
         _ = r := rayleigh_of_eigen hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · rintro _ ⟨y, hy, hyK, rfl⟩
    exact hle ⟨y, hyK⟩ (fun h ↦ hy (congrArg Subtype.val h))
@[expose, instance_reducible] noncomputable def kmsCore {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    InnerProductSpace.Core ℂ (Matrix d d ℂ) where
  inner := gibbsKMS H β
  conj_inner_symm x y := gibbsKMS_conj H β y x
  re_inner_nonneg := gibbsKMS_self_nonneg hH β
  add_left x y z := by
    simp [gibbsKMS, Matrix.mul_add, Matrix.add_mul, add_div]
  smul_left x y r := by
    simp [gibbsKMS, mul_div_assoc]
  definite x h := (gibbsKMS_self_eq_zero_iff hH β x).mp h
theorem exists_isDaviesGap_kms_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re)
    {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ IsLeast {r : ℝ | ∃ Y : Matrix d d ℂ, Y ≠ 0 ∧
      (∀ A, L A = 0 → gibbsKMS H β A Y = 0) ∧
      r = (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re} g := by
  let C : InnerProductSpace.Core ℂ (Matrix d d ℂ) := kmsCore hH β
  let : NormedAddCommGroup (Matrix d d ℂ) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix d d ℂ) := InnerProductSpace.ofCore (inferInstance :
    PreInnerProductSpace.Core ℂ (Matrix d d ℂ))
  have hs' : (-L).IsSymmetric := hs
  have hp' : ∀ Y, 0 ≤ (inner ℂ ((-L) Y) Y).re :=
    fun Y ↦ by change 0 ≤ (gibbsKMS H β ((-L) Y) Y).re; rw [hs]; exact hp _
  have hmem (Y : Matrix d d ℂ) : Y ∈ (LinearMap.ker (-L))ᗮ ↔
      ∀ A, L A = 0 → gibbsKMS H β A Y = 0 := by
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    rfl
  obtain ⟨g, hg, hmin⟩ := rayleigh_on_complement hs' hp' hx ((hmem X).mpr horth)
  refine ⟨g, (isDaviesGap_iff L g).mpr hg, ?_⟩
  have hquot (Y : Matrix d d ℂ) : (inner ℂ ((-L) Y) Y).re / ‖Y‖ ^ 2 =
      (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (gibbsKMS H β ((-L) Y) Y).re / _ = _
    rw [hs]
    rfl
  simpa only [hmem, hquot] using hmin
end Papers.arxiv_2607_21798
end
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMissionPort Papers.arxiv_2607_21798
end PhaseDiagram
end
section
open Real Matrix MFHeisGibbs MeasureTheory ProbabilityTheory
namespace PhaseDiagram
end PhaseDiagram
end
section
open MeasureTheory ProbabilityTheory MFHeisGibbs
namespace PhaseDiagram
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMissionPort
open scoped InnerProductSpace ComplexConjugate
namespace PhaseDiagram
private theorem kms_left_mul {n : ℕ} (β : ℝ) (A X Y : Op n) (ha : Aᴴ=A) (hc : Commute (rhoPow β (1/2) n) A) :
    kmsInner β (A*X) Y = kmsInner β X (A*Y) := by
  simp only [kmsInner, conjTranspose_mul, ha, mul_assoc]
  rw [hc.symm.left_comm]
private theorem kms_right_mul {n : ℕ} (β : ℝ) (A X Y : Op n) (ha : Aᴴ=A) (hc : Commute (rhoPow β (1/2) n) A) :
    kmsInner β (X*A) Y = kmsInner β X (Y*A) := by
  simp only [kmsInner, conjTranspose_mul, ha, mul_assoc]
  rw [hc.left_comm, Matrix.trace_mul_comm A]
  simp only [mul_assoc]
private theorem hermitian_rate {n : ℕ} (k : ℝ → ℝ → ℂ) (hk : ∀ u v, star (k u v) = k v u) :
    (frequencyTransition k n 1)ᴴ = frequencyTransition k n 1 := by
  simp only [frequencyTransition, LinearMap.sum_apply, LinearMap.smul_apply, conjTranspose_sum,
    conjTranspose_smul, conjMap, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_mul,
    conjTranspose_conjTranspose, mul_one, hk]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
private theorem weighted_lindblad_balance {n : ℕ} (β : ℝ) (k : ℝ → ℝ → ℂ)
    (hr : ∀ u v, k (-u) (-v) = star (k u v) * (Real.exp (β*(u+v)/2):ℂ))
    (ha : ∀ u v, star (k u v) = k v u) (X Y : Op n) :
    kmsInner β X (lindbladOf (frequencyTransition k n) Y) = kmsInner β (lindbladOf (frequencyTransition k n) X) Y := by
  let T := frequencyTransition k n
  let D := T 1
  have ha' : Dᴴ=D := hermitian_rate k ha
  have hc : Commute (rhoPow β (1/2) n) D := by
    open scoped Matrix.Norms.L2Operator in
    have h := covariant_rate_commutes T ((frequency_transition_covariant k n) 1)
    exact ((h.smul_left _).exp_left).smul_left _
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  change inner ℂ X (T Y - (1/2:ℂ) • (D*Y + Y*D)) = inner ℂ (T X - (1/2:ℂ) • (D*X + X*D)) Y
  simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, inner_add_right, inner_add_left, map_div₀, map_one, map_ofNat]
  change kmsInner β X (T Y) - (1/2:ℂ) * (kmsInner β X (D*Y) + kmsInner β X (Y*D)) = _
  rw [frequency_gain_balance β k hr, ← kms_left_mul β D X Y ha' hc, ← kms_right_mul β D X Y ha' hc]
  rfl
private theorem coherent_reflect {f : ℝ → ℂ} (hf : KMSRel f) (β u v : ℝ) :
    star (f (β * -u)) * f (β * -v) = star (star (f (β*u))*f (β*v)) * (Real.exp (β*(u+v)/2):ℂ) := by
  have e (x : ℝ) : f (β * -x) = (Real.exp (β*x/2) : ℂ) * star (f (β*x)) := by
    simpa only [mul_neg, neg_neg, Complex.star_def] using hf.2 (-(β*x))
  rw [e, e, show β*(u+v)/2 = β*u/2 + β*v/2 by ring, Real.exp_add]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  ring
theorem coherent_KMS_symmetric {f : ℝ → ℂ} (hf : KMSRel f) (β : ℝ) (n : ℕ) (X Y : Op n) :
    kmsInner β X (LC β f n Y) = kmsInner β (LC β f n X) Y := by
  unfold LC
  rw [coherent_transition]
  exact weighted_lindblad_balance β _ (coherent_reflect hf β) (fun u v => by simp [mul_comm]) X Y
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMissionPort Finset
open scoped InnerProductSpace
namespace PhaseDiagram
private theorem sum_pair_sites {n : ℕ} (e : Fin n → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (e i + e j) = ((n : ℝ)-1) * ∑ i, e i := by
  classical
  have flip : (∑ i : Fin n, ∑ j ∈ Ioi i, e j) = ∑ j : Fin n, ∑ _i ∈ Iio j, e j := by
    simp_rw [show ∀ i : Fin n, Ioi i = univ.filter (i < ·) by intro i; ext; simp,
      show ∀ j : Fin n, Iio j = univ.filter (· < j) by intro j; ext; simp, Finset.sum_filter]
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib, flip,Finset.sum_const,Fin.card_Ioi,Fin.card_Iio,nsmul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul]
  congr 1
  have h : n-1-i.val+i.val+1=n := by have := i.isLt; omega
  have h' : ((n-1-i.val : ℕ):ℝ)+(i.val : ℝ)+1 = (n : ℝ) := by exact_mod_cast h
  linarith
private theorem mf_le_Nf {f : ℝ → ℂ} (hf : KMSRel f) {β : ℝ} (hb : 0 ≤ β) :
    mf β f ≤ Nf β f := by
  have h0 : (0:ℝ) ∈ Set.Icc (-β) β := ⟨by linarith,hb⟩
  have he : mf β f ≤ ‖fTilde f 0‖ :=
    csInf_le ⟨0, by rintro _ ⟨_,_,rfl⟩; positivity⟩ ⟨0,h0,rfl⟩
  have hu : ‖f 0‖ ≤ Nf β f :=
    le_csSup (isCompact_Icc.image hf.1.norm).bddAbove ⟨0,h0,rfl⟩
  exact (by simpa [fTilde] using he : mf β f ≤ ‖f 0‖).trans hu
private theorem kms_half_sq {n : ℕ} (β : ℝ) (Y : Op n) :
    kmsNormSq β ((1/2 : ℂ) • Y) = (1/4:ℝ) * kmsNormSq β Y := by
  simp only [kmsNormSq,kmsInner,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,star_div₀,star_one,star_ofNat]
  norm_num [Complex.mul_re]
  ring
private theorem pair_gap_coercive {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hb : 0 ≤ β)
    {f : ℝ → ℂ} (hf : KMSRel f) (hm : 0 < mf β f)
    (E : Fin n → Op n → ℝ)
    (hsum : ∀ X, ∑ i, E i X = dirichlet β (LC β f n) X)
    (hedge : ∀ (i j : Fin n), i < j → ∀ X : Op n,
      16 * mf β f ^ 4 * kmsNormSq β ((1/2 : ℂ) • (X - swapOp i j * X * swapOp i j)) ≤
        432 * Nf β f ^ 2 * (E i X + E j X)) :
    ∀ X ∈ hsPerp (Pn n), gammaF β f n * kmsNormSq β X ≤ dirichlet β (LC β f n) X := by
  intro X hx
  let Y (i j : Fin n) := X - swapOp i j * X * (swapOp i j)ᴴ
  have swap (i j : Fin n) : (swapOp i j)ᴴ = swapOp i j := by
    rw [swapOp, DaviesPort.SpinSymmetry.permU_adjoint,Equiv.swap_inv]
  have p (i j : Fin n) (hij : i < j) : 4 * mf β f ^ 4 * kmsNormSq β (Y i j) ≤
      432 * Nf β f ^ 2 * (E i X + E j X) := by
    have h := hedge i j hij X
    rw [kms_half_sq] at h
    dsimp only [Y]
    rw [swap]
    linarith
  have total := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    Finset.sum_le_sum (s := Ioi i) (fun j hj => p i j (mem_Ioi.mp hj)))
  simp only [← Finset.mul_sum] at total
  rw [sum_pair_sites (fun i => E i X),hsum] at total
  have hp := lemma_3 β hb n hn
  obtain ⟨_,_,ip,_,_,_,bound⟩ := hp
  have hIP := bound X hx
  rw [ip X] at hIP
  change (n:ℝ) * kmsNormSq β X ≤ (1/2 : ℝ)* ∑ i, ∑ j ∈ Ioi i, kmsNormSq β (Y i j) at hIP
  have scaled := mul_le_mul_of_nonneg_left hIP (show 0 ≤ 8 * mf β f ^ 4 by positivity)
  have hN := hm.trans_le (mf_le_Nf hf hb)
  have one : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have nn : 0 < (n:ℝ)-1 := sub_pos.mpr one
  have denom : 0 < ((n:ℝ)-1) * (54 * Nf β f^2) := by positivity
  unfold gammaF
  rw [show (n:ℝ)/((n:ℝ)-1)*(mf β f^4/(54*Nf β f^2))*kmsNormSq β X =
    ((n:ℝ)*mf β f^4*kmsNormSq β X)/(((n:ℝ)-1)*(54*Nf β f^2)) by simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring]
  apply (div_le_iff₀ denom).mpr
  linarith
private theorem swap_complement_nonempty {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (hb : 0 ≤ β) :
    ∃ X ∈ hsPerp (Pn n), X ≠ 0 := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i < j := by exact (by decide : 0 < 1)
  let w : Fin n → Bool := fun k => decide (k=i)
  let v : Fin n → Bool := fun k => w (Equiv.swap i j k)
  have hv : v ≠ w := by
    intro h
    have hh := congrFun h i
    simp [v,w,Ne.symm hij.ne] at hh
  let D := Matrix.single w w (1:ℂ)
  have hD : D ∉ Pn n := by
    intro h
    have e := congrFun₂ (h i j hij) w v
    change (Matrix.single w w (1 : ℂ) * swapOp i j) w v = (swapOp i j * Matrix.single w w (1 : ℂ)) w v at e
    have hs : swapOp i j w v = 1 := by simp [swapOp,permU,v,Equiv.swap_inv]
    simp only [Matrix.single_mul_apply_same,Matrix.mul_single_apply_of_ne _ _ _ _ _ hv,
      hs,one_mul] at e
    exact one_ne_zero e
  obtain ⟨symm,ker,_,orth,_,_,_⟩ := lemma_3 β hb n hn
  refine ⟨LIP n D,(orth _).mp ?_,fun hz => hD ((ker _).mp hz)⟩
  intro Y hY
  rw [symm,(ker Y).mpr hY]
  simp [kmsInner]
theorem pair_gap_assembly (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (hb : 0 ≤ β) (hm : 0 < mf β f)
    (n : ℕ) (hn : 2 ≤ n) (E : Fin n → Op n → ℝ) (K : Fin n → Fin n → Op n → ℝ)
    (hsum : ∀ X, ∑ i, E i X = dirichlet β (LC β f n) X)
    (hl : ∀ (i j : Fin n), i ≠ j → ∀ X : Op n,
      16 * mf β f ^ 4 * kmsNormSq β ((1/2 : ℂ) • (X - swapOp i j * X * swapOp i j)) ≤ K i j X)
    (hu : ∀ (i j : Fin n), i ≠ j → ∀ X, K i j X ≤ 432 * Nf β f ^ 2 * (E i X + E j X))
    (symm : ∀ X Y : Op n, kmsInner β X (LC β f n Y) = kmsInner β (LC β f n X) Y) :
    (∀ X ∈ hsPerp (Pn n), gammaF β f n * kmsNormSq β X ≤ dirichlet β (LC β f n) X) ∧
    mf β f ^ 4 / (54 * Nf β f ^ 2) ≤ gammaF β f n ∧
    gammaF β f n ≤ sectorGap β (LC β f n) (hsPerp (Pn n)) ∧
    (∀ (l : ℂ) (X : Op n), X ∈ hsPerp (Pn n) → X ≠ 0 → -(LC β f n X) = l • X →
      l.im = 0 ∧ gammaF β f n ≤ l.re) := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have bound := pair_gap_coercive hn hb hf hm E hsum (fun i j hij X => (hl i j hij.ne X).trans (hu i j hij.ne X))
  have variance (X : Op n) (hx : X ∈ hsPerp (Pn n)) : gibbsVar β X = kmsNormSq β X := by
    have h := ((lemma_3 β hb n hn).2.2.2.1 X).mpr hx 1 (by intro i j _; simp)
    rw [kmsInner_one] at h
    simp [gibbsVar,h]
  refine ⟨bound, ?_, ?_, ?_⟩
  · have nn : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have h : 1 ≤ (n:ℝ)/((n:ℝ)-1) := (one_le_div₀ (by linarith)).mpr (by linarith)
    exact le_mul_of_one_le_left (by positivity) h
  · apply le_csInf
    · obtain ⟨X,hx,hnz⟩ := swap_complement_nonempty hn β hb
      exact ⟨_, X,hx,variance X hx ▸ (re_inner_self_pos (𝕜 := ℂ)).mpr hnz,rfl⟩
    · rintro r ⟨X,hx,hv,rfl⟩
      apply (le_div_iff₀ hv).mpr
      rw [variance X hx]
      exact bound X hx
  · intro l X hx hnz he
    have hpos : 0 < ‖X‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hnz)
    have hs : (-(LC β f n)).IsSymmetric := by
      intro A B
      simp only [LinearMap.neg_apply,inner_neg_left,inner_neg_right]
      exact congrArg Neg.neg (symm A B).symm
    have hr := hs X X
    simp only [LinearMap.neg_apply,he,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K] at hr
    have hi := congrArg Complex.im hr
    simp [← Complex.ofReal_pow,Complex.mul_im] at hi
    have hi0 : l.im * ‖X‖^2 = 0 := by linarith
    have h := bound X hx
    change _ * (inner ℂ X X).re ≤ (inner ℂ X (-(LC β f n X))).re at h
    rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K] at h
    simp [← Complex.ofReal_pow,Complex.mul_re] at h
    exact ⟨(mul_eq_zero.mp hi0).resolve_right hpos.ne',le_of_mul_le_mul_right h hpos⟩
theorem phase_theorem_two (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (hβ : 0 ≤ β) (hm : 0 < mf β f)
    (n : ℕ) (hn : 2 ≤ n) :
    (∀ X ∈ hsPerp (Pn n), gammaF β f n * kmsNormSq β X ≤ dirichlet β (LC β f n) X) ∧
    mf β f ^ 4 / (54 * Nf β f ^ 2) ≤ gammaF β f n ∧
    gammaF β f n ≤ sectorGap β (LC β f n) (hsPerp (Pn n)) ∧
    (∀ (l : ℂ) (X : Op n), X ∈ hsPerp (Pn n) → X ≠ 0 → -(LC β f n X) = l • X →
      l.im = 0 ∧ gammaF β f n ≤ l.re) := by
  let N : ℕ+ := ⟨n,by omega⟩
  obtain ⟨hpos,_,hmass,hhot⟩ := lemma_1 f hf n hn
  apply pair_gap_assembly f hf β hβ hm n hn (pairSiteEnergy β f)
    (fun i j X => kmsNormSq β (comm (pairEnergy β f i j) X))
  · intro X
    exact sum_pairSiteEnergy hβ f X (hhot _) (fun h => hpos _ h _)
  · intro i j h X
    exact pair_commutator_lower h β hβ hf X
  · intro i j _ X
    exact pair_commutator_upper N β hβ hf i j X (hmass β)
  · exact coherent_KMS_symmetric hf β n
end PhaseDiagram
end
open MFHeisGibbs
theorem solution (f : ℝ → ℂ) (hf : KMSRel f) (β : ℝ) (hβ : 0 ≤ β) (hm : 0 < mf β f)
    (n : ℕ) (hn : 2 ≤ n) :
    (∀ X ∈ hsPerp (Pn n), gammaF β f n * kmsNormSq β X ≤ dirichlet β (LC β f n) X) ∧
    mf β f ^ 4 / (54 * Nf β f ^ 2) ≤ gammaF β f n ∧
    gammaF β f n ≤ sectorGap β (LC β f n) (hsPerp (Pn n)) ∧
    (∀ (l : ℂ) (X : Op n), X ∈ hsPerp (Pn n) → X ≠ 0 → -(LC β f n X) = l • X →
      l.im = 0 ∧ gammaF β f n ≤ l.re) := PhaseDiagram.phase_theorem_two f hf β hβ hm n hn

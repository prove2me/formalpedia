-- Prove2me | solution 1 for MFHeisGibbs.zero_temperature_unique_stationary_state
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:31:26.764386+00:00
-- url     : https://prove2.me/submissions/cded04e2-29ee-4cfa-bdce-9c9563df3fb5

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Mathlib
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
noncomputable section
set_option maxHeartbeats 2400000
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
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.SpinSymmetry DaviesPort.TwirlCovariance
namespace PhaseDiagram
variable {n : ℕ}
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
theorem davies_transition (h : ℝ → ℝ) : transD h n = frequencyTransition (fun ν μ => if μ = ν then (h ν : ℂ) else 0) n := by
  classical
  simp only [transD, frequencyTransition, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro ν hν
  rw [Finset.sum_eq_single ν]
  · simp [sandwich]
  · intro μ _ hμ; simp [hμ]
  · exact fun h => (h hν).elim
end PhaseDiagram
end
section
namespace MFHeisGibbs
open Matrix DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry DaviesMissionPort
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
theorem fixed_pair_rate_commutes (n : ℕ) (u v : ℝ) :
    Commute (Hn n) (∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v) := by
  let T := pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 u) (fun j : Fin n × Fin 3 => sig j.1 j.2 v)
  have h := covariant_rate_commutes T fun π X => fixed_pair_gain_covariant (1 : Matrix.specialUnitaryGroup Bool ℂ) π u v X
  simpa [T, pairedGain, Fintype.sum_prod_type] using h
end PhaseDiagram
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
namespace Papers.arxiv_2607_21798
section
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
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))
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
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X
end Papers.arxiv_2607_21798
end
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
private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ
private def sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace
private theorem sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]
private theorem sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]
private theorem sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    sandwichTrace R (X * B) Y = (t : ℂ) * sandwichTrace R X (Y * Bᴴ) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]
private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)
private theorem rate_factor {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (-β * ω / 2) = rate β ω := by
  unfold evenRate rate
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hω))]
    congr 1
    ring
  · rw [abs_of_nonpos hω, ← Real.exp_add,
      min_eq_left (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hω))]
    convert Real.exp_zero using 2; ring
private theorem rate_factor_reverse {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (β * ω / 2) = rate β (-ω) := by
  simpa [evenRate] using rate_factor hβ (-ω)
private def forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ
private theorem trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * sandwichTrace R X (forwardTerm B Y) +
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm B Y) := by
  rw [sandwichTrace_sub_left, sandwichTrace_left _ _ _ _ _ hl,
    sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold forwardTerm reverseTerm sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl
private theorem trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R X (forwardTerm B Y) + sandwichTrace R X (reverseTerm Bᴴ Y) =
      -2 * sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : forwardTerm B Y + reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [forwardTerm, reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
variable {ι a : Type*} [Fintype ι] [Fintype a]
private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]
private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, trace_forward_add_reverse]
  simp only [sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring
variable [DecidableEq d]
theorem gibbsKMS_davies_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (Real.exp (-β * |ω| / 2) : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold sandwichTrace
  ring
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
theorem daviesEnergy_eq (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re =
      (1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k,
        let B := bohrComponent H hH ω (J k)
        Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re := by
  have h := congrArg Complex.re (gibbsKMS_davies_divergence H hH J q hJ hβ X X)
  change _ = ((1 / 2 : ℂ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k, _).re at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, bohrComponent] using h
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]
theorem commute_bohrComponent_of_zero_energy (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0)
    {ω : ℝ} (hω : ω ∈ bohrFrequencies H hH) (k : a) : Commute (bohrComponent H hH ω (J k)) X := by
  let C (ν : ℝ) (u : a) := bohrComponent H hH ν (J u) * X - X * bohrComponent H hH ν (J u)
  let w (ν : ℝ) (u : a) := Real.exp (-β * |ν| / 2) * (gibbsKMS H β (C ν u) (C ν u)).re
  have hw (ν : ℝ) (u : a) : 0 ≤ w ν u :=
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _)
  rw [daviesEnergy_eq H hH J q hJ hβ] at hX
  change 1 / 2 * ∑ ν ∈ bohrFrequencies H hH, ∑ u, w ν u = 0 at hX
  have hsum := (mul_eq_zero.mp hX).resolve_left (by norm_num)
  have hν := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ν _ ↦ Finset.sum_nonneg (fun u _ ↦ hw ν u))).mp hsum ω hω
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ hw ω u)).mp hν k (Finset.mem_univ _)
  have hC := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((gibbsKMS_self_re_eq_zero_iff hH β (C ω k)).mp hC)
theorem commute_jump_of_davies_eq_zero (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : hamiltonianDavies H hH J β X = 0) (k : a) : Commute (J k) X := by
  have hz : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0 := by
    simp [hX, gibbsKMS]
  rw [← sum_bohrComponent H hH (J k)]
  exact Commute.sum_left _ _ _ (fun ω hω ↦ commute_bohrComponent_of_zero_energy
    H hH J q hJ hβ X hz hω k)
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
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
theorem pauli_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (w : ℝ) :
    Hn n * sig i a w - sig i a w * Hn n = w • sig i a w := by
  rw [sig, mission_bohr_component]
  exact hamiltonian_commutator_bohrComponent ..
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
theorem pair_rate_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (u v : ℝ) :
    let R := (sig i a u)ᴴ * sig i a v
    Hn n * R - R * Hn n = (-u+v) • R :=
  AtFrequency.mul (AtFrequency.adj (show AtFrequency u (sig i a u) from pauli_frequency i a u))
    (show AtFrequency v (sig i a v) from pauli_frequency i a v)
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem offdiagonal_rate_zero {n : ℕ} {u v : ℝ} (huv : u ≠ v) :
    ∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v = 0 := by
  let R := ∑ i : Fin n, ∑ a : Fin 3, (sig i a u)ᴴ * sig i a v
  have freq : Hn n * R - R * Hn n = (-u+v) • R := by
    simp only [R, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp_rw [pair_rate_frequency]
  have e := (fixed_pair_rate_commutes n u v).eq
  change Hn n * R = R * Hn n at e
  rw [e, sub_self] at freq
  exact (smul_eq_zero.mp freq.symm).resolve_left (by intro h; apply huv; linarith)
theorem sig_reflect {n : ℕ} (i : Fin n) (a : Fin 3) (u : ℝ) :
    sig i a (-u) = (sig i a u)ᴴ := by
  simp only [sig, mission_bohr_component, bohrComponent]
  have h := sectorComponent_adjoint (fun μ : energyLevels (Hn n) (Hn_isHermitian n) => (μ : ℝ))
    (fun μ => PaperLib.Matrix.eigenspaceProj (Hn n) μ.val)
    (fun μ => PaperLib.Matrix.isHermitian_eigenspaceProj (Hn n) μ.val) (pauliAt i a) u
  rw [(pauliAt_isHermitian i a).eq] at h
  exact h.symm
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
theorem hsAdjoint_trace {n : ℕ} (L : Module.End ℂ (Op n)) (A B : Op n) :
    (Aᴴ * hsAdjoint L B).trace = ((L A)ᴴ * B).trace := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have entry (i j : Fin n → Bool) (z : ℂ) :
      ((Matrix.single i j z)ᴴ * hsAdjoint L B).trace = ((L (Matrix.single i j z))ᴴ * B).trace := by
    simp only [single i j z, map_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
    simp [Matrix.trace_single_mul, hsAdjoint]
  rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, entry]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
noncomputable def totalRate (n : ℕ) (u v : ℝ) : Op n :=
  ∑ j : Fin n × Fin 3, (sig j.1 j.2 u)ᴴ * sig j.1 j.2 v
private theorem summed_gain_energy (u v : ℝ) :
    pairedGain (fun j : Fin n × Fin 3 => sig j.1 j.2 u)
        (fun j => sig j.1 j.2 v) (Hn n) =
      totalRate n u v * Hn n + (v : ℂ) • totalRate n u v := by
  simp only [pairedGain,totalRate,Finset.sum_mul,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h := eq_add_of_sub_eq (pauli_frequency j.1 j.2 v)
  calc
    _ = (sig j.1 j.2 u)ᴴ * (Hn n * sig j.1 j.2 v) := mul_assoc ..
    _ = _ := by rw [h,mul_add,Matrix.mul_smul,← mul_assoc,add_comm]; rfl
private theorem totalRate_commutes (n : ℕ) (u v : ℝ) : Commute (Hn n) (totalRate n u v) := by
  simpa only [totalRate, Fintype.sum_prod_type] using fixed_pair_rate_commutes n u v
private theorem totalRate_offdiag {u v : ℝ} (hne : u ≠ v) : totalRate n u v = 0 := by
  simpa only [totalRate, Fintype.sum_prod_type] using offdiagonal_rate_zero (n:=n) hne
theorem frequency_energy_drift (n : ℕ) (k : ℝ → ℝ → ℂ) :
    lindbladOf (frequencyTransition k n) (Hn n) =
      ∑ u ∈ bohr n, (k u u * (u : ℂ)) • totalRate n u u := by
  classical
  let T := frequencyTransition k n
  have one : T 1 = ∑ u ∈ bohr n, ∑ v ∈ bohr n, k u v • totalRate n u v := by
    simp only [T,frequency_apply,pairedGain,totalRate,mul_one]
  have hc : Hn n * T 1 = T 1 * Hn n := by
    rw [one]
    simp only [Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
      (totalRate_commutes n _ _).eq]
  have gain : T (Hn n) = T 1 * Hn n + ∑ u ∈ bohr n, (k u u * (u:ℂ)) • totalRate n u u := by
    rw [one]
    simp only [T,frequency_apply,summed_gain_energy,smul_add,smul_smul,
      Finset.sum_add_distrib,Finset.sum_mul,Matrix.smul_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_eq_single_of_mem u hu]
    intro v _ hv
    rw [totalRate_offdiag (Ne.symm hv),smul_zero]
  change T (Hn n) - (1/2:ℂ) • (T 1 * Hn n + Hn n * T 1) = _
  rw [hc,← two_smul ℂ,smul_smul,show (1/2:ℂ)*2 = 1 by norm_num,one_smul,gain]
  abel
noncomputable def loweringLoss (n : ℕ) : Op n :=
  ∑ u ∈ (bohr n).filter (· < 0), ((-u : ℝ) : ℂ) • totalRate n u u
theorem cold_energy_drift (n : ℕ) (c₀ cm b : ℝ) :
    LCinf c₀ cm n (Hn n) = -(cm^2 : ℂ) • loweringLoss n ∧
    LDinf c₀ cm n (Hn n) = -(cm^2 : ℂ) • loweringLoss n ∧
    LFinf cm b n (Hn n) = -(cm^2 : ℂ) • loweringLoss n := by
  classical
  unfold LCinf LDinf LFinf
  rw [coherent_transition,davies_transition,davies_transition]
  simp only [frequency_energy_drift,loweringLoss,Finset.smul_sum,
    Finset.sum_filter]
  refine ⟨Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_,Finset.sum_congr rfl ?_⟩ <;>
    intro u _ <;> rcases lt_trichotomy u 0 with h | rfl | h
  all_goals first
    | simp [fInf,h,h.not_gt,h.ne',pow_two,mul_assoc]
    | simp [fInf,h,h.ne,pow_two,mul_assoc]
    | simp [fInf]
  all_goals rw [← Complex.coe_smul u, smul_smul, mul_assoc]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram
variable {n : ℕ}
private theorem loss_gram (B : Op n) :
    (loweringLoss n * (B * Bᴴ)).trace =
      ∑ u ∈ (bohr n).filter (· < 0), ((-u : ℝ):ℂ) *
        ∑ j : Fin n × Fin 3,
            (((sig j.1 j.2 u * B)ᴴ * (sig j.1 j.2 u * B))).trace := by
  simp only [loweringLoss,totalRate, Finset.sum_mul, Matrix.smul_mul,trace_sum, trace_smul,
    smul_eq_mul]
  apply Finset.sum_congr rfl; intro u _
  apply congrArg (((-u : ℝ):ℂ) * ·)
  apply Finset.sum_congr rfl; intro j _
  rw [← mul_assoc _ B, trace_mul_cycle _ B Bᴴ,conjTranspose_mul]
  simp only [mul_assoc]
theorem lowering_jump_zero_of_loss_zero {η : Op n} (hη : η.PosSemidef)
    (hz : (loweringLoss n * η).trace = 0) {u : ℝ} (hu : u ∈ bohr n) (hu0 : u < 0)
    (i : Fin n) (a : Fin 3) : sig i a u * η = 0 := by
  classical
  obtain ⟨B,e⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hη.nonneg
  change η = B * Bᴴ at e
  rw [e,loss_gram] at hz
  let g (v : ℝ) (j : Fin n × Fin 3) := ((sig j.1 j.2 v * B)ᴴ * (sig j.1 j.2 v * B)).trace
  have ng (v : ℝ) (j : Fin n × Fin 3) : 0 ≤ g v j :=
    (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have nv (v : ℝ) (hv : v ∈ (bohr n).filter (· < 0)) :
      0 ≤ ((-v : ℝ):ℂ) * ∑ j, g v j :=
    mul_nonneg (Complex.zero_le_real.mpr (neg_nonneg.mpr (Finset.mem_filter.mp hv).2.le))
      (Finset.sum_nonneg fun j _ => ng v j)
  have z := (Finset.sum_eq_zero_iff_of_nonneg nv).mp hz u (Finset.mem_filter.mpr ⟨hu,hu0⟩)
  have z' : ∑ j, g u j = 0 :=
    (mul_eq_zero.mp z).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hu0.ne))
  have z'' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ng u j).mp z' (i,a) (Finset.mem_univ _)
  have zero : sig i a u * B = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp z''
  rw [e,← mul_assoc,zero,zero_mul]
theorem lowering_jump_zero_of_stationary {L : Module.End ℂ (Op n)} {cm : ℝ}
    (hcm : cm ≠ 0) (hL : L (Hn n) = -(cm^2 : ℂ) • loweringLoss n)
    {η : Op n} (hη : η.PosSemidef) (hs : hsAdjoint L η = 0)
    {u : ℝ} (hu : u ∈ bohr n) (hu0 : u < 0) (i : Fin n) (a : Fin 3) : sig i a u * η = 0 := by
  have herm : (loweringLoss n).IsHermitian := by
    unfold loweringLoss totalRate
    change _ᴴ = _
    simp only [conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,
      conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  have y := hsAdjoint_trace L (Hn n) η
  rw [hs,mul_zero,trace_zero,hL,conjTranspose_smul,herm.eq,Matrix.smul_mul,
    trace_smul,smul_eq_mul] at y
  apply lowering_jump_zero_of_loss_zero hη _ hu hu0 i a
  exact (mul_eq_zero.mp y.symm).resolve_left (star_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hcm))))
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
end PhaseDiagram
end
section
namespace DaviesMissionPort
open scoped InnerProductSpace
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
end DaviesMissionPort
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
theorem IsDaviesGap.unique {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g h : ℝ} (hg : IsDaviesGap L g) (hh : IsDaviesGap L h) : g = h :=
  IsLeast.unique hg hh
end Papers.arxiv_2607_21798
end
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
theorem spinSectorDimension_eq (k j : ℕ) :
    (spinSectorDimension k j : ℝ) =
      ((j : ℝ) + 1) ^ 2 / ((k : ℝ) + j + 1) * (2 * k + j).choose k := by
  have h : (spinSectorDimension k j : ℝ) * (k + j + 1 : ℝ) =
      ((j : ℝ) + 1) ^ 2 * (2 * k + j).choose k := by
    exact_mod_cast spinSectorDimension_mul k j
  have hpos : (0 : ℝ) < k + j + 1 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  exact h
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
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
theorem spinBits_apply {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    spinBits σ i = finTwoEquiv (σ i) := by rfl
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
theorem sum_spinProjectors (n : ℕ) : ∑ j ∈ doubledSpins n, spinProjector n j = 1 := by
  apply ext_spinSectors
  intro k v hv
  rw [map_sum, LinearMap.sum_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  simp_rw [spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [hk]
  · simp [zero_in_missing_sector hk hv]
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
end Papers.arxiv_2607_21798
end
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
noncomputable def spinAcceptance (β ω : ℝ) := min 1 (Real.exp (-β * ω))
noncomputable def spinUpProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) + 3) / (j + 1) * k / 2
noncomputable def spinDownProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) - 1) / (j + 1) * (k + j + 1) / 2
noncomputable def spinGibbsWeight (n : ℕ+) (β : ℝ) (k : SpinLevel n) : ℝ :=
  spinSectorDimension k (twiceSectorSpin n k) *
    Real.exp (-β * workingEnergy n ((twiceSectorSpin n k : ℝ) / 2))
noncomputable def spinJumpRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let proposal := if u.val = v.val + 1 then spinUpProposal u j
    else if v.val = u.val + 1 then spinDownProposal u j else 0
  proposal * spinAcceptance β
    (workingEnergy n ((twiceSectorSpin n v : ℝ) / 2) - workingEnergy n ((j : ℝ) / 2))
noncomputable def spinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β v u - if v = u then ∑ w, spinJumpRate n β w u else 0
theorem spinRate_column_sum (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    ∑ v, spinRate n β v u = 0 := by
  simp [spinRate, Finset.sum_sub_distrib]
theorem spinProposal_balance (k j : ℕ) :
    (spinSectorDimension (k + 1) j : ℝ) * spinUpProposal (k + 1) j =
      (spinSectorDimension k (j + 2) : ℝ) * spinDownProposal k (j + 2) := by
  let n := 2 * (k + 1) + j
  have hn : 2 * k + (j + 2) = n := by dsimp [n]; omega
  have hk : n - k = k + j + 2 := by dsimp [n]; omega
  have h := Nat.choose_succ_right_eq n k
  rw [hk] at h
  have hr : (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (k + j + 2) := by
    exact_mod_cast h
  rw [spinSectorDimension_eq, spinSectorDimension_eq, hn]
  change _ * (n.choose (k + 1) : ℝ) * _ = _
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc : (0 : ℝ) < k + j + 2 := by positivity
  calc
    _ = ((j : ℝ) + 1) * (j + 3) / 2 * ((n.choose (k + 1) : ℝ) * (k + 1) / (k + j + 2)) := by
      field_simp
      ring
    _ = _ := by
      rw [hr]
      field_simp
      ring
private theorem boltzmann_acceptance (β a b : ℝ) :
    Real.exp (-β * a) * spinAcceptance β (b - a) =
      Real.exp (-β * b) * spinAcceptance β (a - b) := by
  simp only [spinAcceptance, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  rw [show -β * a + -β * (b - a) = -β * b by ring,
    show -β * b + -β * (a - b) = -β * a by ring, min_comm]
private theorem spinJumpRate_balance_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    spinGibbsWeight n β u * spinJumpRate n β v u =
      spinGibbsWeight n β v * spinJumpRate n β u v := by
  have hv : v.val ≠ u.val + 1 := by omega
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  let a := workingEnergy n ((twiceSectorSpin n u : ℝ) / 2)
  let b := workingEnergy n ((twiceSectorSpin n v : ℝ) / 2)
  simp only [spinGibbsWeight, spinJumpRate, if_pos hu, if_neg hv]
  have hp : (spinSectorDimension u (twiceSectorSpin n u) : ℝ) *
      spinUpProposal u (twiceSectorSpin n u) =
      (spinSectorDimension v (twiceSectorSpin n v) : ℝ) *
        spinDownProposal v (twiceSectorSpin n v) :=
    by rw [hj, hu]; exact spinProposal_balance _ _
  change _ * Real.exp (-β * a) * (_ * spinAcceptance β (b - a)) =
    _ * Real.exp (-β * b) * (_ * spinAcceptance β (a - b))
  simpa only [mul_mul_mul_comm] using congrArg₂ (· * ·) hp (boltzmann_acceptance β a b)
theorem spinRate_detailed_balance (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinGibbsWeight n β u * spinRate n β v u = spinGibbsWeight n β v * spinRate n β u v := by
  by_cases heq : v = u
  · subst v; rfl
  simp only [spinRate, if_neg heq, if_neg (Ne.symm heq), sub_zero]
  by_cases hup : u.val = v.val + 1
  · exact spinJumpRate_balance_up n β v u hup
  by_cases hdown : v.val = u.val + 1
  · exact (spinJumpRate_balance_up n β u v hdown).symm
  simp [spinJumpRate, hup, hdown]
theorem workingEnergy_spin_step (n : ℕ+) (j : ℕ) :
    workingEnergy n (((j : ℝ) + 2) / 2) - workingEnergy n (j / 2) = -(j + 2) / (n : ℕ) := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  rw [workingEnergy_def, workingEnergy_def]
  field_simp
  ring
theorem spinJumpRate_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hu : u.val = v.val + 1) :
    spinJumpRate n β v u = spinUpProposal u (twiceSectorSpin n u) *
      spinAcceptance β (-((twiceSectorSpin n u : ℝ) + 2) / (n : ℕ)) := by
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  simp only [spinJumpRate, if_pos hu, hj, Nat.cast_add, Nat.cast_ofNat,
    workingEnergy_spin_step]
theorem spinJumpRate_down (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hv : v.val = u.val + 1) :
    spinJumpRate n β v u = spinDownProposal u (twiceSectorSpin n u) *
      spinAcceptance β ((twiceSectorSpin n u : ℝ) / (n : ℕ)) := by
  have hu : u.val ≠ v.val + 1 := by omega
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
  simp only [spinJumpRate, if_neg hu, if_pos hv, hj, Nat.cast_add, Nat.cast_ofNat]
  congr 2
  linear_combination -(workingEnergy_spin_step n (twiceSectorSpin n v))
theorem spinGibbsWeight_pos (n : ℕ+) (β : ℝ) (u : SpinLevel n) : 0 < spinGibbsWeight n β u :=
  mul_pos (Nat.cast_pos.mpr (spinSectorDimension_pos _ _)) (Real.exp_pos _)
noncomputable def spinProbability (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  spinGibbsWeight n β u / ∑ w, spinGibbsWeight n β w
theorem spinProbability_sum (n : ℕ+) (β : ℝ) : ∑ u, spinProbability n β u = 1 := by
  have hz : 0 < ∑ u, spinGibbsWeight n β u :=
    Finset.sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) Finset.univ_nonempty
  simp only [spinProbability, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hz.ne']
theorem spinJumpRate_nonneg (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : 0 ≤ spinJumpRate n β v u := by
  have hacc (ω : ℝ) : 0 ≤ spinAcceptance β ω := le_min zero_le_one (Real.exp_pos _).le
  apply mul_nonneg _ (hacc _)
  split_ifs with hup hdown
  · unfold spinUpProposal
    positivity
  · have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hj : 1 ≤ twiceSectorSpin n u := by omega
    have hj' : (1 : ℝ) ≤ twiceSectorSpin n u := by exact_mod_cast hj
    unfold spinDownProposal
    have := sub_nonneg.mpr hj'
    positivity
  · exact le_rfl
theorem spinRate_down_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (v u : SpinLevel n)
    (hv : v.val = u.val + 1) :
    (n : ℕ) * Real.exp (-β) / 12 ≤ spinRate n β v u := by
  have hne : v ≠ u := by intro he; subst v; omega
  rw [spinRate, if_neg hne, sub_zero, spinJumpRate_down n β v u hv]
  let j := twiceSectorSpin n u
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hjNat : 2 ≤ j := by dsimp [j]; omega
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast hjNat
  have hnr : 2 * (u.val : ℝ) + j = (n : ℕ) := by exact_mod_cast h₁
  have hnp : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : (j : ℝ) / (n : ℕ) ≤ 1 :=
    (div_le_one hnp).mpr (by linarith [show (0 : ℝ) ≤ u.val by positivity])
  have hacc : Real.exp (-β) ≤ spinAcceptance β (j / (n : ℕ)) := by
    apply le_min (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_le_exp.mpr _)
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hq)]
  have hfrac : (1/3 : ℝ) ≤ ((j : ℝ) - 1) / (j + 1) := by
    rw [le_div_iff₀ (show (0 : ℝ) < j + 1 by positivity)]
    linarith
  have hprop : (n : ℕ) / 12 ≤ spinDownProposal u j := by
    unfold spinDownProposal
    calc
      ((n : ℕ) : ℝ) / 12 ≤ (1 / 3) * (u.val + (j : ℝ) + 1) / 2 := by linarith
      _ ≤ _ := by gcongr
  calc
    _ = (((n : ℕ) : ℝ) / 12) * Real.exp (-β) := by ring
    _ ≤ _ := mul_le_mul hprop hacc (Real.exp_pos _).le
      (le_trans (by positivity : (0 : ℝ) ≤ (n : ℕ) / 12) hprop)
theorem spinJumpRate_eq_zero_of_nonadjacent (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (h₁ : u.val ≠ v.val + 1) (h₂ : v.val ≠ u.val + 1) :
    spinJumpRate n β v u = 0 := by simp [spinJumpRate, h₁, h₂]
theorem spinJumpRate_le_size (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinJumpRate n β v u ≤ (n : ℝ) := by
  let j := twiceSectorSpin n u
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hcount : (2 : ℝ) * u.val + j = n := by exact_mod_cast twiceSectorSpin_add n u
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hk : (0 : ℝ) ≤ u.val := by positivity
  have hacc (ω : ℝ) : spinAcceptance β ω ≤ 1 := min_le_left ..
  by_cases h₁ : u.val = v.val + 1
  · rw [spinJumpRate_up n β v u h₁]
    have hprop : spinUpProposal u j ≤ n := by
      have hq : ((j : ℝ) + 3) / (j + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      unfold spinUpProposal
      linarith only [mul_le_mul_of_nonneg_right hq hk, hcount, hj, hk]
    exact (mul_le_of_le_one_right (by unfold spinUpProposal; positivity) (hacc _)).trans hprop
  by_cases h₂ : v.val = u.val + 1
  · rw [spinJumpRate_down n β v u h₂]
    have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hjp : 1 ≤ j := by dsimp [j]; omega
    have hpos : (0 : ℝ) ≤ j - 1 := sub_nonneg.mpr (by exact_mod_cast hjp)
    have hprop : spinDownProposal u j ≤ n := by
      have hq : ((j : ℝ) - 1) / (j + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      unfold spinDownProposal
      linarith only [mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ u.val + j + 1),
        hcount, hk, hn]
    exact (mul_le_of_le_one_right (by unfold spinDownProposal; positivity) (hacc _)).trans hprop
  rw [spinJumpRate_eq_zero_of_nonadjacent n β v u h₁ h₂]
  positivity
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
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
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
        PaperLib.Matrix.spectral_projectors_orthogonal H hne, mul_zero]
    · rfl
  split_ifs with hw
  · subst ω
    calc
      _ = ∑ ν ∈ bohrFrequencies H hH, bohrComponent H hH ν A := by
        symm
        exact Finset.sum_eq_single 0 (fun i _ hi ↦ hn hi) (fun h ↦ (h (zero_mem_bohr H hH)).elim)
      _ = A := sum_bohrComponent H hH A
  · exact hn hw
end Papers.arxiv_2607_21798
end
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
private theorem adjoint_lindblad (T : Module.End ℂ (Op n)) (η : Op n) :
    hsAdjoint (lindbladOf T) η = hsAdjoint T η - (1/2:ℂ) • ((T 1)ᴴ * η + η * (T 1)ᴴ) := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have h := hsAdjoint_trace (lindbladOf T) Xᴴ η
  have t := hsAdjoint_trace T Xᴴ η
  simp only [conjTranspose_conjTranspose] at h t
  rw [h,mul_sub,Matrix.mul_smul,trace_sub,trace_smul,t,smul_eq_mul]
  simp only [lindbladOf,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,conjTranspose_sub,conjTranspose_add,
    conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,sub_mul,trace_sub,
    Matrix.smul_mul,trace_smul,smul_eq_mul,star_div₀,star_one,star_ofNat,add_mul,mul_add,trace_add]
  rw [trace_mul_cycle _ X η]
  simp only [mul_assoc]
  rw [← trace_mul_cycle' η (T 1)ᴴ X]
private theorem adjoint_frequency (n : ℕ) (k : ℝ → ℝ → ℂ) (η : Op n) :
    hsAdjoint (frequencyTransition k n) η =
      ∑ u ∈ bohr n, ∑ v ∈ bohr n, star (k u v) •
        ∑ j : Fin n × Fin 3, sig j.1 j.2 u * η * (sig j.1 j.2 v)ᴴ := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have z := hsAdjoint_trace (frequencyTransition k n) Xᴴ η
  simp only [conjTranspose_conjTranspose] at z
  rw [z,frequency_apply]
  simp only [pairedGain,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro j _
  apply congrArg (star (k u v) * ·)
  rw [mul_assoc (sig j.1 j.2 v)ᴴ,trace_mul_comm (sig j.1 j.2 v)ᴴ]
  simp only [mul_assoc]
private theorem cold_zero_mem (n : ℕ) : 0 ∈ bohr n := by
  let H := Hn_isHermitian n
  let e := H.eigenvalues (fun _ => false)
  have he : e ∈ specFinset H := Finset.mem_image.mpr ⟨_, Finset.mem_univ _,rfl⟩
  exact Finset.mem_image.mpr ⟨(e,e),Finset.mem_product.mpr ⟨he,he⟩,sub_self _⟩
private theorem supported_sum {V : Type*} [AddCommMonoid V] (n : ℕ) (F : ℝ → ℝ → V)
    (h : ∀ u ∈ bohr n, ∀ v ∈ bohr n, (u ≠ 0 ∨ v ≠ 0) → F u v = 0) :
    ∑ u ∈ bohr n, ∑ v ∈ bohr n, F u v = F 0 0 := by
  rw [Finset.sum_eq_single_of_mem 0 (cold_zero_mem n)]
  · exact Finset.sum_eq_single_of_mem 0 (cold_zero_mem n) fun v hv hne => h _ (cold_zero_mem n) _ hv (Or.inr hne)
  · intro u hu hne
    exact Finset.sum_eq_zero fun v hv => h _ hu _ hv (Or.inl hne)
private theorem ssig (j : Fin n × Fin 3) : (sig j.1 j.2 0)ᴴ = sig j.1 j.2 0 := by
  simpa using (sig_reflect j.1 j.2 0).symm
theorem cold_adjoint_on_dark (n : ℕ) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, (0 < u ∨ 0 < v) → k u v = 0)
    (η : Op n) (herm : η.IsHermitian)
    (hlow : ∀ u ∈ bohr n, u < 0 → ∀ i a, sig i a u * η = 0) :
    hsAdjoint (lindbladOf (frequencyTransition k n)) η = star (k 0 0) •
      (∑ j : Fin n × Fin 3, (DaviesMFHeis.dissipator (sig j.1 j.2 0)) η) := by
  classical
  let T := frequencyTransition k n
  have left (u : ℝ) (hu : u ∈ bohr n) (hneg : u < 0) (i : Fin n) (a : Fin 3) :
      η * (sig i a u)ᴴ = 0 := by
    simpa only [conjTranspose_mul,herm.eq,conjTranspose_zero] using congrArg Matrix.conjTranspose (hlow u hu hneg i a)
  have gain : hsAdjoint T η = star (k 0 0) •
      ∑ j : Fin n × Fin 3, sig j.1 j.2 0 * η * (sig j.1 j.2 0)ᴴ := by
    dsimp only [T]
    rw [adjoint_frequency]
    apply supported_sum
    intro u hu v hv hne
    by_cases high : 0 < u ∨ 0 < v
    · rw [hk _ _ high,star_zero,zero_smul]
    · rw [Finset.sum_eq_zero,smul_zero]
      intro j _
      rcases hne with hn | hn
      · rw [hlow u hu (lt_of_le_of_ne (le_of_not_gt (fun x => high (Or.inl x))) hn) j.1 j.2,zero_mul]
      · rw [mul_assoc,left v hv (lt_of_le_of_ne (le_of_not_gt (fun x => high (Or.inr x))) hn) j.1 j.2,mul_zero]
  have diag1 : T 1 = ∑ u ∈ bohr n, k u u • totalRate n u u := by
    simp only [T,frequency_apply,pairedGain,totalRate,mul_one]
    apply Finset.sum_congr rfl; intro u hu
    rw [Finset.sum_eq_single_of_mem u hu]
    intro v _ hv
    rw [Fintype.sum_prod_type,offdiagonal_rate_zero (Ne.symm hv),smul_zero]
  have right : (T 1)ᴴ * η = star (k 0 0) • (totalRate n 0 0 * η) := by
    rw [diag1]
    simp only [conjTranspose_sum,conjTranspose_smul,totalRate,conjTranspose_mul,conjTranspose_conjTranspose,
      Finset.sum_mul,Matrix.smul_mul]
    rw [Finset.sum_eq_single_of_mem 0 (cold_zero_mem n)]
    intro u hu hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · rw [Finset.sum_eq_zero,smul_zero]
      intro j _
      rw [mul_assoc,hlow u hu hn j.1 j.2,mul_zero]
    · rw [hk _ _ (Or.inl hn),star_zero,zero_smul]
  have adjright : η * (T 1)ᴴ = star (k 0 0) • (η * totalRate n 0 0) := by
    rw [diag1]
    simp only [conjTranspose_sum,conjTranspose_smul,totalRate,conjTranspose_mul,conjTranspose_conjTranspose,
      Finset.mul_sum,Matrix.mul_smul]
    rw [Finset.sum_eq_single_of_mem 0 (cold_zero_mem n)]
    intro u hu hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · rw [Finset.sum_eq_zero,smul_zero]
      intro j _
      rw [← mul_assoc,left u hu hn j.1 j.2,zero_mul]
    · rw [hk _ _ (Or.inl hn),star_zero,zero_smul]
  change hsAdjoint (lindbladOf T) η = _
  rw [adjoint_lindblad,gain,right,adjright,← smul_add,smul_comm (1/2:ℂ),← smul_sub]
  apply congrArg (star (k 0 0) • ·)
  simp only [totalRate,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.smul_sum,← Finset.sum_sub_distrib,DaviesMFHeis.dissipator,
    LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ssig j,mul_assoc]
private theorem zero_mode_commutes_of_zero_dissipator (η : Op n)
    (hz : ∑ j : Fin n × Fin 3, (DaviesMFHeis.dissipator (sig j.1 j.2 0)) η = 0) (i : Fin n) (a : Fin 3) :
    Commute (sig i a 0) η := by
  classical
  let J := fun j : Fin n × Fin 3 => sig j.1 j.2 0
  have hJ (j : Fin n × Fin 3) : J ((Equiv.refl _) j) = (J j)ᴴ := (ssig j).symm
  have hc (j : Fin n × Fin 3) : Commute (Hn n) (J j) := by
    have h := pauli_frequency j.1 j.2 0
    change Hn n * sig j.1 j.2 0 = sig j.1 j.2 0 * Hn n
    simpa only [zero_smul,sub_eq_zero] using h
  have hd : Papers.arxiv_2607_21798.hamiltonianDavies (Hn n) (Hn_isHermitian n) J 0 η = 0 := by
    change (∑ w ∈ Papers.arxiv_2607_21798.bohrFrequencies (Hn n) (Hn_isHermitian n),
      (min 1 (Real.exp (-0 * w))) • ∑ j : Fin n × Fin 3,
        let B := Papers.arxiv_2607_21798.bohrComponent (Hn n) (Hn_isHermitian n) w (J j)
        Bᴴ * η * B - (1 / 2 : ℂ) • (Bᴴ * B * η + η * (Bᴴ * B))) = 0
    rw [Finset.sum_eq_single_of_mem 0 (Papers.arxiv_2607_21798.zero_mem_bohr _ _)]
    · simpa only [Papers.arxiv_2607_21798.commuting_bohr_eq _ _ _ (hc _) _,if_pos rfl,if_true,
        neg_zero,zero_mul,Real.exp_zero,min_self,one_smul,J,DaviesMFHeis.dissipator,LinearMap.sub_apply,
        LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply,mul_assoc] using hz
    · intro w _ hw
      simp [Papers.arxiv_2607_21798.commuting_bohr_eq _ _ _ (hc _) _,hw]
  exact Papers.arxiv_2607_21798.commute_jump_of_davies_eq_zero _ _ J (Equiv.refl _) hJ (by norm_num) η hd (i,a)
private theorem sum_zero_mode (n : ℕ) (a : Fin 3) :
    ∑ i : Fin n, sig i a 0 = (2:ℂ) • Stot n a := by
  classical
  let h := fun w : ℝ => if w=0 then (1:ℂ) else 0
  have e := sum_filtered n a h
  have filtered (i : Fin n) : sigFilter h i a = sig i a 0 := by
    change (∑ w ∈ bohr n, h w • sig i a w) = sig i a 0
    rw [Finset.sum_eq_single_of_mem 0 (cold_zero_mem n)]
    · simp [h,sig]
    · intro w _ hw; simp [h,hw]
  simpa only [filtered,h,if_pos rfl,mul_one] using e
theorem collective_commutes_of_dark_stationary (n : ℕ) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, (0 < u ∨ 0 < v) → k u v = 0) (hzero : k 0 0 ≠ 0)
    (η : Op n) (herm : η.IsHermitian)
    (hlow : ∀ u ∈ bohr n, u < 0 → ∀ i a, sig i a u * η = 0)
    (hs : hsAdjoint (lindbladOf (frequencyTransition k n)) η = 0) (a : Fin 3) :
    Commute (Stot n a) η := by
  rw [cold_adjoint_on_dark n k hk η herm hlow] at hs
  have hz := (smul_eq_zero.mp hs).resolve_left (star_ne_zero.mpr hzero)
  have z := (Commute.sum_left Finset.univ (fun i : Fin n => sig i a 0) η
    (fun i _ => zero_mode_commutes_of_zero_dissipator η hz i a)).eq
  rw [sum_zero_mode,Matrix.smul_mul,Matrix.mul_smul] at z
  exact (smul_right_injective (Op n) (by norm_num : (2:ℂ) ≠ 0)) z
end PhaseDiagram
#print axioms PhaseDiagram.collective_commutes_of_dark_stationary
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
theorem Stot_eq_collectiveSpin (n : ℕ) (a : Fin 3) :
    MFHeisGibbs.Stot n a = collectiveSpin n a := by
  simp [MFHeisGibbs.Stot, collectiveSpin, siteSpin, Finset.smul_sum, pauliAt_eq_sitePauli]
theorem Hn_eq_workingHamiltonian (n : ℕ+) :
    MFHeisGibbs.Hn n = workingHamiltonian n := by
  simp [MFHeisGibbs.Hn, workingHamiltonian_def, totalSpinSquared, Stot_eq_collectiveSpin, pow_two]
end HeisenbergPort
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
namespace PhaseDiagram
open MFHeisGibbs Papers.arxiv_2607_21798
private theorem energies (n : ℕ+) :
    Set.range (Hn_isHermitian n).eigenvalues = Set.range (spinLevelEnergy n) := by
  rw [← (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues,
    HeisenbergPort.Hn_eq_workingHamiltonian, ← energyLevels_eq_spectrum _ (hamiltonians_isHermitian n).2]
  ext μ
  exact working_energy_mem_iff n μ
theorem ground_energy (n : ℕ+) : groundEnergy n = spinLevelEnergy n 0 := by
  change sInf (Set.range _) = _
  rw [energies]
  apply IsLeast.csInf_eq
  refine ⟨Set.mem_range_self 0, ?_⟩
  rintro _ ⟨u,rfl⟩
  unfold spinLevelEnergy workingEnergy
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply neg_le_neg
  have h : twiceSectorSpin n u ≤ twiceSectorSpin n 0 := by simp [twiceSectorSpin]
  have hh : (twiceSectorSpin n u : ℝ) / 2 ≤ (twiceSectorSpin n 0 : ℝ) / 2 := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  exact mul_le_mul hh (by linarith only [hh]) (by positivity) (by positivity)
theorem ground_projection_trace {n : ℕ} (hn : 0 < n) :
    Matrix.trace (groundProj n) = (n : ℂ) + 1 := by
  let p : ℕ+ := ⟨n, hn⟩
  change Matrix.trace (specProj (Hn_isHermitian p) (groundEnergy p)) = _
  rw [ground_energy, HeisenbergPort.specProj_cfc, HeisenbergPort.Hn_eq_workingHamiltonian]
  change Matrix.trace (PaperLib.Matrix.eigenspaceProj (workingHamiltonian p) (spinLevelEnergy p 0)) = _
  rw [workingHamiltonian_eigenspaceProj_level, trace_spinProjector_level]
  simp [spinSectorDimension, twiceSectorSpin, spinMultiplicity, p]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
private theorem physical_projection (e : ℝ) : specProj (Hn_isHermitian n) e = PaperLib.Matrix.eigenspaceProj (Hn n) e := by
  rw [HeisenbergPort.specProj_cfc]
  rfl
theorem ground_projection_hermitian (n : ℕ) : (groundProj n).IsHermitian := by
  rw [groundProj, physical_projection]
  exact PaperLib.Matrix.isHermitian_eigenspaceProj _ _
theorem rhoInf_state (hn : 0 < n) : IsState (rhoInf n) := by
  have hP : (groundProj n).PosSemidef := by
    rw [groundProj, physical_projection]
    have h := Matrix.posSemidef_conjTranspose_mul_self (PaperLib.Matrix.eigenspaceProj (Hn n) (groundEnergy n))
    simpa only [PaperLib.Matrix.eigenspaceProj_conjTranspose, PaperLib.Matrix.eigenspaceProj_mul_self] using h
  rw [IsState,rhoInf,ground_projection_trace hn]
  refine ⟨hP.smul ?_,?_⟩
  · have e : (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [e, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  · rw [trace_smul, ground_projection_trace hn, smul_eq_mul, inv_mul_cancel₀]
    exact_mod_cast (by omega : n+1 ≠ 0)
private theorem bottom_le (E : ℝ) (hE : E ∈ specFinset (Hn_isHermitian n)) : groundEnergy n ≤ E := by
  apply csInf_le ((Set.finite_range _).bddBelow)
  simpa [specFinset] using hE
theorem negative_frequency_ground {w : ℝ} (hw : w < 0) (A : Op n) :
    bohrComp (Hn_isHermitian n) A w * groundProj n = 0 := by
  classical
  simp only [bohrComp, Finset.sum_mul, groundProj]
  apply Finset.sum_eq_zero
  intro e' he'
  apply Finset.sum_eq_zero
  intro e he
  split_ifs with h
  · have hne : e ≠ groundEnergy n := by
      intro eq
      have ge := bottom_le e' he'
      linarith
    rw [mul_assoc, physical_projection, physical_projection, physical_projection,
      PaperLib.Matrix.spectral_projectors_orthogonal _ hne, mul_zero]
  · exact zero_mul _
theorem zero_frequency_ground (i : Fin n) (a : Fin 3) : Commute (sig i a 0) (groundProj n) := by
  have eq := pauli_frequency i a 0
  simp only [zero_smul, sub_eq_zero] at eq
  have h : Commute (sig i a 0) (Hn n) := eq.symm
  rw [groundProj,physical_projection]
  exact (PaperLib.Matrix.commute_eigenspaceProj_of_commute h.symm _).symm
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
noncomputable def siteTwirl {n : ℕ} (i : Fin n) : BitObs[n] →ₗ[ℂ] BitObs[n] where
  toFun x := ∑ a, siteSpin a i * x * siteSpin a i
  map_add' x y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
noncomputable def spinTwirl (n : ℕ) : BitObs[n] →ₗ[ℂ] BitObs[n] := ∑ i, siteTwirl i
theorem spinTwirl_apply (n : ℕ) (x : BitObs[n]) :
    spinTwirl n x = ∑ i, ∑ a, (siteSpin a i)ᴴ * x * siteSpin a i := by
  simp [spinTwirl, siteTwirl, (siteSpin_isHermitian _ _).eq]
private theorem siteTwirl_one {n : ℕ} (i : Fin n) : siteTwirl i 1 = (3 / 4 : ℂ) • 1 := by
  simpa [siteTwirl, pow_two] using site_casimir i
theorem spinTwirl_one (n : ℕ) : spinTwirl n 1 = (3 * n / 4 : ℂ) • 1 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem siteSpin_anticomm {n : ℕ} (i : Fin n) {a b : Fin 3} (hab : a ≠ b) :
    siteSpin a i * siteSpin b i = -(siteSpin b i * siteSpin a i) := by
  have h : b = a + 1 ∨ a = b + 1 := by
    fin_cases a <;> fin_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact (hab rfl).elim
  rcases h with rfl | rfl
  · rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  · rw [siteSpin_mul_anticyclic, siteSpin_mul_cyclic]
    module
private theorem siteTwirl_local {n : ℕ} (i : Fin n) (a : Fin 3) :
    siteTwirl i (siteSpin a i) = (-1 / 4 : ℂ) • siteSpin a i := by
  have h (b : Fin 3) : siteSpin b i * siteSpin a i * siteSpin b i =
      (if b = a then (1 / 4 : ℂ) else -1 / 4) • siteSpin a i := by
    have hb : siteSpin b i * siteSpin b i = (1 / 4 : ℂ) • 1 := by
      simpa only [sq] using siteSpin_sq b i
    by_cases hba : b = a
    · subst a
      rw [hb, Matrix.smul_mul, one_mul, if_pos rfl]
    · rw [siteSpin_anticomm i hba, neg_mul, mul_assoc, hb, Matrix.mul_smul, mul_one,
        if_neg hba]
      module
  change ∑ b : Fin 3, siteSpin b i * siteSpin a i * siteSpin b i = _
  simp_rw [h]
  rw [← Finset.sum_smul]
  congr 1
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
private theorem siteTwirl_pull_left {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i (x * y) = x * siteTwirl i y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    x * ∑ a : Fin 3, siteSpin a i * y * siteSpin a i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc (siteSpin a i) x y, (h a).eq, mul_assoc x, mul_assoc x]
private theorem siteTwirl_pull_right {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) y) : siteTwirl i (x * y) = siteTwirl i x * y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    (∑ a : Fin 3, siteSpin a i * x * siteSpin a i) * y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_assoc, (h a).eq]
private noncomputable def otherSpin {n : ℕ} (i : Fin n) (a : Fin 3) : BitObs[n] :=
  ∑ j ∈ Finset.univ.erase i, siteSpin a j
private noncomputable def otherCasimir {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a ^ 2
private noncomputable def siteCoupling {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a * siteSpin a i
private theorem site_other_commute {n : ℕ} (i : Fin n) (a b : Fin 3) :
    Commute (siteSpin a i) (otherSpin i b) :=
  Commute.sum_right _ _ _ fun _ hj ↦ siteSpin_commute_of_ne a b (Finset.ne_of_mem_erase hj).symm
private theorem site_otherCasimir_commute {n : ℕ} (i : Fin n) (a : Fin 3) :
    Commute (siteSpin a i) (otherCasimir i) :=
  Commute.sum_right _ _ _ fun b _ ↦ (site_other_commute i a b).pow_right 2
private theorem other_add_site {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a + siteSpin a i = collectiveSpin n a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)
private theorem casimir_split {n : ℕ} (i : Fin n) :
    totalSpinSquared n = otherCasimir i + (3 / 4 : ℂ) • 1 + (2 : ℂ) • siteCoupling i := by
  have h (a : Fin 3) : collectiveSpin n a ^ 2 =
      otherSpin i a ^ 2 + siteSpin a i ^ 2 + (2 : ℂ) • (otherSpin i a * siteSpin a i) := by
    rw [← other_add_site i a, pow_two, add_mul, mul_add, mul_add, (site_other_commute i a a).eq]
    simp only [sq, two_smul]
    abel
  unfold totalSpinSquared
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, site_casimir i]
  rfl
private theorem sum_siteCoupling (n : ℕ) :
    ∑ i : Fin n, siteCoupling i = totalSpinSquared n - (3 * n / 4 : ℂ) • 1 := by
  have h (i : Fin n) (a : Fin 3) : otherSpin i a * siteSpin a i =
      collectiveSpin n a * siteSpin a i - (1 / 4 : ℂ) • 1 := by
    rw [← other_add_site i a, add_mul, ← sq, siteSpin_sq, add_sub_cancel_right]
  unfold siteCoupling
  rw [Finset.sum_comm]
  have hcoll (a : Fin 3) : ∑ j, siteSpin (n := n) a j = collectiveSpin n a := rfl
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hcoll, ← sq]
  change totalSpinSquared n - _ = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem siteTwirl_coupling {n : ℕ} (i : Fin n) :
    siteTwirl i (siteCoupling i) = (-1 / 4 : ℂ) • siteCoupling i := by
  unfold siteCoupling
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [siteTwirl_pull_left i _ _ (fun b ↦ site_other_commute i b a), siteTwirl_local,
      Matrix.mul_smul]
private theorem siteTwirl_other {n : ℕ} (i : Fin n) (x : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i x = (3 / 4 : ℂ) • x := by
  calc
    _ = siteTwirl i (x * 1) := by rw [mul_one]
    _ = x * siteTwirl i 1 := siteTwirl_pull_left i _ _ h
    _ = _ := by rw [siteTwirl_one, Matrix.mul_smul, mul_one]
private theorem siteTwirl_casimir {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n) =
      (3 / 4 : ℂ) • totalSpinSquared n - (2 : ℂ) • siteCoupling i := by
  rw [casimir_split i]
  simp only [map_add, map_smul, siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i),
    siteTwirl_one, siteTwirl_coupling]
  module
theorem spinTwirl_casimir (n : ℕ) :
    spinTwirl n (totalSpinSquared n) =
      (3 * n / 2 : ℂ) • 1 + (3 * n / 4 - 2 : ℂ) • totalSpinSquared n := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem otherSpin_commutator {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a * otherSpin i (a + 1) - otherSpin i (a + 1) * otherSpin i a =
      Complex.I • otherSpin i (a + 2) := by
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
      simp only [otherSpin, s, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ siteSpin (a + 1) k * siteSpin a j)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ s, Complex.I • siteSpin (a + 2) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [h, Finset.sum_ite_eq', hj, ite_true]
    _ = _ := (Finset.smul_sum ..).symm
private theorem coupling_square {n : ℕ} (i : Fin n) :
    siteCoupling i ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • siteCoupling i := by
  let r := otherSpin i
  let s := fun a ↦ siteSpin a i
  let p := fun a b ↦ (r a * s a) * (r b * s b)
  have h (a b : Fin 3) : p a b = (r a * r b) * (s a * s b) := by
    change (r a * s a) * (r b * s b) = _
    rw [mul_assoc, ← mul_assoc (s a) (r b) _, (site_other_commute i a b).eq]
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
        change (Complex.I / 2) • ((otherSpin i a * otherSpin i (a + 1) -
          otherSpin i (a + 1) * otherSpin i a) * _) = _
        rw [otherSpin_commutator, Matrix.smul_mul, smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
  have hsum : ∑ a, ∑ b, p a b =
      ∑ a, p a a + ∑ a, (p a (a + 1) + p (a + 1) a) := by
    simp only [Fin.sum_univ_three]
    change p 0 0 + p 0 1 + p 0 2 + (p 1 0 + p 1 1 + p 1 2) + (p 2 0 + p 2 1 + p 2 2) =
      p 0 0 + p 1 1 + p 2 2 + ((p 0 1 + p 1 0) + (p 1 2 + p 2 1) + (p 2 0 + p 0 2))
    abel
  have hcyc : ∑ a : Fin 3, r (a + 2) * s (a + 2) = siteCoupling i := by
    simp only [siteCoupling, Fin.sum_univ_three]
    change r 2 * s 2 + r 0 * s 0 + r 1 * s 1 = r 0 * s 0 + r 1 * s 1 + r 2 * s 2
    abel
  calc
    _ = ∑ a, ∑ b, p a b := by rw [siteCoupling, sq, Fintype.sum_mul_sum]
    _ = _ := by
      rw [hsum]
      simp_rw [hdiag, hcross, ← Finset.smul_sum, hcyc]
      change (1 / 4 : ℂ) • otherCasimir i + _ = _
      module
theorem exists_siteComplementCasimir {n : ℕ} (i : Fin n) :
    ∃ Q : BitObs[n], (∀ a, Commute (siteSpin a i) Q) ∧ Commute (totalSpinSquared n) Q ∧
      Q ^ 2 = (2 : ℂ) • (totalSpinSquared n * Q) + (1 / 2 : ℂ) • Q - totalSpinSquared n ^ 2 +
        (1 / 2 : ℂ) • totalSpinSquared n + (3 / 16 : ℂ) • 1 := by
  let K := siteCoupling i
  let Q := otherCasimir i
  have hk : K * K = (1 / 4 : ℂ) • Q - (1 / 2 : ℂ) • K := by
    simpa only [sq] using coupling_square i
  have hq : Q = (4 : ℂ) • (K * K) + (2 : ℂ) • K := by rw [hk]; module
  have hc : Commute K Q := by
    rw [hq]
    exact (((Commute.refl K).mul_right (Commute.refl K)).smul_right _).add_right
      ((Commute.refl K).smul_right _)
  refine ⟨Q, site_otherCasimir_commute i, ?_, ?_⟩
  · rw [casimir_split i]
    exact ((Commute.refl Q).add_left ((Commute.one_left _).smul_left _)).add_left (hc.smul_left _)
  · rw [casimir_split i]
    change Q ^ 2 = (2 : ℂ) • ((Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) * Q) +
      (1 / 2 : ℂ) • Q - (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) ^ 2 +
      (1 / 2 : ℂ) • (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) + (3 / 16 : ℂ) • 1
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, hk]
    module
private theorem siteTwirl_casimir_sq {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n ^ 2) = (3 / 4 : ℂ) • totalSpinSquared n ^ 2 -
      (2 : ℂ) • (totalSpinSquared n * siteCoupling i + siteCoupling i * totalSpinSquared n) +
      (2 : ℂ) • totalSpinSquared n - (3 / 2 : ℂ) • 1 - (6 : ℂ) • siteCoupling i := by
  let A := otherCasimir i + (3 / 4 : ℂ) • (1 : BitObs[n])
  let K := siteCoupling i
  have hc : totalSpinSquared n = A + (2 : ℂ) • K := casimir_split i
  have ha (a : Fin 3) : Commute (siteSpin a i) A :=
    (site_otherCasimir_commute i a).add_right ((Commute.one_right _).smul_right _)
  have hs : totalSpinSquared n ^ 2 = A ^ 2 + (2 : ℂ) • (A * K + K * A) + (4 : ℂ) • K ^ 2 := by
    rw [hc]
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hk : K ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := coupling_square i
  have hkk : K * K = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := by simpa only [sq] using hk
  rw [hs, hc]
  simp only [map_add, map_smul, siteTwirl_other i (A ^ 2) (fun a ↦ (ha a).pow_right 2),
    siteTwirl_pull_left i A K ha, siteTwirl_pull_right i K A ha, hk, map_sub,
    siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i)]
  simp only [K, siteTwirl_coupling] at *
  simp only [A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hkk]
  module
theorem spinTwirl_casimir_sq (n : ℕ) : spinTwirl n (totalSpinSquared n ^ 2) =
    (3 * n : ℂ) • 1 + (5 * n - 6 : ℂ) • totalSpinSquared n +
      (3 * n / 4 - 4 : ℂ) • totalSpinSquared n ^ 2 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, ← sq]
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
theorem Pi_mul_Pi_of_ne {n : ℕ} {s t : ℝ}
    (hst : s * (s + 1) ≠ t * (t + 1)) : Pi n s * Pi n t = 0 := by
  rw [spinProj_eq_cfc, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _), ← cfc_zero ℝ (S2tot n)]
  apply cfc_congr
  intro x hx
  by_cases he : x = s * (s + 1) <;> simp [he, hst]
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
private theorem quadratic_selection {n : ℕ} {Q Y R : BitObs[n]} {s t : ℂ}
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
private theorem local_selection_polynomial {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ) :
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
  apply quadratic_selection (Q := Q) (Y := P * S) _ hrl
  calc
    _ = (P * Q ^ 2) * S := by rw [mul_assoc, (hS.pow_right 2).eq, ← mul_assoc]
    _ = _ := by rw [hl]; simp only [sub_mul, Matrix.smul_mul, mul_assoc, hS.eq]
theorem siteSpin_block_eq_zero_of_nonadjacent {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * siteSpin a i * spinProjector n k = 0 := by
  have h := local_selection_polynomial i a j k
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
theorem spinProjector_mul_twirl_eq_zero_of_nonadjacent (n j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * spinTwirl n (spinProjector n k) = 0 := by
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.mul_sum, ← mul_assoc,
    siteSpin_block_eq_zero_of_nonadjacent _ _ j k h₀ hup hdown, zero_mul, Finset.sum_const_zero]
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
namespace DaviesPort.Radial
open DaviesPort.Twirl DaviesMFHeis MFHeisGibbs Sl2StarRep Papers.arxiv_2607_21798
local notation "BitObs[" n "]" => Op n
def doubledSpins (n : ℕ+) := Finset.univ.image (twiceSectorSpin n)
theorem doubled_mem (n : ℕ+) (u : SpinLevel n) : twiceSectorSpin n u ∈ doubledSpins n :=
  Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
theorem sum_spinProjectors (n : ℕ+) : ∑ j ∈ doubledSpins n, DaviesPort.Twirl.spinProjector n j = 1 := by
  rw [doubledSpins, Finset.sum_image]
  · exact Spin.sum_Pi_grid n
  · intro u _ v _ h
    have hu := twiceSectorSpin_add n u
    have hv := twiceSectorSpin_add n v
    exact Fin.ext (by omega)
private theorem spinProjector_casimir' (n j : ℕ) :
    DaviesPort.Twirl.spinProjector n j * DaviesPort.Twirl.totalSpinSquared n = casimirEigenvalue j • DaviesPort.Twirl.spinProjector n j := by
  rw [DaviesPort.Twirl.totalSpinSquared_eq, (spinProjector_commutes n j).eq]
  have h := casimir_mul_Pi n ((j : ℝ) / 2)
  rw [← Complex.coe_smul] at h
  simpa [DaviesPort.Twirl.spinProjector, casimirEigenvalue_def] using h
private theorem spinProjector_casimir_sq (n j : ℕ) :
    DaviesPort.Twirl.spinProjector n j * DaviesPort.Twirl.totalSpinSquared n ^ 2 = casimirEigenvalue j ^ 2 • DaviesPort.Twirl.spinProjector n j := by
  rw [sq, ← mul_assoc, spinProjector_casimir', Matrix.smul_mul, spinProjector_casimir',
    smul_smul, sq]
private theorem radial_interpolation (n : ℕ+) (j k : ℕ) (hk : k ∈ doubledSpins n) (x y : ℂ)
    (hz : ∀ m, m ∈ doubledSpins n → m ≠ k → (j = m ∨ j + 2 = m ∨ m + 2 = j) →
      casimirEigenvalue m = x ∨ casimirEigenvalue m = y) :
    ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
      (DaviesPort.Twirl.spinProjector n j * spinTwirl n (DaviesPort.Twirl.spinProjector n k)) =
    (3 * n + (5 * n - 6) * casimirEigenvalue j +
      (3 * n / 4 - 4) * casimirEigenvalue j ^ 2 -
      (x + y) * (3 * n / 2 + (3 * n / 4 - 2) * casimirEigenvalue j) +
      x * y * (3 * n / 4)) • DaviesPort.Twirl.spinProjector n j := by
  let F : BitObs[n] := DaviesPort.Twirl.totalSpinSquared n ^ 2 - (x + y) • DaviesPort.Twirl.totalSpinSquared n + (x * y) • 1
  have hf : F = ∑ m ∈ doubledSpins n,
      ((casimirEigenvalue m - x) * (casimirEigenvalue m - y)) • DaviesPort.Twirl.spinProjector n m := by
    calc
      F = (∑ m ∈ doubledSpins n, DaviesPort.Twirl.spinProjector n m) * F := by rw [sum_spinProjectors, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        simp only [F, mul_add, mul_sub, Matrix.mul_smul, mul_one,
          spinProjector_casimir', spinProjector_casimir_sq]
        module
  have hrow : DaviesPort.Twirl.spinProjector n j * spinTwirl n F =
      ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
        (DaviesPort.Twirl.spinProjector n j * spinTwirl n (DaviesPort.Twirl.spinProjector n k)) := by
    rw [hf, map_sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k hk, map_smul, Matrix.mul_smul]
    intro m hm hmk
    rw [map_smul, Matrix.mul_smul]
    by_cases h : j = m ∨ j + 2 = m ∨ m + 2 = j
    · rcases hz m hm hmk h with h | h <;> simp [h]
    · push Not at h
      rw [spinProjector_mul_twirl_eq_zero_of_nonadjacent n j m h.1 h.2.1 h.2.2, smul_zero]
  rw [← hrow]
  simp only [F, map_add, map_sub, map_smul, spinTwirl_one, spinTwirl_casimir,
    spinTwirl_casimir_sq, mul_add, mul_sub, Matrix.mul_smul, mul_one,
    spinProjector_casimir', spinProjector_casimir_sq]
  module
theorem spinProjector_mul_twirl_from_succ (n : ℕ+) (j : ℕ) (hk : j + 2 ∈ doubledSpins n) :
    DaviesPort.Twirl.spinProjector n j * spinTwirl n (DaviesPort.Twirl.spinProjector n (j + 2)) =
      (((j : ℂ) + 3) * (n - j) / (4 * (j + 1))) • DaviesPort.Twirl.spinProjector n j := by
  let x := ((j : ℂ) / 2 - 1) * (j / 2)
  let y := casimirEigenvalue j
  have h := radial_interpolation n j (j + 2) hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact (hm rfl).elim
    · left
      simp [x, casimirEigenvalue_def]
      ring)
  have hd : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 1 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue (j + 2) - x) * (casimirEigenvalue (j + 2) - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
theorem spinProjector_mul_twirl_from_pred (n : ℕ+) (j : ℕ) (hk : j ∈ doubledSpins n) :
    DaviesPort.Twirl.spinProjector n (j + 2) * spinTwirl n (DaviesPort.Twirl.spinProjector n j) =
      (((j : ℂ) + 1) * (n + j + 4) / (4 * (j + 3))) • DaviesPort.Twirl.spinProjector n (j + 2) := by
  let x := casimirEigenvalue (j + 2)
  let y := casimirEigenvalue (j + 2 + 2)
  have h := radial_interpolation n (j + 2) j hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega)
  have hd : ((j : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 3 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue j - x) * (casimirEigenvalue j - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
end DaviesPort.Radial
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
namespace DaviesPort.Radial
open DaviesPort.Twirl DaviesMFHeis MFHeisGibbs Papers.arxiv_2607_21798 Matrix
theorem spinLevel_twirl_offdiag (n : ℕ+) {u v : SpinLevel n} (hne : v ≠ u) :
    spinLevelProjector n u * spinTwirl n (spinLevelProjector n v) =
      (if u.val = v.val + 1 then spinUpProposal u (twiceSectorSpin n u)
       else if v.val = u.val + 1 then spinDownProposal u (twiceSectorSpin n u) else 0) •
        spinLevelProjector n u := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have hmem := doubled_mem n v
  have hsum : (n : ℕ) = 2 * u.val + twiceSectorSpin n u := hu.symm
  have hsum' : ((n : ℕ) : ℂ) = 2 * (u.val : ℂ) + (twiceSectorSpin n u : ℂ) := by
    exact_mod_cast hsum
  change DaviesPort.Twirl.spinProjector n (twiceSectorSpin n u) * spinTwirl n (DaviesPort.Twirl.spinProjector n (twiceSectorSpin n v)) =
    _ • DaviesPort.Twirl.spinProjector n (twiceSectorSpin n u)
  by_cases hup : u.val = v.val + 1
  · have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
    rw [if_pos hup, hj, spinProjector_mul_twirl_from_succ _ _ (hj ▸ hmem),
      ← Complex.coe_smul]
    congr 1
    simp only [spinUpProposal, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, hsum']
    field_simp
    ring
  rw [if_neg hup]
  by_cases hdown : v.val = u.val + 1
  · have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
    rw [if_pos hdown, hj, spinProjector_mul_twirl_from_pred _ _ hmem, ← Complex.coe_smul]
    congr 1
    simp only [spinDownProposal, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_natCast, hsum', hj]
    field_simp
    ring
  have hvu : v.val ≠ u.val := fun h ↦ hne (Fin.ext h)
  rw [if_neg hdown, zero_smul]
  apply spinProjector_mul_twirl_eq_zero_of_nonadjacent <;> omega
end DaviesPort.Radial
end
section
open Matrix MFHeisGibbs DaviesMFHeis
open Papers.arxiv_2607_21798 (SpinLevel spinUpProposal twiceSectorSpin projector_component sectorComponent)
open DaviesPort.Radial
open scoped ComplexOrder
namespace PhaseDiagram
private theorem physical_component_grid (n : ℕ+) (w : ℝ) (A : Op n) :
    bohrComp (Hn_isHermitian n) A w =
      sectorComponent (DaviesPort.Radial.spinLevelEnergy n) (spinLevelProjector n) A w := by
  rw [mission_bohr_component, Papers.arxiv_2607_21798.bohrComponent]
  symm
  apply Fintype.sum_equiv ((DaviesPort.Radial.spinLevelEnergyEquiv n).prodCongr (DaviesPort.Radial.spinLevelEnergyEquiv n))
  intro p
  change (if _ then _ else _) = (if DaviesPort.Radial.spinLevelEnergy n p.1 - DaviesPort.Radial.spinLevelEnergy n p.2 = w then
    PaperLib.Matrix.eigenspaceProj (Hn n) (energy n (DaviesPort.gridSpin n p.1)) * A *
    PaperLib.Matrix.eigenspaceProj (Hn n) (energy n (DaviesPort.gridSpin n p.2)) else _)
  simp only [Hn_eigenspaceProj]
private theorem block_of_jump (n : ℕ+) (u v : SpinLevel n) (A : Op n) :
    spinLevelProjector n v * bohrComp (Hn_isHermitian n) A (DaviesPort.Radial.spinLevelEnergy n v - DaviesPort.Radial.spinLevelEnergy n u) =
      spinLevelProjector n v * A * spinLevelProjector n u := by
  rw [physical_component_grid,projector_component _ _ (spinLevelProjector_mul n)]
  simp only [sub_right_inj,(DaviesPort.Radial.spinLevelEnergy_injective n).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
private theorem difference_mem (n : ℕ+) (u v : SpinLevel n) :
    DaviesPort.Radial.spinLevelEnergy n v - DaviesPort.Radial.spinLevelEnergy n u ∈ bohr n := by
  have same : Papers.arxiv_2607_21798.energyLevels (Hn n) (Hn_isHermitian n) = specFinset (Hn_isHermitian n) := by
    apply Finset.coe_injective
    rw [Papers.arxiv_2607_21798.energyLevels_eq_spectrum, (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  unfold bohr bohrFreqs
  apply Finset.mem_image.mpr
  refine ⟨(DaviesPort.Radial.spinLevelEnergy n v,DaviesPort.Radial.spinLevelEnergy n u),Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩ <;>
    rw [← same,energy_mem_iff] <;> exact ⟨_,rfl⟩
private theorem step_lower (n : ℕ+) (u v : SpinLevel n) (hu : u.val = v.val+1) :
    DaviesPort.Radial.spinLevelEnergy n v - DaviesPort.Radial.spinLevelEnergy n u < 0 := by
  have h : DaviesPort.gridSpin n v = DaviesPort.gridSpin n u + 1 := by
    rw [DaviesPort.gridSpin_eq,DaviesPort.gridSpin_eq]
    have eh : (u.val:ℝ) = v.val+1 := by exact_mod_cast hu
    linarith
  change -(DaviesPort.gridSpin n v * (DaviesPort.gridSpin n v + 1)) / (n : ℕ) -
    (-(DaviesPort.gridSpin n u * (DaviesPort.gridSpin n u + 1)) / (n : ℕ)) < 0
  rw [h,← sub_div]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hn : 0 ≤ DaviesPort.gridSpin n u := by unfold DaviesPort.gridSpin; positivity
  nlinarith
theorem excited_sector_zero_of_lowering (n : ℕ+) (η : Op n)
    (h : ∀ w ∈ bohr n, w < 0 → ∀ i a, sig i a w * η = 0)
    (u : SpinLevel n) (hu : u ≠ 0) : spinLevelProjector n u * η = 0 := by
  classical
  have hp : 0 < u.val := by
    by_contra! hk
    exact hu (Fin.ext (by simpa using hk))
  let v : SpinLevel n := ⟨u.val-1,lt_of_le_of_lt (Nat.sub_le _ _) u.isLt⟩
  have step : u.val = v.val + 1 := by dsimp [v]; omega
  have different : v ≠ u := by intro e; have := congrArg Fin.val e; omega
  have hz (i : Fin (n:ℕ)) (a : Fin 3) :
      spinLevelProjector n v * spinAt i a * spinLevelProjector n u * η = 0 := by
    have hx := congrArg (spinLevelProjector n v * ·)
      (h _ (difference_mem n u v) (step_lower n u v step) i a)
    rw [mul_zero,← mul_assoc] at hx
    change spinLevelProjector n v * bohrComp (Hn_isHermitian n) (pauliAt i a) _ * η = 0 at hx
    rw [block_of_jump,pauli_eq_twice,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul] at hx
    exact (smul_eq_zero.mp hx).resolve_left (by norm_num)
  have hzsum : DaviesPort.Twirl.spinTwirl n (spinLevelProjector n v) * spinLevelProjector n u * η = 0 := by
    rw [DaviesPort.Twirl.spinTwirl_apply]
    simp only [Finset.sum_mul]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro a _
    change (spinAt i a)ᴴ * _ * spinAt i a * _ * η = 0
    simpa only [mul_assoc,mul_zero] using (congrArg ((spinAt i a)ᴴ * ·) (hz i a))
  have e := congrArg (fun X : Op n => X * spinLevelProjector n u * η)
    (spinLevel_twirl_offdiag n different)
  rw [if_pos step,Matrix.smul_mul,spinLevelProjector_mul,if_pos rfl,Matrix.smul_mul] at e
  have zero : spinLevelProjector n u * (DaviesPort.Twirl.spinTwirl n (spinLevelProjector n v) * spinLevelProjector n u * η) = 0 := by rw [hzsum,mul_zero]
  simp only [← mul_assoc] at zero
  rw [zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (ne_of_gt (by unfold spinUpProposal; positivity))
private theorem ground_level_projector (n : ℕ+) :
    groundProj n = spinLevelProjector n 0 := by
  rw [groundProj,ground_energy,HeisenbergPort.specProj_cfc]
  exact Hn_eigenspaceProj n (DaviesPort.gridSpin n 0)
theorem cold_stationary_supported (n : ℕ+) (c₀ cm b : ℝ) (hcm : cm ≠ 0)
    (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n)
    (η : Op n) (hη : η.PosSemidef) (hs : hsAdjoint L η = 0) :
    groundProj n * η = η ∧ η * groundProj n = η := by
  have drift : L (Hn n) = -(cm^2 : ℂ) • loweringLoss n := by
    obtain ⟨hC,hD,hF⟩ := cold_energy_drift n c₀ cm b
    rcases hL with rfl | rfl | rfl <;> assumption
  have hlow : ∀ u ∈ bohr n, u < 0 → ∀ i a, sig i a u * η = 0 := fun u hu hneg i a => lowering_jump_zero_of_stationary hcm drift hη hs hu hneg i a
  have left : groundProj n * η = η := by
    have hs₁ : ∑ u : SpinLevel n, spinLevelProjector n u = 1 := DaviesPort.Spin.sum_Pi_grid n
    have eq := congrArg (· * η) hs₁
    rw [Finset.sum_mul,one_mul,Finset.sum_eq_single 0] at eq
    · simpa only [ground_level_projector] using eq
    · intro u _ h; exact excited_sector_zero_of_lowering n η hlow u h
    · simp
  exact ⟨left,by simpa only [conjTranspose_mul,hη.isHermitian.eq,(ground_projection_hermitian _).eq]
    using congrArg Matrix.conjTranspose left⟩
end PhaseDiagram
#print axioms PhaseDiagram.cold_stationary_supported
#print axioms PhaseDiagram.lowering_jump_zero_of_stationary
#print axioms PhaseDiagram.cold_energy_drift
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesPort.SpinSymmetry
open scoped ComplexOrder
namespace PhaseDiagram
variable {n : ℕ}
def swapDefect (i j : Fin n) : Op n := if i=j then 0 else 1 - swapOp i j
private theorem swap_defect_identity (i j : Fin n) :
    swapDefect i j = (1/2:ℂ) • (1:Op n) + (if i=j then 1 else 0) -
      (2:ℂ) • ∑ a, spinAt i a * spinAt j a := by
  by_cases eq : i=j
  · subst j
    simp only [swapDefect,Fin.sum_univ_three,← sq,DaviesMissionPort.localSpin_sq]
    change (0:Op n) = (1/2:ℂ) • 1 + 1 - (2:ℂ) • ((1/4:ℂ) • 1 + (1/4:ℂ) • 1 + (1/4:ℂ) • 1)
    module
  · rw [swapDefect,if_neg eq,if_neg eq,add_zero,pair_spin eq]
    module
theorem sum_swap_defect (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, swapDefect i j =
      (((n:ℂ)^2/2+n) • (1:Op n)) - (2:ℂ) • S2tot n := by
  have spinsum (a : Fin 3) : (∑ i : Fin n, spinAt i a) = Stot n a := by
    simp only [Stot,DaviesMissionPort.spinAt_eq_half,Finset.smul_sum]
  have pairs : S2tot n = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin 3, spinAt i a * spinAt j a := by
    simp only [S2tot,← spinsum,Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [swap_defect_identity,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_fin,
    ← Finset.smul_sum,← pairs]
  module
private theorem ground_casimir (n : ℕ+) :
    S2tot n * groundProj n = (((n:ℂ)/2)*((n:ℂ)/2+1)) • groundProj n := by
  have e : groundProj n = Radial.spinLevelProjector n 0 := by
    rw [groundProj,ground_energy,HeisenbergPort.specProj_cfc]
    exact Radial.Hn_eigenspaceProj n (gridSpin n 0)
  rw [e]
  change S2tot n * Pi n (gridSpin n 0) = _ • Pi n (gridSpin n 0)
  rw [casimir_mul_Pi,← Complex.coe_smul,gridSpin_eq]
  simp
theorem swap_fixes_ground (n : ℕ+) (i j : Fin (n:ℕ)) (hne : i ≠ j) :
    swapOp i j * groundProj n = groundProj n := by
  let P := groundProj n
  let D := fun i j : Fin (n:ℕ) => swapDefect i j
  have prod (i j : Fin (n:ℕ)) : (D i j)ᴴ * D i j = (2:ℂ) • D i j := by
    by_cases eq : i=j
    · simp [D,swapDefect,eq]
    · have hs : (swapOp i j)ᴴ = swapOp i j := by rw [swapOp,permU_adjoint,Equiv.swap_inv]
      have hu := Matrix.mem_unitaryGroup_iff.mp (permU_unitary (Equiv.swap i j))
      change swapOp i j * (swapOp i j)ᴴ = 1 at hu
      rw [hs] at hu
      simp only [D,swapDefect,if_neg eq,conjTranspose_sub,conjTranspose_one,hs]
      rw [sub_mul,one_mul,mul_sub,mul_one,hu,two_smul]; abel
  have z : (∑ i : Fin (n:ℕ), ∑ j : Fin (n:ℕ), D i j) * P = 0 := by
    rw [show (∑ i : Fin (n:ℕ), ∑ j : Fin (n:ℕ), D i j) = _ from sum_swap_defect (n:ℕ),
      sub_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,ground_casimir,smul_smul]
    module
  let g := fun i j : Fin (n:ℕ) => ((D i j * P)ᴴ * (D i j * P)).trace
  have nonneg (i j) : 0 ≤ g i j := (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have zero : ∑ i, ∑ j, g i j = 0 := by
    have each (i j) : (D i j * P)ᴴ * (D i j * P) = (2:ℂ) • (Pᴴ * (D i j * P)) := by
      rw [conjTranspose_mul,mul_assoc,← mul_assoc (D i j)ᴴ,prod,Matrix.smul_mul,Matrix.mul_smul]
    simp only [g,each,← trace_sum,← Finset.smul_sum,← Finset.mul_sum,← Finset.sum_mul,z,mul_zero,smul_zero,trace_zero]
  have zi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => nonneg i j))).mp zero i (Finset.mem_univ i)
  have zj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg i j)).mp zi j (Finset.mem_univ j)
  have zn := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp zj
  change (if i=j then 0 else 1-swapOp i j) * groundProj n = 0 at zn
  rw [if_neg hne,sub_mul,one_mul,sub_eq_zero] at zn
  exact zn.symm
end PhaseDiagram
#print axioms PhaseDiagram.swap_fixes_ground
end
section
section
section IntLatticeNormsAndDistances
namespace Combinatorics.Grid
def intL1Norm {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i).natAbs
lemma intL1Norm_def {d : ℕ} (x : Fin d → ℤ) :
    intL1Norm x = ∑ i : Fin d, (x i).natAbs := rfl
@[simp, grind =]
lemma intL1Norm_zero (d : ℕ) : intL1Norm (0 : Fin d → ℤ) = 0 := by simp [intL1Norm]
@[simp, grind =]
lemma intL1Norm_neg {d : ℕ} (x : Fin d → ℤ) : intL1Norm (-x) = intL1Norm x := by
  simp [intL1Norm]
lemma intL1Norm_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} :
    intL1Norm x = 0 ↔ x = 0 := by simp [intL1Norm, funext_iff]
lemma intL1Norm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    intL1Norm (x + y) ≤ intL1Norm x + intL1Norm y := by
  rw [intL1Norm_def, intL1Norm_def, intL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)
lemma natCast_intL1Norm {d : ℕ} (x : Fin d → ℤ) :
    (intL1Norm x : ℤ) = ∑ i : Fin d, |x i| := by
  let f : ℕ →+ ℤ := ⟨⟨fun n ↦ (n : ℤ), rfl⟩, fun _ _ ↦ rfl⟩
  exact (map_sum f (fun i : Fin d ↦ (x i).natAbs) Finset.univ).trans
    (by simp [f, Int.natCast_natAbs])
def intL1Dist {d : ℕ} (x y : Fin d → ℤ) : ℕ :=
  intL1Norm (x - y)
lemma intL1Dist_def {d : ℕ} (x y : Fin d → ℤ) :
    intL1Dist x y = intL1Norm (x - y) := rfl
@[simp, grind =]
lemma intL1Dist_self {d : ℕ} (x : Fin d → ℤ) : intL1Dist x x = 0 := by simp [intL1Dist]
@[simp, grind =]
lemma intL1Dist_zero_left {d : ℕ} (x : Fin d → ℤ) : intL1Dist 0 x = intL1Norm x := by
  simp [intL1Dist]
@[simp, grind =]
lemma intL1Dist_zero_right {d : ℕ} (x : Fin d → ℤ) : intL1Dist x 0 = intL1Norm x := by
  simp [intL1Dist]
lemma intL1Dist_comm {d : ℕ} (x y : Fin d → ℤ) : intL1Dist x y = intL1Dist y x := by
  rw [intL1Dist_def, intL1Dist_def, ← intL1Norm_neg, neg_sub]
lemma intL1Dist_eq_zero_iff {d : ℕ} {x y : Fin d → ℤ} :
    intL1Dist x y = 0 ↔ x = y := by
  rw [intL1Dist_def, intL1Norm_eq_zero_iff, sub_eq_zero]
lemma intL1Dist_triangle {d : ℕ} (x y z : Fin d → ℤ) :
    intL1Dist x z ≤ intL1Dist x y + intL1Dist y z := by
  rw [intL1Dist_def, intL1Dist_def, intL1Dist_def, ← sub_add_sub_cancel x y z]
  exact intL1Norm_add_le (x - y) (y - z)
@[simp, grind =]
lemma intL1Dist_add_left {d : ℕ} (t x y : Fin d → ℤ) :
    intL1Dist (t + x) (t + y) = intL1Dist x y := by
  rw [intL1Dist_def, intL1Dist_def, add_sub_add_left_eq_sub]
@[simp, grind =]
lemma intL1Dist_add_right {d : ℕ} (x y t : Fin d → ℤ) :
    intL1Dist (x + t) (y + t) = intL1Dist x y := by
  rw [intL1Dist_def, intL1Dist_def, add_sub_add_right_eq_sub]
@[simp, grind =]
lemma intL1Dist_neg {d : ℕ} (x y : Fin d → ℤ) :
    intL1Dist (-x) (-y) = intL1Dist x y := by
  rw [intL1Dist_def, neg_sub_neg, ← intL1Dist_def, intL1Dist_comm]
lemma natCast_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    (intL1Dist x y : ℤ) = ∑ i : Fin d, |x i - y i| :=
  natCast_intL1Norm (x - y)
def intLInfNorm {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (x i).natAbs
@[simp, grind =]
lemma intLInfNorm_zero (d : ℕ) : intLInfNorm (0 : Fin d → ℤ) = 0 := by simp [intLInfNorm]
@[simp, grind =]
lemma intLInfNorm_neg {d : ℕ} (x : Fin d → ℤ) : intLInfNorm (-x) = intLInfNorm x := by
  simp [intLInfNorm]
lemma intLInfNorm_le_iff {d : ℕ} {x : Fin d → ℤ} {r : ℕ} :
    intLInfNorm x ≤ r ↔ ∀ i : Fin d, (x i).natAbs ≤ r := by simp [intLInfNorm]
lemma natAbs_le_intLInfNorm {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (x i).natAbs ≤ intLInfNorm x :=
  Finset.le_sup (f := fun j : Fin d ↦ (x j).natAbs) (Finset.mem_univ i)
lemma intLInfNorm_le_intL1Norm {d : ℕ} (x : Fin d → ℤ) :
    intLInfNorm x ≤ intL1Norm x := by
  rw [intLInfNorm_le_iff]
  exact fun i ↦ Finset.single_le_sum (f := fun j : Fin d ↦ (x j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
def intLInfDist {d : ℕ} (x y : Fin d → ℤ) : ℕ :=
  intLInfNorm (x - y)
lemma intLInfDist_def {d : ℕ} (x y : Fin d → ℤ) :
    intLInfDist x y = intLInfNorm (x - y) := rfl
@[simp, grind =]
lemma intLInfDist_self {d : ℕ} (x : Fin d → ℤ) : intLInfDist x x = 0 := by simp [intLInfDist]
@[simp, grind =]
lemma intLInfDist_zero_left {d : ℕ} (x : Fin d → ℤ) : intLInfDist 0 x = intLInfNorm x := by
  simp [intLInfDist]
@[simp, grind =]
lemma intLInfDist_zero_right {d : ℕ} (x : Fin d → ℤ) : intLInfDist x 0 = intLInfNorm x := by
  simp [intLInfDist]
lemma intLInfDist_comm {d : ℕ} (x y : Fin d → ℤ) : intLInfDist x y = intLInfDist y x := by
  rw [intLInfDist_def, intLInfDist_def, ← intLInfNorm_neg, neg_sub]
lemma intLInfDist_le_iff {d : ℕ} {x y : Fin d → ℤ} {r : ℕ} :
    intLInfDist x y ≤ r ↔ ∀ i : Fin d, (x i - y i).natAbs ≤ r :=
  intLInfNorm_le_iff
@[simp, grind =]
lemma intLInfDist_add_left {d : ℕ} (t x y : Fin d → ℤ) :
    intLInfDist (t + x) (t + y) = intLInfDist x y := by
  rw [intLInfDist_def, intLInfDist_def, add_sub_add_left_eq_sub]
@[simp, grind =]
lemma intLInfDist_add_right {d : ℕ} (x y t : Fin d → ℤ) :
    intLInfDist (x + t) (y + t) = intLInfDist x y := by
  rw [intLInfDist_def, intLInfDist_def, add_sub_add_right_eq_sub]
@[simp, grind =]
lemma intLInfDist_neg {d : ℕ} (x y : Fin d → ℤ) :
    intLInfDist (-x) (-y) = intLInfDist x y := by
  rw [intLInfDist_def, neg_sub_neg, ← intLInfDist_def, intLInfDist_comm]
lemma intLInfDist_le_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    intLInfDist x y ≤ intL1Dist x y :=
  intLInfNorm_le_intL1Norm (x - y)
end Combinatorics.Grid
end IntLatticeNormsAndDistances
section IntLatticeAxisPointsAndBalls
namespace Combinatorics.Grid
def intAxisPoint (d : ℕ) (i : Fin d) (m : ℤ) : Fin d → ℤ :=
  Pi.single i m
@[simp, grind =]
lemma intAxisPoint_apply (d : ℕ) (i : Fin d) (m : ℤ) (j : Fin d) :
    intAxisPoint d i m j = if j = i then m else 0 :=
  Pi.single_apply i m j
@[simp, grind =]
lemma intAxisPoint_zero (d : ℕ) (i : Fin d) :
    intAxisPoint d i 0 = 0 :=
  Pi.single_zero i
@[simp, grind =]
lemma intAxisPoint_neg (d : ℕ) (i : Fin d) (m : ℤ) :
    -intAxisPoint d i m = intAxisPoint d i (-m) := by
  ext j; simp only [Pi.neg_apply, intAxisPoint_apply]; split_ifs <;> simp
@[simp, grind =]
lemma intL1Norm_intAxisPoint (d : ℕ) (i : Fin d) (m : ℤ) :
    intL1Norm (intAxisPoint d i m) = m.natAbs := by
  rw [intL1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
@[simp, grind =]
lemma intLInfNorm_intAxisPoint (d : ℕ) (i : Fin d) (m : ℤ) :
    intLInfNorm (intAxisPoint d i m) = m.natAbs := by
  refine le_antisymm (intLInfNorm_le_iff.mpr fun j ↦ ?_)
    (by simpa using natAbs_le_intLInfNorm (intAxisPoint d i m) i)
  by_cases hj : j = i <;> simp [hj]
def intLInfBall {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ))
lemma intLInfBall_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intLInfBall c r =
      Fintype.piFinset fun i : Fin d ↦ Finset.Icc (c i - (r : ℤ)) (c i + (r : ℤ)) := rfl
@[simp, grind =]
lemma mem_intLInfBall {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} :
    x ∈ intLInfBall c r ↔ intLInfDist c x ≤ r := by
  rw [intLInfBall_def, Fintype.mem_piFinset, intLInfDist_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc]; omega
def intLInfSphere {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall c r).filter fun x ↦ intLInfDist c x = r
lemma intLInfSphere_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intLInfSphere c r = (intLInfBall c r).filter fun x ↦ intLInfDist c x = r := rfl
@[simp, grind =]
lemma mem_intLInfSphere {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} :
    x ∈ intLInfSphere c r ↔ intLInfDist c x = r := by
  rw [intLInfSphere_def, Finset.mem_filter, mem_intLInfBall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
def intL1Ball {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall c r).filter fun x ↦ intL1Dist c x ≤ r
lemma intL1Ball_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intL1Ball c r = (intLInfBall c r).filter fun x ↦ intL1Dist c x ≤ r := rfl
@[simp, grind =]
lemma mem_intL1Ball {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} :
    x ∈ intL1Ball c r ↔ intL1Dist c x ≤ r := by
  rw [intL1Ball_def, Finset.mem_filter, mem_intLInfBall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(intLInfDist_le_intL1Dist c x).trans h, h⟩⟩
def intL1Sphere {d : ℕ} (c : Fin d → ℤ) (r : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall c r).filter fun x ↦ intL1Dist c x = r
lemma intL1Sphere_def {d : ℕ} (c : Fin d → ℤ) (r : ℕ) :
    intL1Sphere c r = (intLInfBall c r).filter fun x ↦ intL1Dist c x = r := rfl
@[simp, grind =]
lemma mem_intL1Sphere {d : ℕ} {c x : Fin d → ℤ} {r : ℕ} :
    x ∈ intL1Sphere c r ↔ intL1Dist c x = r := by
  rw [intL1Sphere_def, Finset.mem_filter, mem_intLInfBall]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(intLInfDist_le_intL1Dist c x).trans h.le, h⟩⟩
end Combinatorics.Grid
end IntLatticeAxisPointsAndBalls
section IntLatticeGraphNeighborsAndAutomorphisms
open Combinatorics.Grid
namespace SimpleGraph
def intLatticeGraph (d : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := ∑ i : Fin d, |x i - y i| = 1
  symm.symm _ _ h := by simp_rw [abs_sub_comm]; exact h
  loopless.irrefl _ h := by simp at h
instance instDecidableRelIntLatticeGraphAdj (d : ℕ) :
    DecidableRel (intLatticeGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (∑ i : Fin d, |x i - y i| = 1))
@[simp, grind =]
lemma intLatticeGraph_adj {d : ℕ} {x y : Fin d → ℤ} :
    (intLatticeGraph d).Adj x y ↔ ∑ i : Fin d, |x i - y i| = 1 := Iff.rfl
lemma intLatticeGraph_adj_iff_intL1Dist_eq_one {d : ℕ} {x y : Fin d → ℤ} :
    (intLatticeGraph d).Adj x y ↔ intL1Dist x y = 1 := by
  rw [intLatticeGraph_adj, ← natCast_intL1Dist]
  exact_mod_cast Iff.rfl
lemma intLatticeGraph_adj_iff_exists_unique_coord {d : ℕ} {x y : Fin d → ℤ} :
    (intLatticeGraph d).Adj x y ↔
      ∃ i : Fin d, (∀ j : Fin d, j ≠ i → x j = y j) ∧ |x i - y i| = 1 := by
  rw [intLatticeGraph_adj]
  constructor
  · intro hsum
    obtain ⟨i, _, hi0⟩ : ∃ i ∈ (Finset.univ : Finset (Fin d)), |x i - y i| ≠ 0 := by
      by_contra! hall
      have := Finset.sum_eq_zero hall
      omega
    have hpos : 1 ≤ |x i - y i| := by have := abs_nonneg (x i - y i); omega
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |x j - y j|) (Finset.mem_univ i)] at hsum
    have hnonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hi1 : |x i - y i| = 1 := by omega
    have hrest0 : ∑ j ∈ Finset.univ.erase i, |x j - y j| = 0 := by omega
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hrest0
    exact ⟨i, fun j hj ↦ sub_eq_zero.mp
      (abs_eq_zero.mp (hall0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))), hi1⟩
  · rintro ⟨i, heq, habs⟩
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [heq j hj])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i))), habs]
def intLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.image fun i : Fin d ↦ x + intAxisPoint d i 1) ∪
    (Finset.univ.image fun i : Fin d ↦ x - intAxisPoint d i 1)
lemma intLatticeNeighbors_def {d : ℕ} (x : Fin d → ℤ) :
    intLatticeNeighbors x =
      (Finset.univ.image fun i : Fin d ↦ x + intAxisPoint d i 1) ∪
        (Finset.univ.image fun i : Fin d ↦ x - intAxisPoint d i 1) := rfl
@[simp, grind =]
lemma mem_intLatticeNeighbors {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ intLatticeNeighbors x ↔ (intLatticeGraph d).Adj x y := by
  rw [intLatticeNeighbors_def, Finset.mem_union, Finset.mem_image, Finset.mem_image,
    intLatticeGraph_adj_iff_exists_unique_coord]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;>
      exact ⟨i, fun j hj ↦ by simp [hj], by simp [← Int.natCast_natAbs]⟩
  · rintro ⟨i, heq, habs⟩
    have hcases : x i - y i = 1 ∨ x i - y i = -1 := by
      simp only [← Int.natCast_natAbs] at habs; omega
    rcases hcases with hneg | hpos
    · right
      refine ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj, heq j hj]
    · left
      refine ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj, heq j hj]
@[simp, grind =]
lemma card_intLatticeNeighbors {d : ℕ} (x : Fin d → ℤ) :
    (intLatticeNeighbors x).card = 2 * d := by
  rw [intLatticeNeighbors_def, Finset.card_union_of_disjoint]
  · have hinj₁ : Function.Injective (fun i : Fin d ↦ x + intAxisPoint d i 1) :=
      fun i j h ↦ by
        have h' := congr_fun h i
        simp only [Pi.add_apply, intAxisPoint_apply, ↓reduceIte, add_right_inj] at h'
        by_contra hij; simp [hij] at h'
    have hinj₂ : Function.Injective (fun i : Fin d ↦ x - intAxisPoint d i 1) :=
      fun i j h ↦ by
        have h' := congr_fun h i
        simp only [Pi.sub_apply, intAxisPoint_apply, ↓reduceIte, sub_right_inj] at h'
        by_contra hij; simp [hij] at h'
    rw [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
      Finset.card_fin, two_mul]
  · rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hy₂
    have hi := congr_fun hEq i
    by_cases hij : i = j
    · subst hij; simp at hi; omega
    · simp [hij] at hi
instance instFintypeIntLatticeGraphNeighborSet (d : ℕ) (x : Fin d → ℤ) :
    Fintype ((intLatticeGraph d).neighborSet x) :=
  Fintype.ofFinset (intLatticeNeighbors x) fun _ ↦ mem_intLatticeNeighbors
@[simp]
lemma intLatticeGraph_neighborFinset {d : ℕ} (x : Fin d → ℤ) :
    (intLatticeGraph d).neighborFinset x = intLatticeNeighbors x := by
  ext y; simp only [mem_neighborFinset, mem_intLatticeNeighbors]
@[simp]
theorem intLatticeGraph_degree {d : ℕ} (x : Fin d → ℤ) :
    (intLatticeGraph d).degree x = 2 * d := by
  rw [← card_neighborFinset_eq_degree, intLatticeGraph_neighborFinset, card_intLatticeNeighbors]
def intLatticeTranslateIso {d : ℕ} (t : Fin d → ℤ) :
    intLatticeGraph d ≃g intLatticeGraph d where
  toFun x := x + t
  invFun x := x - t
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_add_right,
      implies_true]
@[simp, grind =]
lemma intLatticeTranslateIso_apply {d : ℕ} (t x : Fin d → ℤ) :
    intLatticeTranslateIso t x = x + t := rfl
@[simp, grind =]
lemma intLatticeTranslateIso_symm_apply {d : ℕ} (t x : Fin d → ℤ) :
    (intLatticeTranslateIso t).symm x = x - t := rfl
def intLatticeNegIso (d : ℕ) : intLatticeGraph d ≃g intLatticeGraph d where
  toEquiv := Equiv.neg (Fin d → ℤ)
  map_rel_iff' := by
    simp only [Equiv.neg_apply, intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_neg,
      implies_true]
@[simp, grind =]
lemma intLatticeNegIso_apply (d : ℕ) (x : Fin d → ℤ) :
    intLatticeNegIso d x = -x := rfl
@[simp, grind =]
lemma intLatticeNegIso_symm_apply (d : ℕ) (x : Fin d → ℤ) :
    (intLatticeNegIso d).symm x = -x := rfl
def intLatticeSwapCoordIso {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    intLatticeGraph d ≃g intLatticeGraph d where
  toEquiv := Equiv.piCongrLeft' (fun _ ↦ ℤ) σ
  map_rel_iff' {x y} := by
    simp only [Equiv.piCongrLeft'_apply, intLatticeGraph_adj]
    rw [Equiv.sum_comp σ.symm (fun i ↦ |x i - y i|)]
@[simp, grind =]
lemma intLatticeSwapCoordIso_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ)
    (i : Fin d) :
    intLatticeSwapCoordIso σ x i = x (σ.symm i) := rfl
@[simp, grind =]
lemma intLatticeSwapCoordIso_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℤ)
    (i : Fin d) :
    (intLatticeSwapCoordIso σ).symm x i = x (σ i) := by
  simp [intLatticeSwapCoordIso]
def intLatticeFlipCoordIso {d : ℕ} (i : Fin d) :
    intLatticeGraph d ≃g intLatticeGraph d where
  toFun x := Function.update x i (-x i)
  invFun x := Function.update x i (-x i)
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, intLatticeGraph_adj]
    refine (congrArg (· = 1) (Finset.sum_congr rfl fun j _ ↦ ?_)).to_iff
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, neg_sub_neg, abs_sub_comm]
    · simp [hj]
@[simp, grind =]
lemma intLatticeFlipCoordIso_apply {d : ℕ} (i : Fin d) (x : Fin d → ℤ) (j : Fin d) :
    intLatticeFlipCoordIso i x j = if j = i then -x i else x j :=
  Function.update_apply x i (-x i) j
@[simp, grind =]
lemma intLatticeFlipCoordIso_symm_apply {d : ℕ} (i : Fin d) (x : Fin d → ℤ) (j : Fin d) :
    (intLatticeFlipCoordIso i).symm x j = if j = i then -x i else x j :=
  Function.update_apply x i (-x i) j
end SimpleGraph
end IntLatticeGraphNeighborsAndAutomorphisms
section IntLatticeGraphMetricAndSphereCrossing
open Combinatorics.Grid
namespace SimpleGraph
lemma intL1Dist_le_walk_length {d : ℕ} {x y : Fin d → ℤ} (w : (intLatticeGraph d).Walk x y) :
    intL1Dist x y ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    rw [Walk.length_cons]
    calc
      intL1Dist a c ≤ intL1Dist a b + intL1Dist b c := intL1Dist_triangle a b c
      _ = 1 + intL1Dist b c := by rw [intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj]
      _ ≤ 1 + p.length := Nat.add_le_add_left ih 1
      _ = p.length + 1 := Nat.add_comm 1 p.length
lemma exists_walk_length_eq_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    ∃ w : (intLatticeGraph d).Walk x y, w.length = intL1Dist x y := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, intL1Dist x y = n := ⟨intL1Dist x y, rfl⟩
  induction n generalizing x with
  | zero =>
    have hxy : x = y := intL1Dist_eq_zero_iff.mp hn
    subst hxy
    exact ⟨Walk.nil, by simp⟩
  | succ n ih =>
    have hne : x ≠ y := fun h ↦ by subst h; simp at hn
    obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ y i := by
      by_contra! h; exact hne (funext h)
    let step : ℤ := if x i < y i then 1 else -1
    let x' : Fin d → ℤ := x + intAxisPoint d i step
    have hadj : (intLatticeGraph d).Adj x x' := by
      rw [intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨i, fun j hj ↦ by simp [x', hj], ?_⟩
      simp only [x', Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step, ← Int.natCast_natAbs]
      split_ifs <;> omega
    have hdist : intL1Dist x' y = n := by
      have hcast : (intL1Dist x' y : ℤ) = (intL1Dist x y : ℤ) - 1 := by
        rw [natCast_intL1Dist, natCast_intL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x' j - y j|) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |x j - y j|) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, |x' j - y j| =
            ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
          Finset.sum_congr rfl fun j hj ↦ by simp [x', Finset.ne_of_mem_erase hj]
        rw [hrest, show x' i = x i + step by simp [x']]
        simp only [step, ← Int.natCast_natAbs]
        split_ifs <;> omega
      omega
    obtain ⟨p, hp⟩ := ih x' hdist
    exact ⟨Walk.cons hadj p, by rw [Walk.length_cons, hp, hdist, hn]⟩
theorem connected_intLatticeGraph (d : ℕ) : (intLatticeGraph d).Connected where
  preconnected x y := let ⟨w, _⟩ := exists_walk_length_eq_intL1Dist x y; ⟨w⟩
  nonempty := ⟨0⟩
@[simp, grind =]
theorem intLatticeGraph_dist_eq_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    (intLatticeGraph d).dist x y = intL1Dist x y := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_length_eq_intL1Dist x y
    exact ((intLatticeGraph d).dist_le w).trans hw.le
  · obtain ⟨w, hw⟩ := (connected_intLatticeGraph d).exists_walk_length_eq_dist x y
    exact (intL1Dist_le_walk_length w).trans hw.le
end SimpleGraph
end IntLatticeGraphMetricAndSphereCrossing
section RootedWalkCounts
namespace SimpleGraph
lemma Walk.consSigma_injective {V : Type*} {G : SimpleGraph V} {u w : V} (h : G.Adj u w) :
    Function.Injective
      (fun p : Σ v : V, G.Walk w v ↦ (⟨p.1, Walk.cons h p.2⟩ : Σ v : V, G.Walk u v)) := by
  rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ hEq
  rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hEq⟩
  rcases Walk.cons.inj (eq_of_heq hEq) with ⟨_, hEq⟩
  exact Sigma.ext rfl hEq
def Walk.consSigmaEmbedding {V : Type*} {G : SimpleGraph V} {u w : V} (h : G.Adj u w) :
    (Σ v : V, G.Walk w v) ↪ (Σ v : V, G.Walk u v) :=
  ⟨fun p ↦ ⟨p.1, Walk.cons h p.2⟩, Walk.consSigma_injective h⟩
@[simp, grind =]
lemma Walk.consSigmaEmbedding_apply {V : Type*} {G : SimpleGraph V} {u w : V}
    (h : G.Adj u w) (p : Σ v : V, G.Walk w v) :
    Walk.consSigmaEmbedding h p = ⟨p.1, Walk.cons h p.2⟩ := rfl
def finsetRootedWalkLength {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] :
    (n : ℕ) → (u : V) → Finset (Σ v : V, G.Walk u v)
  | 0, u => {⟨u, Walk.nil⟩}
  | n + 1, u =>
    Finset.univ.biUnion fun w : G.neighborSet u ↦
      (finsetRootedWalkLength G n w.1).map (Walk.consSigmaEmbedding w.2)
@[simp, grind =]
lemma finsetRootedWalkLength_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (u : V) :
    G.finsetRootedWalkLength 0 u = {⟨u, Walk.nil⟩} := rfl
@[simp, grind =]
theorem mem_finsetRootedWalkLength {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {n : ℕ} {u : V} {p : Σ v : V, G.Walk u v} :
    p ∈ G.finsetRootedWalkLength n u ↔ p.2.length = n := by
  induction n generalizing u with
  | zero =>
    rcases p with ⟨v, p⟩
    cases p with
    | nil => simp [finsetRootedWalkLength]
    | cons h q =>
      simp only [finsetRootedWalkLength, Finset.mem_singleton, Walk.length_cons,
        Nat.add_one_ne_zero, iff_false]
      intro hEq
      have hlen := congr_arg (fun x : Σ v : V, G.Walk u v ↦ x.2.length) hEq
      simp at hlen
  | succ n ih =>
    rcases p with ⟨v, p⟩
    cases p with
    | nil =>
      simp only [finsetRootedWalkLength, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, Walk.length_nil, Nat.zero_ne_add_one, iff_false, not_exists, not_and]
      rintro ⟨w, hw⟩ ⟨v', q'⟩ _ hEq
      exact Nat.succ_ne_zero q'.length (congr_arg (fun x : Σ v : V, G.Walk u v ↦ x.2.length) hEq)
    | @cons _ w _ hadj q =>
      simp only [finsetRootedWalkLength, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, Walk.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨⟨w', hw'⟩, ⟨v', q'⟩, hmem, hEq⟩
        rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hEq⟩
        rcases Walk.cons.inj (eq_of_heq hEq) with ⟨rfl, hEq⟩
        rw [heq_eq_eq] at hEq; subst hEq
        exact ih.mp hmem
      · exact fun hlen ↦ ⟨⟨w, hadj⟩, ⟨v, q⟩, ih.mpr hlen, rfl⟩
end SimpleGraph
end RootedWalkCounts
end
end
section
section
open scoped Matrix InnerProductSpace
namespace SimpleGraph
section BoxProducts
def piBoxProd {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (∀ i, V i) where
  Adj x y := ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
  symm.symm _ _ := fun ⟨i, hadj, heq⟩ ↦ ⟨i, hadj.symm, fun j hj ↦ (heq j hj).symm⟩
  loopless.irrefl _ := fun ⟨i, hadj, _⟩ ↦ (G i).loopless.irrefl _ hadj
@[simp, grind =]
lemma piBoxProd_adj {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} :
    (piBoxProd G).Adj x y ↔ ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j :=
  Iff.rfl
instance instDecidableRelPiBoxProdAdj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (piBoxProd G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j))
theorem Preconnected.piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Preconnected) :
    (SimpleGraph.piBoxProd G).Preconnected := by
  classical
  have := Fintype.ofFinite ι
  intro x y
  suffices ∀ (s : Finset ι) (x : ∀ i, V i), (∀ j, j ∉ s → x j = y j) →
      (SimpleGraph.piBoxProd G).Reachable x y from
    this Finset.univ x fun _ h ↦ False.elim (h (Finset.mem_univ _))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    have hxy : x = y := funext fun j ↦ hx j (Finset.notMem_empty j)
    exact hxy ▸ Reachable.refl x
  | insert i s hi ih =>
    intro x hx
    let z : ∀ k, V k := Function.update x i (y i)
    have hxz : (SimpleGraph.piBoxProd G).Reachable x z := by
      let f : G i →g SimpleGraph.piBoxProd G :=
        { toFun := Function.update x i
          map_rel' := fun {a b} hab ↦
            ⟨i, by simpa using hab, fun j hj ↦ by simp [hj]⟩ }
      obtain ⟨w⟩ := hG i (x i) (y i)
      have hfx : f (x i) = x := Function.update_eq_self i x
      have hfy : f (y i) = z := rfl
      rw [← hfx, ← hfy]
      exact ⟨w.map f⟩
    have hzy : (SimpleGraph.piBoxProd G).Reachable z y := by
      refine ih z fun j hj ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [z]
      · simpa [z, hji] using hx j (by simp [hji, hj])
    exact hxz.trans hzy
theorem Connected.piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected) :
    (SimpleGraph.piBoxProd G).Connected := by
  have : Nonempty (∀ i, V i) := ⟨fun i ↦ Classical.choice (hG i).nonempty⟩
  exact ⟨Preconnected.piBoxProd fun i ↦ (hG i).preconnected⟩
def boxPower (d : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin d → V) :=
  piBoxProd fun _ : Fin d ↦ G
@[simp, grind =]
lemma boxPower_adj {d : ℕ} {V : Type*} {G : SimpleGraph V} {x y : Fin d → V} :
    (boxPower d G).Adj x y ↔
      ∃ i : Fin d, G.Adj (x i) (y i) ∧ ∀ j : Fin d, j ≠ i → x j = y j :=
  Iff.rfl
instance instDecidableRelBoxPowerAdj (d : ℕ) {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    DecidableRel (boxPower d G).Adj :=
  inferInstanceAs (DecidableRel (piBoxProd fun _ : Fin d ↦ G).Adj)
def boxPowerOneIso {V : Type*} (G : SimpleGraph V) : boxPower 1 G ≃g G where
  toFun x := x 0
  invFun v _ := v
  left_inv x := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, boxPower_adj]
    constructor
    · intro h; exact ⟨0, h, fun j hj ↦ False.elim (hj (Fin.eq_zero j))⟩
    · rintro ⟨i, hi, _⟩; rwa [Fin.eq_zero i] at hi
@[simp, grind =]
lemma boxPowerOneIso_apply {V : Type*} (G : SimpleGraph V) (x : Fin 1 → V) :
    boxPowerOneIso G x = x 0 := rfl
@[simp, grind =]
lemma boxPowerOneIso_symm_apply {V : Type*} (G : SimpleGraph V) (v : V) (i : Fin 1) :
    (boxPowerOneIso G).symm v i = v := rfl
end BoxProducts
section LatticeHypercube
def latticeHypercubeSet (d n : ℕ) : Set (Fin d → ℤ) :=
  {x | ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ)}
@[simp, grind =]
lemma mem_latticeHypercubeSet_iff {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeHypercubeSet d n ↔ ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ) :=
  Iff.rfl
instance instDecidablePredMemLatticeHypercubeSet (d n : ℕ) :
    DecidablePred (· ∈ latticeHypercubeSet d n) :=
  fun x ↦ inferInstanceAs (Decidable (∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ)))
noncomputable def latticeHypercubeFinset (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (n : ℤ)
lemma latticeHypercubeFinset_def (d n : ℕ) :
    latticeHypercubeFinset d n =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) (n : ℤ) := rfl
@[simp, grind =]
lemma mem_latticeHypercubeFinset {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeHypercubeFinset d n ↔ ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [latticeHypercubeFinset_def]
@[simp]
lemma coe_latticeHypercubeFinset (d n : ℕ) :
    (latticeHypercubeFinset d n : Set (Fin d → ℤ)) = latticeHypercubeSet d n := by
  ext x; simp
noncomputable instance instFintypeLatticeHypercubeSet (d n : ℕ) : Fintype (latticeHypercubeSet d n) :=
  Fintype.ofFinset (latticeHypercubeFinset d n) fun _ ↦ by simp
def latticeHypercubeEquiv (d n : ℕ) : (Fin d → Fin n) ≃ latticeHypercubeSet d n where
  toFun x := ⟨fun i ↦ (x i : ℤ) + 1, fun i ↦ ⟨by dsimp; omega, by dsimp; have := (x i).isLt; omega⟩⟩
  invFun y i := ⟨(y.1 i - 1).toNat, by have := y.2 i; omega⟩
  left_inv x := funext fun i ↦ Fin.ext (by simp)
  right_inv y := Subtype.ext <| funext fun i ↦ by have := y.2 i; dsimp; omega
@[simp, grind =]
lemma latticeHypercubeEquiv_apply (d n : ℕ) (x : Fin d → Fin n) (i : Fin d) :
    (latticeHypercubeEquiv d n x : Fin d → ℤ) i = (x i : ℤ) + 1 := rfl
@[simp, grind =]
lemma latticeHypercubeEquiv_symm_apply (d n : ℕ) (y : latticeHypercubeSet d n) (i : Fin d) :
    ((latticeHypercubeEquiv d n).symm y i).val = (y.1 i - 1).toNat := rfl
@[simp]
lemma card_latticeHypercubeFinset (d n : ℕ) :
    (latticeHypercubeFinset d n).card = n ^ d := by
  rw [latticeHypercubeFinset_def, Fintype.card_piFinset]
  simp [Int.card_Icc]
def boxPowerPathGraphIsoLatticeHypercube (d n : ℕ) :
    boxPower d (pathGraph n) ≃g (intLatticeGraph d).induce (latticeHypercubeSet d n) where
  toEquiv := latticeHypercubeEquiv d n
  map_rel_iff' {x y} := by
    simp only [induce_adj, intLatticeGraph_adj_iff_exists_unique_coord, boxPower_adj, pathGraph_adj,
      latticeHypercubeEquiv_apply]
    refine exists_congr fun i ↦ ?_
    constructor
    · rintro ⟨heq, habs⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at habs
      refine ⟨?_, fun j hj ↦ Fin.ext (by have := heq j hj; omega)⟩
      rcases habs with h | h <;> omega
    · rintro ⟨hadj, heq⟩
      refine ⟨fun j hj ↦ by rw [heq j hj], ?_⟩
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      rcases hadj with h | h <;> omega
@[simp, grind =]
lemma boxPowerPathGraphIsoLatticeHypercube_apply (d n : ℕ) (x : Fin d → Fin n) (i : Fin d) :
    (boxPowerPathGraphIsoLatticeHypercube d n x : Fin d → ℤ) i = (x i : ℤ) + 1 := rfl
@[simp, grind =]
lemma boxPowerPathGraphIsoLatticeHypercube_symm_apply (d n : ℕ) (y : latticeHypercubeSet d n)
    (i : Fin d) :
    ((boxPowerPathGraphIsoLatticeHypercube d n).symm y i).val = (y.1 i - 1).toNat := rfl
end LatticeHypercube
section AlgebraicConnectivity
noncomputable def algebraicConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decRel G.Adj
  sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
    r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0}
lemma algebraicConnectivity_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0} := by
  unfold algebraicConnectivity
  congr!
private lemma dotProduct_lapMatrix_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) :
    u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
  rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u]
  ring
private lemma rayleigh_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → ℝ) :
    0 ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 :=
  mul_nonneg (by norm_num) <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity
private lemma bddBelow_rayleighSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    BddBelow {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0} :=
  ⟨0, by rintro r ⟨u, _, _, rfl⟩; exact rayleigh_nonneg G u⟩
private lemma inner_euclideanSpace_eq_dotProduct {V : Type*} [Fintype V]
    (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]
private lemma norm_sq_euclideanSpace_eq_sum_sq {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v : V, (WithLp.ofLp x v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]
theorem algebraicConnectivity_eq_sInf_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.algebraicConnectivity =
      sInf {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
        r = u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)} := by
  rw [algebraicConnectivity_def]
  congr 1
  ext r
  simp [dotProduct_lapMatrix_mulVec_eq]
theorem algebraicConnectivity_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) :
    G.algebraicConnectivity = 0 := by
  classical
  rw [algebraicConnectivity_def]
  suffices {r : ℝ | ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      r = (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0} = ∅ by
    rw [this, Real.sInf_empty]
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu1 hu0 _
  by_cases hne : Nonempty V
  · obtain ⟨x₀⟩ := hne
    have huniq : Finset.univ = ({x₀} : Finset V) := by
      ext x; simp [Subsingleton.elim x x₀]
    rw [huniq, Finset.sum_singleton] at hu0 hu1
    rw [hu0] at hu1
    norm_num at hu1
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp at hu1
theorem algebraicConnectivity_mul_sum_sq_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    G.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
  set s : ℝ := ∑ x : V, u x ^ 2
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hs0 : s = 0
  · rw [hs0, mul_zero]; exact rayleigh_nonneg G u
  · set c : ℝ := (Real.sqrt s)⁻¹
    let v : V → ℝ := fun x ↦ c * u x
    have hc2 : c ^ 2 = s⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hs_nonneg]
    have hv1 : ∑ x : V, v x ^ 2 = 1 := by
      calc
        ∑ x : V, (c * u x) ^ 2 = c ^ 2 * ∑ x : V, u x ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
        _ = s⁻¹ * s := by rw [hc2]
        _ = 1 := inv_mul_cancel₀ hs0
    have hv0 : ∑ x : V, v x = 0 := by
      have hsum : (∑ x : V, v x) = c * ∑ x : V, u x := by
        simp only [v, Finset.mul_sum]
      rw [hsum, hu, mul_zero]
    have hv_ray :
        (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, if G.Adj x y then (v x - v y) ^ 2 else 0) =
          s⁻¹ * ((1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) := by
      have hterm : ∀ x y : V,
          (if G.Adj x y then (v x - v y) ^ 2 else 0) =
            c ^ 2 * (if G.Adj x y then (u x - u y) ^ 2 else 0) := by
        intro x y
        split_ifs
        · simp only [v]; ring
        · ring
      have hsum : (∑ x : V, ∑ y : V, if G.Adj x y then (v x - v y) ^ 2 else 0) =
          c ^ 2 * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
        calc
          ∑ x : V, ∑ y : V, (if G.Adj x y then (v x - v y) ^ 2 else 0)
              = ∑ x : V, ∑ y : V, c ^ 2 * (if G.Adj x y then (u x - u y) ^ 2 else 0) := by
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hterm x y
          _ = c ^ 2 * ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
                simp_rw [← Finset.mul_sum]
      rw [hsum, hc2]
      ring
    have hle : G.algebraicConnectivity ≤
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (v x - v y) ^ 2 else 0 := by
      rw [algebraicConnectivity_def]
      exact csInf_le (bddBelow_rayleighSet G) ⟨v, hv1, hv0, rfl⟩
    rw [hv_ray] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hs_nonneg
    rwa [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one] at hmul
theorem algebraicConnectivity_mul_sum_sq_le_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} (hu : ∑ x : V, u x = 0) :
    G.algebraicConnectivity * ∑ x : V, u x ^ 2 ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
  rw [dotProduct_lapMatrix_mulVec_eq]
  exact algebraicConnectivity_mul_sum_sq_le G hu
theorem algebraicConnectivity_le_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ} {μ : ℝ}
    (hu_ne : u ≠ 0) (hu_sum : ∑ x : V, u x = 0) (heig : G.lapMatrix ℝ *ᵥ u = μ • u) :
    G.algebraicConnectivity ≤ μ := by
  have hsq_pos : 0 < ∑ x : V, u x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  have hle := algebraicConnectivity_mul_sum_sq_le_lapMatrix G hu_sum
  have hdot : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = μ * ∑ x : V, u x ^ 2 := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, sq]
  rw [hdot] at hle
  exact le_of_mul_le_mul_right hle hsq_pos
theorem exists_unit_eigenvector_algebraicConnectivity {V : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ u : V → ℝ, (∑ x : V, u x ^ 2) = 1 ∧ (∑ x : V, u x) = 0 ∧
      G.lapMatrix ℝ *ᵥ u = G.algebraicConnectivity • u := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ x : V, WithLp.ofLp v x = 0 := by
    intro v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_euclideanSpace_eq_dotProduct, dotProduct]
    simp [ones]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := by
    apply PiLp.ext
    intro x
    have hrow := congr_fun (G.lapMatrix_mulVec_const_eq_zero (R := ℝ)) x
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using hrow
  have hW_inv : ∀ v ∈ W, L v ∈ W := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  set m : ℕ := Module.finrank ℝ W
  have hm_pos : 0 < m := by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
    let w₀ : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (fun x : V ↦ (if x = x₀ then (1 : ℝ) else 0) - if x = x₁ then 1 else 0)
    have hw₀_mem : w₀ ∈ W := by
      rw [hmem_W]
      simp [w₀, Finset.sum_sub_distrib]
    have hw₀_ne : (⟨w₀, hw₀_mem⟩ : W) ≠ 0 := by
      intro h0
      have hx₀ := congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val h0)) x₀
      simp [w₀, hne] at hx₀
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀_mem⟩, 0, hw₀_ne⟩⟩
    exact Module.finrank_pos
  let bW : OrthonormalBasis (Fin m) ℝ W := hLW_symm.eigenvectorBasis rfl
  let lamW : Fin m → ℝ := hLW_symm.eigenvalues rfl
  let kmin : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hmin : ∀ i : Fin m, lamW kmin ≤ lamW i := fun i ↦
    hLW_symm.eigenvalues_antitone rfl (by simp only [kmin, Fin.le_def]; omega)
  let u₀ : V → ℝ := WithLp.ofLp (bW kmin : EuclideanSpace ℝ V)
  have hu₀_sq : ∑ x : V, u₀ x ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (bW kmin : EuclideanSpace ℝ V)]
    change ‖(bW kmin : W)‖ ^ 2 = 1
    rw [bW.orthonormal.1 kmin, one_pow]
  have hu₀_sum : ∑ x : V, u₀ x = 0 := (hmem_W (bW kmin : EuclideanSpace ℝ V)).mp (bW kmin).2
  have hu₀_eig : G.lapMatrix ℝ *ᵥ u₀ = lamW kmin • u₀ := by
    have h1 : LW (bW kmin) = lamW kmin • bW kmin :=
      hLW_symm.apply_eigenvectorBasis rfl kmin
    have h2 : L (bW kmin : EuclideanSpace ℝ V) =
        lamW kmin • (bW kmin : EuclideanSpace ℝ V) := congrArg Subtype.val h1
    have h3 : G.lapMatrix ℝ *ᵥ u₀ =
        WithLp.ofLp (L (bW kmin : EuclideanSpace ℝ V)) := rfl
    rw [h3, h2]
    rfl
  have hle : G.algebraicConnectivity ≤ lamW kmin := by
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      simp [h0] at hu₀_sq
    exact algebraicConnectivity_le_of_eigenvector G hu₀_ne hu₀_sum hu₀_eig
  have hge : lamW kmin ≤ G.algebraicConnectivity := by
    rw [algebraicConnectivity_eq_sInf_lapMatrix]
    refine le_csInf ⟨lamW kmin, u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
    · rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
      have hdot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [hdot, mul_one]
    · rintro r ⟨u, hu1, hu0, rfl⟩
      let v : EuclideanSpace ℝ V := WithLp.toLp 2 u
      have hv_mem : v ∈ W := (hmem_W v).mpr hu0
      let w : W := ⟨v, hv_mem⟩
      have hw_norm : ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 = 1 := by
        have hparseval := bW.sum_sq_norm_inner_right w
        simp only [Real.norm_eq_abs, sq_abs] at hparseval
        rw [hparseval]
        change ‖v‖ ^ 2 = 1
        rw [norm_sq_euclideanSpace_eq_sum_sq]
        exact hu1
      have hw_quad : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
        have hrepr : w = ∑ i : Fin m, ⟪bW i, w⟫_ℝ • bW i := (bW.sum_repr' w).symm
        have hLWw : LW w = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i := by
          conv_lhs => rw [hrepr]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heig_i : LW (bW i) = lamW i • bW i :=
            hLW_symm.apply_eigenvectorBasis rfl i
          rw [map_smul, heig_i, smul_smul, mul_comm]
        calc
          u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = ⟪v, L v⟫_ℝ :=
            (inner_euclideanSpace_eq_dotProduct v (L v)).symm
          _ = ⟪w, LW w⟫_ℝ := rfl
          _ = ⟪w, ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i⟫_ℝ := by rw [hLWw]
          _ = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) * ⟪w, bW i⟫_ℝ := by
                rw [inner_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [inner_smul_right]
          _ = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [real_inner_comm w (bW i)]
                ring
      rw [hw_quad]
      calc
        lamW kmin = lamW kmin * ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 := by rw [hw_norm, mul_one]
        _ = ∑ i : Fin m, lamW kmin * ⟪bW i, w⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  have heq : G.algebraicConnectivity = lamW kmin := le_antisymm hle hge
  exact ⟨u₀, hu₀_sq, hu₀_sum, heq.symm ▸ hu₀_eig⟩
@[simp]
theorem algebraicConnectivity_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).algebraicConnectivity = 0 := by
  classical
  by_cases hsub : Subsingleton V
  · exact algebraicConnectivity_of_subsingleton _
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u, hu1, _, heig⟩ :=
      exists_unit_eigenvector_algebraicConnectivity (⊥ : SimpleGraph V)
    have hz : (⊥ : SimpleGraph V).lapMatrix ℝ = 0 := by
      ext a b
      simp [lapMatrix, degMatrix, degree_eq_sum_if_adj, Matrix.diagonal_apply]
    rw [hz, Matrix.zero_mulVec] at heig
    exact (smul_eq_zero.mp heig.symm).resolve_right fun h0 ↦ by simp [h0] at hu1
end AlgebraicConnectivity
end SimpleGraph
end
end
section
section
open Asymptotics Filter Topology
open scoped Nat ContDiff
noncomputable section
namespace NormedSpace
section Algebra
variable (𝕂 : Type*) {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A]
  [TopologicalSpace A] [IsTopologicalRing A]
@[simp]
theorem expSeries_partialSum_three (x : A) :
    (expSeries 𝕂 A).partialSum 3 x = 1 + x + (2⁻¹ : 𝕂) • x ^ 2 := by
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
    Nat.factorial]
end Algebra
@[simp]
theorem exp_real_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (x : ℝ) :
    exp (x • (1 : A)) = Real.exp x • 1 := by
  simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
    (NormedSpace.algebraMap_exp_comm (𝔸 := A) x).symm
@[simp]
theorem _root_.RCLike.exp_ofReal {𝕜 : Type*} [RCLike 𝕜] (x : ℝ) :
    exp (x : 𝕜) = (Real.exp x : 𝕜) := by
  simpa only [RCLike.real_smul_eq_coe_mul, mul_one] using (exp_real_smul_one (A := 𝕜) x)
variable (𝕂 : Type*) {A : Type*} [NontriviallyNormedField 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CharZero 𝕂] [ContinuousSMul ℚ 𝕂] [CompleteSpace A]
include 𝕂 in
theorem tendsto_exp_nhds_zero_nhds_one : Tendsto (exp : A → A) (𝓝 (0 : A)) (𝓝 (1 : A)) := by
  simpa only [exp_zero] using (exp_analytic (𝕂 := 𝕂) (0 : A)).continuousAt.tendsto
section Normed
variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CompleteSpace A]
end Normed
end NormedSpace
namespace TauCeti
open NormedSpace
variable {𝔸 : Type*} [NormedRing 𝔸]
section RCLike
variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 𝔸]
end RCLike
end TauCeti
end
end
end
section
section
open Polynomial NormedSpace
namespace TauCeti
variable {𝔸 : Type*} [NormedRing 𝔸]
theorem exists_aeval_eq_exp {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 𝔸] [FiniteDimensional 𝕜 𝔸]
    (x : 𝔸) : ∃ P : 𝕜[X], aeval x P = exp x := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 _
  have hclosed : IsClosed ((Algebra.adjoin 𝕜 {x} : Subalgebra 𝕜 𝔸) : Set 𝔸) :=
    (Subalgebra.toSubmodule (Algebra.adjoin 𝕜 {x})).closed_of_finiteDimensional
  have hmem : exp x ∈ Algebra.adjoin 𝕜 {x} :=
    exp_mem (R := 𝕜) hclosed (Algebra.self_mem_adjoin_singleton 𝕜 x)
  rwa [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hmem
end TauCeti
end
end
section
section
open NormedSpace
noncomputable section
section Topological
variable {𝕂 A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A]
  [IsTopologicalRing A]
variable (𝕂) in
def oneSubExpNegDivSelf (a : A) : A :=
  FormalMultilinearSeries.ofScalarsSum (E := A) (fun n ↦ ((n + 1).factorial⁻¹ : 𝕂)) (-a)
theorem oneSubExpNegDivSelf_eq_tsum (a : A) :
    oneSubExpNegDivSelf 𝕂 a = ∑' n : ℕ, ((n + 1).factorial⁻¹ : 𝕂) • (-a) ^ n :=
  FormalMultilinearSeries.ofScalars_sum_eq _ _
@[simp]
theorem oneSubExpNegDivSelf_zero : oneSubExpNegDivSelf 𝕂 (0 : A) = 1 := by
  simp [oneSubExpNegDivSelf]
variable [T2Space A]
theorem commute_oneSubExpNegDivSelf (a : A) : Commute a (oneSubExpNegDivSelf 𝕂 a) := by
  rw [oneSubExpNegDivSelf_eq_tsum]
  exact Commute.tsum_right _ fun n ↦ ((Commute.refl a).neg_right.pow_right n).smul_right _
end Topological
section Normed
variable {𝕂 A : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
  [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
theorem summable_oneSubExpNegDivSelf (a : A) :
    Summable fun n : ℕ ↦ ((n + 1).factorial⁻¹ : 𝕂) • (-a) ^ n := by
  have h : ∀ᶠ n : ℕ in Filter.atTop, ‖((n + 1 : ℕ) : 𝕂)⁻¹‖ < 1 := by
    refine Filter.Tendsto.eventually_lt_const zero_lt_one ?_
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕂)).comp
      (Filter.tendsto_add_atTop_nat 1)).norm
  refine .of_norm_bounded_eventually (norm_expSeries_summable' (𝕂 := 𝕂) (-a)) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ h] with n hn
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hn.le
@[simp]
theorem mul_oneSubExpNegDivSelf (a : A) :
    a * oneSubExpNegDivSelf 𝕂 a = 1 - exp (-a) := by
  rw [← (exp_series_hasSum_exp' (𝕂 := 𝕂) (-a)).tsum_eq,
    (expSeries_summable' (𝕂 := 𝕂) (-a)).tsum_eq_zero_add, oneSubExpNegDivSelf_eq_tsum,
    ← (summable_oneSubExpNegDivSelf a).tsum_mul_left]
  simp [← tsum_neg, pow_succ']
@[simp]
theorem oneSubExpNegDivSelf_mul (a : A) :
    oneSubExpNegDivSelf 𝕂 a * a = 1 - exp (-a) := by
  rw [← (commute_oneSubExpNegDivSelf a).eq, mul_oneSubExpNegDivSelf]
end Normed
section Map
variable {𝕂 A B : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
  [ContinuousSMul ℚ 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [Ring B] [Algebra 𝕂 B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
end Map
section Bound
variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
end Bound
end
end
end
section
section
open Polynomial
namespace Module.End
section CommSemiring
variable {R M M₂ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂]
end CommSemiring
section CommRing
variable {R M M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M₂]
  [Module R M₂]
end CommRing
end Module.End
end
end
section
section
namespace Function.Semiconj
variable {R M N : Type*} [CommRing R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]
  {f : M →ₗ[R] N} {u : M →L[R] M} {v : N →L[R] N}
end Function.Semiconj
namespace LinearMap
variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [IsTopologicalAddGroup F]
end LinearMap
namespace ContinuousLinearMap
variable {R M N : Type*} [CommSemiring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]
@[simp]
theorem toLinearMap_aeval (u : M →L[R] M) (p : Polynomial R) :
    (Polynomial.aeval u p).toLinearMap = Polynomial.aeval u.toLinearMap p := by
  simpa only [Polynomial.map_id, toLinearMapRingHom_apply] using
    Polynomial.map_aeval_eq_aeval_map (ψ := toLinearMapRingHom)
      (φ := RingHom.id R) (by ext x; rfl) p u
end ContinuousLinearMap
namespace Function.Semiconj
variable {R M N : Type*} [CommSemiring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]
  [ContinuousConstSMul R N]
  {f : M →ₗ[R] N} {u : M →L[R] M} {v : N →L[R] N}
end Function.Semiconj
end
end
section
section
open NormedSpace
namespace ContinuousLinearMap
section Operator
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]
noncomputable def expEquiv (B : X →L[𝕜] X) : X ≃L[𝕜] X :=
  .equivOfInverse' (exp B) (exp (-B))
    (by
      let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
      rw [← ContinuousLinearMap.mul_def, ← exp_add_of_commute (Commute.refl B).neg_right,
        add_neg_cancel, exp_zero, ContinuousLinearMap.one_def])
    (by
      let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
      rw [← ContinuousLinearMap.mul_def, ← exp_add_of_commute (Commute.refl B).neg_left,
        neg_add_cancel, exp_zero, ContinuousLinearMap.one_def])
@[simp]
theorem expEquiv_apply (B : X →L[𝕜] X) (x : X) :
    B.expEquiv x = exp B x :=
  (rfl)
@[simp]
theorem expEquiv_symm_apply (B : X →L[𝕜] X) (x : X) :
    B.expEquiv.symm x = exp (-B) x :=
  (rfl)
@[simp]
theorem coe_expEquiv (B : X →L[𝕜] X) :
    (B.expEquiv : X →L[𝕜] X) = exp B :=
  ContinuousLinearMap.ext B.expEquiv_apply
@[simp]
theorem coe_expEquiv_symm (B : X →L[𝕜] X) :
    (B.expEquiv.symm : X →L[𝕜] X) = exp (-B) :=
  ContinuousLinearMap.ext B.expEquiv_symm_apply
theorem exp_apply_of_apply_eq_smul (B : X →L[𝕜] X) {x : X} {μ : 𝕜}
    (hx : B x = μ • x) : exp B x = exp μ • x := by
  have hpow (n : ℕ) : (B ^ n) x = μ ^ n • x := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ, mul_apply_eq_comp, hx, map_smul, hn, smul_smul, ← pow_succ']
  have hop := (exp_series_hasSum_exp' (𝕂 := 𝕜) B).mapL (ContinuousLinearMap.apply 𝕜 X x)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow, smul_smul] at hop
  have hscalar := (exp_series_hasSum_exp' (𝕂 := 𝕜) μ).smul_const x
  simp only [smul_eq_mul] at hscalar
  exact hop.unique hscalar
theorem _root_.ContinuousLinearMap.exp_apply_of_apply_eq_zero {B : X →L[𝕜] X} {x : X}
    (hx : B x = 0) : exp B x = x := by
  simpa using B.exp_apply_of_apply_eq_smul (μ := 0) (by rw [hx, zero_smul])
end Operator
section FiniteDimensional
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
open Polynomial in
theorem spectrum_exp (N : V →L[ℂ] V) :
    spectrum ℂ (exp N) = exp '' spectrum ℂ N := by
  have := FiniteDimensional.complete ℂ V
  refine subset_antisymm (fun z hz ↦ ?_)
    (Set.image_subset_iff.mpr fun μ hμ ↦ spectrum.exp_mem_exp N hμ)
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [spectrum.of_subsingleton] at hz
  obtain ⟨P, hP⟩ := TauCeti.exists_aeval_eq_exp (𝕜 := ℂ) N
  rw [← hP, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty N)] at hz
  obtain ⟨μ, hμ, rfl⟩ := hz
  refine ⟨μ, hμ, ?_⟩
  rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := Module.End.aeval_apply_of_hasEigenvector (p := P) hv
  rw [← ContinuousLinearMap.toLinearMap_aeval, ContinuousLinearMap.coe_coe, hP,
    ContinuousLinearMap.exp_apply_of_apply_eq_smul N (Module.End.mem_eigenspace_iff.mp hv.1)] at h
  exact smul_left_injective ℂ hv.2 h
end FiniteDimensional
section Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
end Real
end ContinuousLinearMap
end
end
section
section
noncomputable section
open MeasureTheory
open scoped Matrix
namespace ProbabilityTheory
section OffDiag
variable {S : Type*}
def HasNonnegOffDiag (q : S → S → ℝ) : Prop := ∀ ⦃x y : S⦄, x ≠ y → 0 ≤ q x y
@[simp, grind =] theorem hasNonnegOffDiag_iff {q : S → S → ℝ} :
    HasNonnegOffDiag q ↔ ∀ ⦃x y : S⦄, x ≠ y → 0 ≤ q x y := Iff.rfl
theorem HasNonnegOffDiag.apply {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {x y : S} (hxy : x ≠ y) :
    0 ≤ q x y := hq hxy
theorem HasNonnegOffDiag.add {q₁ q₂ : S → S → ℝ} (h₁ : HasNonnegOffDiag q₁)
    (h₂ : HasNonnegOffDiag q₂) : HasNonnegOffDiag (q₁ + q₂) := fun _ _ h ↦ add_nonneg (h₁ h) (h₂ h)
theorem HasNonnegOffDiag.smul {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {c : ℝ} (hc : 0 ≤ c) :
    HasNonnegOffDiag (c • q) := fun _ _ hxy ↦ mul_nonneg hc (hq hxy)
end OffDiag
section FintypeOperators
variable {S : Type*} [Fintype S]
def jumpGenerator (q : S → S → ℝ) (g : S → ℝ) (x : S) : ℝ := ∑ y : S, q x y * (g y - g x)
@[simp, grind =] theorem jumpGenerator_apply (q : S → S → ℝ) (g : S → ℝ) (x : S) :
    jumpGenerator q g x = ∑ y : S, q x y * (g y - g x) := rfl
theorem jumpGenerator_congr_offDiag {q₁ q₂ : S → S → ℝ}
    (hq : ∀ ⦃x y : S⦄, x ≠ y → q₁ x y = q₂ x y) (g : S → ℝ) :
    jumpGenerator q₁ g = jumpGenerator q₂ g := by
  ext x; exact Finset.sum_congr rfl fun y _ ↦ by
    by_cases hxy : x = y <;> [simp [hxy]; rw [hq hxy]]
theorem jumpGenerator_eq_sum_erase [DecidableEq S] (q : S → S → ℝ) (g : S → ℝ) (x : S) :
    jumpGenerator q g x = ∑ y ∈ Finset.univ.erase x, q x y * (g y - g x) := by
  rw [jumpGenerator_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, mul_zero,
    zero_add]
theorem jumpGenerator_const (q : S → S → ℝ) (c : ℝ) : jumpGenerator q (fun _ ↦ c) = 0 := by
  ext x; simp
theorem jumpGenerator_add_left (q₁ q₂ : S → S → ℝ) (g : S → ℝ) :
    jumpGenerator (q₁ + q₂) g = jumpGenerator q₁ g + jumpGenerator q₂ g := by
  ext x; simp only [jumpGenerator_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem jumpGenerator_smul_left (c : ℝ) (q : S → S → ℝ) (g : S → ℝ) :
    jumpGenerator (c • q) g = c • jumpGenerator q g := by
  ext x; simp only [jumpGenerator_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
def jumpGeneratorCLM (q : S → S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun x ↦ ∑ y : S, q x y •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) y -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x)
@[simp, grind =] theorem jumpGeneratorCLM_apply (q : S → S → ℝ) (g : S → ℝ) :
    jumpGeneratorCLM q g = jumpGenerator q g := by ext x; simp [jumpGeneratorCLM]
theorem jumpGeneratorCLM_const (q : S → S → ℝ) (c : ℝ) : jumpGeneratorCLM q (fun _ ↦ c) = 0 := by
  rw [jumpGeneratorCLM_apply, jumpGenerator_const]
def jumpRateMatrix (q : S → S → ℝ) : Matrix S S ℝ := by
  classical exact fun x y ↦ if x = y then -∑ z ∈ Finset.univ.erase x, q x z else q x y
theorem jumpRateMatrix_def [DecidableEq S] (q : S → S → ℝ) (x y : S) :
    jumpRateMatrix q x y = if x = y then -∑ z ∈ Finset.univ.erase x, q x z else q x y := by
  simp only [jumpRateMatrix]; split_ifs <;> [(congr 2; ext z; simp); rfl]
theorem jumpRateMatrix_of_ne (q : S → S → ℝ) {x y : S} (hxy : x ≠ y) :
    jumpRateMatrix q x y = q x y := by classical simp [jumpRateMatrix, hxy]
theorem jumpRateMatrix_diag [DecidableEq S] (q : S → S → ℝ) (x : S) :
    jumpRateMatrix q x x = -∑ z ∈ Finset.univ.erase x, q x z := by rw [jumpRateMatrix_def]; simp
theorem jumpRateMatrix_mulVec (q : S → S → ℝ) (g : S → ℝ) :
    jumpRateMatrix q *ᵥ g = jumpGenerator q g := by
  classical
  ext x
  have hrest : ∑ y ∈ Finset.univ.erase x, jumpRateMatrix q x y * g y =
      ∑ y ∈ Finset.univ.erase x, q x y * g y :=
    Finset.sum_congr rfl fun y hy ↦ by rw [jumpRateMatrix_of_ne q (Finset.ne_of_mem_erase hy).symm]
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    jumpRateMatrix_diag, jumpGenerator_eq_sum_erase, hrest, neg_mul, Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]; ring
@[simp, grind =] theorem jumpRateMatrix_mulVec_apply (q : S → S → ℝ) (g : S → ℝ) (x : S) :
    (jumpRateMatrix q *ᵥ g) x = jumpGenerator q g x := by rw [jumpRateMatrix_mulVec]
def jumpSemigroup (q : S → S → ℝ) (t : ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  NormedSpace.exp (t • jumpGeneratorCLM q)
theorem jumpSemigroup_def (q : S → S → ℝ) (t : ℝ) :
    jumpSemigroup q t = NormedSpace.exp (t • jumpGeneratorCLM q) := rfl
@[simp] theorem jumpSemigroup_zero (q : S → S → ℝ) :
    jumpSemigroup q 0 = ContinuousLinearMap.id ℝ (S → ℝ) := by
  rw [jumpSemigroup_def, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def]
theorem jumpSemigroup_zero_apply (q : S → S → ℝ) (f : S → ℝ) : jumpSemigroup q 0 f = f := by simp
@[simp] theorem jumpSemigroup_const (q : S → S → ℝ) (t : ℝ) (c : ℝ) :
    jumpSemigroup q t (fun _ ↦ c) = fun _ ↦ c :=
  ContinuousLinearMap.exp_apply_of_apply_eq_zero <| by
    rw [smul_apply, jumpGeneratorCLM_const, smul_zero]
theorem continuous_jumpSemigroup (q : S → S → ℝ) : Continuous (jumpSemigroup q) :=
  (differentiable_exp_smul_const (𝕂 := ℝ) (jumpGeneratorCLM q)).continuous
theorem hasDerivAt_jumpSemigroup_clm (q : S → S → ℝ) (t₀ : ℝ) :
    HasDerivAt (jumpSemigroup q) ((jumpGeneratorCLM q).comp (jumpSemigroup q t₀)) t₀ :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) (jumpGeneratorCLM q) t₀
theorem hasDerivAt_jumpSemigroup_apply (q : S → S → ℝ) (f : S → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ jumpSemigroup q t f) (jumpGenerator q (jumpSemigroup q t₀ f)) t₀ := by
  simpa using (hasDerivAt_jumpSemigroup_clm q t₀).clm_apply (hasDerivAt_const t₀ f)
theorem hasDerivAt_jumpSemigroup (q : S → S → ℝ) (f : S → ℝ) (x : S) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ jumpSemigroup q t f x) (jumpGenerator q (jumpSemigroup q t₀ f) x) t₀ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x).hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_jumpSemigroup_apply q f t₀)
def unifClockRate (q : S → S → ℝ) : ℝ := 1 + ∑ x, ∑ y, |q x y|
theorem one_le_unifClockRate (q : S → S → ℝ) : 1 ≤ unifClockRate q :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
theorem unifClockRate_pos (q : S → S → ℝ) : 0 < unifClockRate q :=
  zero_lt_one.trans_le (one_le_unifClockRate q)
theorem unifClockRate_ne_zero (q : S → S → ℝ) : unifClockRate q ≠ 0 := (unifClockRate_pos q).ne'
def unifStepCLM (q : S → S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.id ℝ (S → ℝ) + (unifClockRate q)⁻¹ • jumpGeneratorCLM q
theorem unifStepCLM_def (q : S → S → ℝ) : unifStepCLM q =
    ContinuousLinearMap.id ℝ (S → ℝ) + (unifClockRate q)⁻¹ • jumpGeneratorCLM q := rfl
@[simp, grind =] theorem unifStepCLM_apply (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    unifStepCLM q f x = f x + (unifClockRate q)⁻¹ * jumpGenerator q f x := by simp [unifStepCLM]
theorem jumpGeneratorCLM_eq_unifClockRate_smul (q : S → S → ℝ) :
    jumpGeneratorCLM q = unifClockRate q • (unifStepCLM q - ContinuousLinearMap.id ℝ (S → ℝ)) := by
  rw [unifStepCLM_def, add_sub_cancel_left, smul_smul,
    mul_inv_cancel₀ (unifClockRate_ne_zero q), one_smul]
end FintypeOperators
section MeasureRates
variable {S : Type*} [MeasurableSpace S]
def adjointJumpRate (μ : Measure S) (q : S → S → ℝ) (x y : S) : ℝ := by
  classical exact if x = y ∨ μ.real {x} = 0 then 0 else (μ.real {y} / μ.real {x}) * q y x
@[simp, grind =] theorem adjointJumpRate_diag (μ : Measure S) (q : S → S → ℝ) (x : S) :
    adjointJumpRate μ q x x = 0 := by classical simp [adjointJumpRate]
theorem adjointJumpRate_of_measureReal_eq_zero {μ : Measure S} (q : S → S → ℝ) {x : S}
    (hx : μ.real {x} = 0) (y : S) : adjointJumpRate μ q x y = 0 := by
  classical simp [adjointJumpRate, hx]
theorem HasNonnegOffDiag.adjointJumpRate (μ : Measure S) {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) : HasNonnegOffDiag (ProbabilityTheory.adjointJumpRate μ q) := by
  classical
  intro x y hxy; dsimp only [ProbabilityTheory.adjointJumpRate]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) (hq hxy.symm)
def symmJumpRate (μ : Measure S) (q : S → S → ℝ) (x y : S) : ℝ :=
  (1 / 2 : ℝ) * (q x y + adjointJumpRate μ q x y)
@[simp, grind =] theorem symmJumpRate_apply (μ : Measure S) (q : S → S → ℝ) (x y : S) :
    symmJumpRate μ q x y = (1 / 2 : ℝ) * (q x y + adjointJumpRate μ q x y) := rfl
theorem symmJumpRate_diag (μ : Measure S) (q : S → S → ℝ) (x : S) :
    symmJumpRate μ q x x = (1 / 2 : ℝ) * q x x := by simp
def IsJumpReversible (μ : Measure S) (q : S → S → ℝ) : Prop :=
  ∀ ⦃x y : S⦄, x ≠ y → μ.real {x} * q x y = μ.real {y} * q y x
@[simp, grind =] theorem isJumpReversible_iff {μ : Measure S} {q : S → S → ℝ} :
    IsJumpReversible μ q ↔ ∀ ⦃x y : S⦄, x ≠ y → μ.real {x} * q x y = μ.real {y} * q y x := Iff.rfl
theorem isJumpReversible_zero_measure (q : S → S → ℝ) : IsJumpReversible (0 : Measure S) q :=
  fun _ _ _ ↦ by simp
theorem IsJumpReversible.add {μ : Measure S} {q₁ q₂ : S → S → ℝ} (h₁ : IsJumpReversible μ q₁)
    (h₂ : IsJumpReversible μ q₂) : IsJumpReversible μ (q₁ + q₂) :=
  fun _ _ hxy ↦ by simp only [Pi.add_apply, mul_add, h₁ hxy, h₂ hxy]
theorem IsJumpReversible.smul {μ : Measure S} {q : S → S → ℝ} (hrev : IsJumpReversible μ q)
    (c : ℝ) : IsJumpReversible μ (c • q) :=
  fun _ _ hxy ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, hrev hxy]
section ReversibleWitnesses
variable [MeasurableSingletonClass S]
end ReversibleWitnesses
end MeasureRates
section InvarianceAndDuality
variable {S : Type*} [Fintype S] [MeasurableSpace S]
def IsJumpInvariant (μ : Measure S) (q : S → S → ℝ) : Prop :=
  ∀ g : S → ℝ, ∫ x, jumpGenerator q g x ∂μ = 0
@[simp, grind =] theorem isJumpInvariant_iff {μ : Measure S} {q : S → S → ℝ} :
    IsJumpInvariant μ q ↔ ∀ g : S → ℝ, ∫ x, jumpGenerator q g x ∂μ = 0 := Iff.rfl
theorem IsJumpInvariant.integral_jumpGenerator_eq_zero {μ : Measure S} {q : S → S → ℝ}
    (hμ : IsJumpInvariant μ q) (g : S → ℝ) : ∫ x, jumpGenerator q g x ∂μ = 0 := hμ g
theorem IsJumpInvariant.smul {μ : Measure S} {q : S → S → ℝ}
    (hμ : IsJumpInvariant μ q) (c : ℝ) : IsJumpInvariant μ (c • q) := fun g ↦ by
  simp_rw [jumpGenerator_smul_left, Pi.smul_apply, smul_eq_mul, integral_const_mul, hμ g, mul_zero]
section InvariantWitnesses
variable [MeasurableSingletonClass S]
end InvariantWitnesses
section FiniteMeasure
variable [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ]
private theorem integral_eq_sum_measureReal (f : S → ℝ) :
    ∫ x, f x ∂μ = ∑ x : S, μ.real {x} * f x := by
  simpa only [smul_eq_mul] using integral_fintype (f := f) Integrable.of_finite
theorem IsJumpInvariant.add {q₁ q₂ : S → S → ℝ} (h₁ : IsJumpInvariant μ q₁)
    (h₂ : IsJumpInvariant μ q₂) : IsJumpInvariant μ (q₁ + q₂) := fun g ↦ by
  simp_rw [jumpGenerator_add_left, Pi.add_apply]
  rw [integral_add Integrable.of_finite Integrable.of_finite, h₁ g, h₂ g, add_zero]
variable (μ) in
private theorem hasDerivAt_integral_jumpSemigroup (q : S → S → ℝ) (f : S → ℝ) (s : ℝ) :
    HasDerivAt (fun u ↦ ∫ x, jumpSemigroup q u f x ∂μ)
      (∫ x, jumpGenerator q (jumpSemigroup q s f) x ∂μ) s := by
  simp_rw [integral_eq_sum_measureReal]
  exact HasDerivAt.fun_sum fun x _ ↦ (hasDerivAt_jumpSemigroup q f x s).const_mul (μ.real {x})
end FiniteMeasure
end InvarianceAndDuality
end ProbabilityTheory
end
end
end
section
section
noncomputable section
open scoped ComplexOrder Matrix
namespace ProbabilityTheory
section Vectors
variable {Ω : Type*}
def constOne (Ω : Type*) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
@[simp, grind =] theorem constOne_apply (Ω : Type*) (x : Ω) : constOne Ω x = 1 := rfl
theorem constOne_ne_zero [Nonempty Ω] : constOne Ω ≠ 0 := fun h ↦
  let ⟨x⟩ := ‹Nonempty Ω›; by simpa using congr_arg (fun f : EuclideanSpace ℂ Ω ↦ f x) h
def setIndicatorEuclidean (E : Set Ω) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (E.indicator 1)
@[simp, grind =] theorem setIndicatorEuclidean_apply (E : Set Ω) (x : Ω) :
    setIndicatorEuclidean E x = E.indicator 1 x := rfl
@[simp] theorem setIndicatorEuclidean_univ (Ω : Type*) :
    setIndicatorEuclidean (Set.univ : Set Ω) = constOne Ω := by ext x; simp
theorem setIndicatorEuclidean_singleton [DecidableEq Ω] (y : Ω) :
    setIndicatorEuclidean ({y} : Set Ω) = EuclideanSpace.single y (1 : ℂ) := by
  ext x; by_cases h : x = y <;> simp [h, EuclideanSpace.single]
def realToComplexEuclidean (u : Ω → ℝ) : EuclideanSpace ℂ Ω := WithLp.toLp 2 (fun x ↦ (u x : ℂ))
@[simp, grind =] theorem realToComplexEuclidean_apply (u : Ω → ℝ) (x : Ω) :
    realToComplexEuclidean u x = (u x : ℂ) := rfl
section FintypeVectors
variable [Fintype Ω]
theorem inner_constOne_eq_sum (f : EuclideanSpace ℂ Ω) :
    inner ℂ (constOne Ω) f = ∑ x : Ω, f x := by simp [PiLp.inner_apply]
end FintypeVectors
end Vectors
section PermRep
variable {V : Type*}
def permVertexRep (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  ⟨⟨fun f ↦ WithLp.toLp 2 (fun x ↦ f (π⁻¹ x)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem permVertexRep_apply (π : Equiv.Perm V) (f : EuclideanSpace ℂ V) (x : V) :
    permVertexRep π f x = f (π⁻¹ x) := rfl
@[simp] theorem permVertexRep_one : permVertexRep (1 : Equiv.Perm V) = 1 := by ext f x; rfl
theorem permVertexRep_mul (π τ : Equiv.Perm V) :
    permVertexRep (π * τ) = permVertexRep π * permVertexRep τ := by ext f x; rfl
@[simp] theorem permVertexRep_constOne (π : Equiv.Perm V) :
    permVertexRep π (constOne V) = constOne V := by ext x; simp
def permLeftRegRep (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  ⟨⟨fun h ↦ WithLp.toLp 2 (fun σ ↦ h (π⁻¹ * σ)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem permLeftRegRep_apply (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permLeftRegRep π h σ = h (π⁻¹ * σ) := rfl
@[simp] theorem permLeftRegRep_one : permLeftRegRep (1 : Equiv.Perm V) = 1 := by ext h σ; simp
theorem permLeftRegRep_mul (π τ : Equiv.Perm V) :
    permLeftRegRep (π * τ) = permLeftRegRep π * permLeftRegRep τ := by ext h σ; simp [mul_assoc]
@[simp] theorem permLeftRegRep_constOne (π : Equiv.Perm V) :
    permLeftRegRep π (constOne (Equiv.Perm V)) = constOne (Equiv.Perm V) := by ext σ; simp
def permEvalLift (i : V) : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ (Equiv.Perm V) :=
  ⟨⟨fun f ↦ WithLp.toLp 2 (fun σ ↦ f (σ i)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem permEvalLift_apply (i : V) (f : EuclideanSpace ℂ V) (σ : Equiv.Perm V) :
    permEvalLift i f σ = f (σ i) := rfl
@[simp] theorem permEvalLift_constOne (i : V) :
    permEvalLift i (constOne V) = constOne (Equiv.Perm V) := by ext σ; simp
theorem permLeftRegRep_comp_permEvalLift (π : Equiv.Perm V) (i : V) :
    (permLeftRegRep π).comp (permEvalLift i) = (permEvalLift i).comp (permVertexRep π) := by
  ext f σ; simp [Equiv.Perm.mul_apply]
theorem inner_permVertexRep_eq [Fintype V] (π : Equiv.Perm V) (f g : EuclideanSpace ℂ V) :
    inner ℂ (permVertexRep π f) (permVertexRep π g) = inner ℂ f g := by
  simpa [PiLp.inner_apply] using Equiv.sum_comp π⁻¹ (fun x ↦ inner ℂ (f x) (g x))
theorem adjoint_permVertexRep [Fintype V] (π : Equiv.Perm V) :
    LinearMap.adjoint (permVertexRep π) = permVertexRep π⁻¹ :=
  LinearMap.ext fun _ ↦ ext_inner_left ℂ fun f ↦ by
    rw [LinearMap.adjoint_inner_right, ← inner_permVertexRep_eq π⁻¹,
      show permVertexRep π⁻¹ (permVertexRep π f) = f by ext x; simp [Equiv.Perm.inv_def]]
section FintypeDecPermRep
variable [Fintype V] [DecidableEq V]
end FintypeDecPermRep
end PermRep
section PermLap
variable {V : Type*}
def permVertexLap (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ V) :=
  -1 + (1 / 2 : ℂ) • permVertexRep π + (1 / 2 : ℂ) • permVertexRep π⁻¹
@[simp, grind =] theorem permVertexLap_apply (π : Equiv.Perm V) (f : EuclideanSpace ℂ V) (x : V) :
    permVertexLap π f x = -f x + (1 / 2 : ℂ) * f (π⁻¹ x) + (1 / 2 : ℂ) * f (π x) := by
  simp [permVertexLap, Equiv.Perm.inv_def]
@[simp] theorem permVertexLap_one : permVertexLap (1 : Equiv.Perm V) = 0 := by
  ext f x; rw [permVertexLap_apply, inv_one]; simp only [Equiv.Perm.coe_one, id_eq,
    LinearMap.zero_apply, PiLp.zero_apply]; ring
@[simp] theorem permVertexLap_constOne (π : Equiv.Perm V) :
    permVertexLap π (constOne V) = 0 := by ext x; simp; ring
theorem permVertexLap_swap [DecidableEq V] (u v : V) :
    permVertexLap (Equiv.swap u v) = permVertexRep (Equiv.swap u v) - 1 := by
  ext f x; simp [Equiv.Perm.inv_def, Equiv.symm_swap]; ring
def permLeftRegLap (π : Equiv.Perm V) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  -1 + (1 / 2 : ℂ) • permLeftRegRep π + (1 / 2 : ℂ) • permLeftRegRep π⁻¹
@[simp, grind =] theorem permLeftRegLap_apply (π : Equiv.Perm V)
    (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permLeftRegLap π h σ = -h σ + (1 / 2 : ℂ) * h (π⁻¹ * σ) + (1 / 2 : ℂ) * h (π * σ) := by
  simp [permLeftRegLap]
@[simp] theorem permLeftRegLap_one : permLeftRegLap (1 : Equiv.Perm V) = 0 := by ext h σ; simp; ring
@[simp] theorem permLeftRegLap_constOne (π : Equiv.Perm V) :
    permLeftRegLap π (constOne (Equiv.Perm V)) = 0 := by ext σ; simp; ring
theorem permLeftRegLap_swap [DecidableEq V] (u v : V) :
    permLeftRegLap (Equiv.swap u v) = permLeftRegRep (Equiv.swap u v) - 1 := by
  ext h σ; simp [Equiv.swap_inv]; ring
private lemma isSymmetric_sum_real_smul {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (r : ι → ℝ)
    (A : ι → Module.End ℂ (EuclideanSpace ℂ Ω)) (hA : ∀ i ∈ s, (A i).IsSymmetric) :
    (∑ i ∈ s, (r i : ℂ) • A i).IsSymmetric := fun f g ↦ by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun i hi ↦ congr_arg ((r i : ℂ) * ·) (hA i hi f g)
theorem isSymmetric_permVertexLap [Fintype V] (π : Equiv.Perm V) :
    (permVertexLap π).IsSymmetric := fun f g ↦ by
  rw [← LinearMap.adjoint_inner_right, show LinearMap.adjoint (permVertexLap π) = permVertexLap π by
    simp only [permVertexLap, map_add, map_neg, LinearMap.adjoint_one, map_smulₛₗ,
      starRingEnd_apply, star_div₀, star_one, star_ofNat, adjoint_permVertexRep, inv_inv]; abel]
def permWeightedVertexLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ V) := by
  classical exact ∑ π : Equiv.Perm V, (r π : ℂ) • permVertexLap π
theorem permWeightedVertexLap_eq_sum [Fintype V] [DecidableEq V] (r : Equiv.Perm V → ℝ) :
    permWeightedVertexLap r = ∑ π : Equiv.Perm V, (r π : ℂ) • permVertexLap π :=
  Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
@[simp, grind =] theorem permWeightedVertexLap_apply [Fintype V] [DecidableEq V]
    (r : Equiv.Perm V → ℝ) (f : EuclideanSpace ℂ V) (x : V) :
    permWeightedVertexLap r f x = ∑ π : Equiv.Perm V,
      (r π : ℂ) * (-f x + (1 / 2 : ℂ) * f (π⁻¹ x) + (1 / 2 : ℂ) * f (π x)) := by
  simp only [permWeightedVertexLap_eq_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, permVertexLap_apply]
@[simp] theorem permWeightedVertexLap_constOne [Fintype V] (r : Equiv.Perm V → ℝ) :
    permWeightedVertexLap r (constOne V) = 0 := by classical rw [permWeightedVertexLap_eq_sum]; simp
theorem isSymmetric_permWeightedVertexLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    (permWeightedVertexLap r).IsSymmetric := by
  classical rw [permWeightedVertexLap_eq_sum]
  exact isSymmetric_sum_real_smul _ r _ fun π _ ↦ isSymmetric_permVertexLap π
def permWeightedLeftRegLap [Fintype V] (r : Equiv.Perm V → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) := by
  classical exact ∑ π : Equiv.Perm V, (r π : ℂ) • permLeftRegLap π
theorem permWeightedLeftRegLap_eq_sum [Fintype V] [DecidableEq V] (r : Equiv.Perm V → ℝ) :
    permWeightedLeftRegLap r = ∑ π : Equiv.Perm V, (r π : ℂ) • permLeftRegLap π :=
  Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
@[simp, grind =] theorem permWeightedLeftRegLap_apply [Fintype V] [DecidableEq V]
    (r : Equiv.Perm V → ℝ) (h : EuclideanSpace ℂ (Equiv.Perm V)) (σ : Equiv.Perm V) :
    permWeightedLeftRegLap r h σ = ∑ π : Equiv.Perm V,
      (r π : ℂ) * (-h σ + (1 / 2 : ℂ) * h (π⁻¹ * σ) + (1 / 2 : ℂ) * h (π * σ)) := by
  simp only [permWeightedLeftRegLap_eq_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, permLeftRegLap_apply]
@[simp] theorem permWeightedLeftRegLap_constOne [Fintype V] (r : Equiv.Perm V → ℝ) :
    permWeightedLeftRegLap r (constOne (Equiv.Perm V)) = 0 := by
  classical rw [permWeightedLeftRegLap_eq_sum]; simp
theorem permWeightedLeftRegLap_comp_permEvalLift [Fintype V] (r : Equiv.Perm V → ℝ) (i : V) :
    (permWeightedLeftRegLap r).comp (permEvalLift i) =
      (permEvalLift i).comp (permWeightedVertexLap r) := by
  classical
  ext f σ; simp [permWeightedLeftRegLap_apply, permWeightedVertexLap_apply, Equiv.Perm.mul_apply]
section FintypeDecPermLap
variable [Fintype V] [DecidableEq V]
end FintypeDecPermLap
end PermLap
section MarkovGenerator
variable {Ω : Type*}
def IsMarkovGenerator (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : Prop :=
  A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
    (A (setIndicatorEuclidean ({y} : Set Ω)) x).im = 0 ∧
    0 ≤ (A (setIndicatorEuclidean ({y} : Set Ω)) x).re
@[simp, grind =] theorem isMarkovGenerator_iff {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsMarkovGenerator A ↔ A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
      (A (setIndicatorEuclidean ({y} : Set Ω)) x).im = 0 ∧
      0 ≤ (A (setIndicatorEuclidean ({y} : Set Ω)) x).re := Iff.rfl
theorem isMarkovGenerator_iff_single [DecidableEq Ω] {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsMarkovGenerator A ↔ A (constOne Ω) = 0 ∧ ∀ x y : Ω, x ≠ y →
      (A (EuclideanSpace.single y (1 : ℂ)) x).im = 0 ∧
      0 ≤ (A (EuclideanSpace.single y (1 : ℂ)) x).re := by
  simp_rw [isMarkovGenerator_iff, setIndicatorEuclidean_singleton]
theorem isMarkovGenerator_zero : IsMarkovGenerator (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) :=
  ⟨by simp, fun _ _ _ ↦ by simp⟩
theorem IsMarkovGenerator.add {A B : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsMarkovGenerator A) (hB : IsMarkovGenerator B) : IsMarkovGenerator (A + B) :=
  ⟨by simp [hA.1, hB.1], fun x y hxy ↦
    by simp [(hA.2 x y hxy).1, (hB.2 x y hxy).1, add_nonneg (hA.2 x y hxy).2 (hB.2 x y hxy).2]⟩
theorem IsMarkovGenerator.smul {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsMarkovGenerator A) {c : ℝ} (hc : 0 ≤ c) : IsMarkovGenerator ((c : ℂ) • A) :=
  ⟨by simp [hA.1], fun x y hxy ↦ by simp [(hA.2 x y hxy).1, mul_nonneg hc (hA.2 x y hxy).2]⟩
def IsReversibleMarkovGenerator [Fintype Ω] (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : Prop :=
  IsMarkovGenerator A ∧ A.IsSymmetric
@[simp, grind =] theorem isReversibleMarkovGenerator_iff [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} :
    IsReversibleMarkovGenerator A ↔ IsMarkovGenerator A ∧ A.IsSymmetric := Iff.rfl
theorem isReversibleMarkovGenerator_zero [Fintype Ω] :
    IsReversibleMarkovGenerator (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) :=
  ⟨isMarkovGenerator_zero, fun _ _ ↦ by simp⟩
theorem IsReversibleMarkovGenerator.add [Fintype Ω] {A B : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsReversibleMarkovGenerator A) (hB : IsReversibleMarkovGenerator B) :
    IsReversibleMarkovGenerator (A + B) :=
  ⟨hA.1.add hB.1, fun f g ↦ by simp [inner_add_left, inner_add_right, hA.2 f g, hB.2 f g]⟩
theorem IsReversibleMarkovGenerator.smul [Fintype Ω] {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : IsReversibleMarkovGenerator A) {c : ℝ} (hc : 0 ≤ c) :
    IsReversibleMarkovGenerator ((c : ℂ) • A) :=
  ⟨hA.1.smul hc, fun f g ↦ by
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hA.2 f g]⟩
end MarkovGenerator
section SpectralGap
variable {Ω : Type*} [Fintype Ω]
def markovSpectralGap (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : ℝ :=
  sInf ((fun f ↦ (inner ℂ f (-A f)).re) ''
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0})
private lemma orthSphere_empty [Subsingleton Ω] :
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0} = ∅ := by
  ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hf ho
  have hz : f = 0 := by
    ext x; rw [inner_constOne_eq_sum] at ho
    simpa [Finset.sum_eq_single x (fun y _ hy ↦ absurd (Subsingleton.elim y x) hy)
      (fun h ↦ absurd (Finset.mem_univ x) h)] using ho
  simp [hz] at hf
private lemma orthSphere_nonempty [Nontrivial Ω] :
    {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}.Nonempty := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
  let g := setIndicatorEuclidean ({a} : Set Ω) - setIndicatorEuclidean ({b} : Set Ω)
  have hne : g ≠ 0 := fun h ↦ by simpa [g, hab] using congr_arg (fun f : EuclideanSpace ℂ Ω ↦ f a) h
  refine ⟨((‖g‖⁻¹ : ℝ) : ℂ) • g, by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)],
    by rw [inner_smul_right, show inner ℂ (constOne Ω) g = 0 by
      simp [g, inner_sub_right, inner_constOne_eq_sum, Set.indicator_apply], mul_zero]⟩
private lemma abs_re_inner_neg_le (A : Module.End ℂ (EuclideanSpace ℂ Ω))
    (f : EuclideanSpace ℂ Ω) :
    |(inner ℂ f (-A f)).re| ≤ ‖LinearMap.toContinuousLinearMap A‖ * ‖f‖ ^ 2 := by
  calc |(inner ℂ f (-A f)).re| ≤ ‖inner ℂ f (-A f)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖f‖ * ‖-A f‖ := norm_inner_le_norm f (-A f)
    _ ≤ ‖f‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖f‖) := by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_left
          ((LinearMap.toContinuousLinearMap A).le_opNorm f) (norm_nonneg f)
    _ = ‖LinearMap.toContinuousLinearMap A‖ * ‖f‖ ^ 2 := by ring
private lemma bddBelow_rayleigh (A : Module.End ℂ (EuclideanSpace ℂ Ω)) :
    BddBelow ((fun f ↦ (inner ℂ f (-A f)).re) ''
      {f : EuclideanSpace ℂ Ω | ‖f‖ = 1 ∧ inner ℂ (constOne Ω) f = 0}) :=
  ⟨-‖LinearMap.toContinuousLinearMap A‖, fun _ ⟨f, ⟨hf, _⟩, hrfl⟩ ↦ hrfl ▸
    neg_le_of_abs_le (by simpa [hf] using abs_re_inner_neg_le A f)⟩
theorem markovSpectralGap_of_subsingleton [Subsingleton Ω]
    (A : Module.End ℂ (EuclideanSpace ℂ Ω)) : markovSpectralGap A = 0 := by
  simp [markovSpectralGap, orthSphere_empty]
@[simp] theorem markovSpectralGap_zero :
    markovSpectralGap (0 : Module.End ℂ (EuclideanSpace ℂ Ω)) = 0 := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · exact markovSpectralGap_of_subsingleton 0
  · obtain ⟨f, hf⟩ := orthSphere_nonempty (Ω := Ω)
    refine le_antisymm ?_ (le_csInf ((orthSphere_nonempty (Ω := Ω)).image _)
      (by rintro _ ⟨_, _, rfl⟩; simp))
    rw [markovSpectralGap]; simpa using csInf_le (bddBelow_rayleigh 0) ⟨f, hf, rfl⟩
theorem markovSpectralGap_nonneg {A : Module.End ℂ (EuclideanSpace ℂ Ω)}
    (hA : ∀ f : EuclideanSpace ℂ Ω, 0 ≤ (inner ℂ f (-A f)).re) : 0 ≤ markovSpectralGap A := by
  rcases subsingleton_or_nontrivial Ω with _ | _
  · rw [markovSpectralGap_of_subsingleton]
  · exact le_csInf ((orthSphere_nonempty (Ω := Ω)).image _) (by rintro _ ⟨f, _, rfl⟩; exact hA f)
end SpectralGap
section PairRate
variable {V : Type*}
def sym2Swap (e : Sym2 V) : Equiv.Perm V := by
  classical exact Sym2.lift ⟨Equiv.swap, Equiv.swap_comm⟩ e
@[simp, grind =] theorem sym2Swap_mk [DecidableEq V] (u v : V) :
    sym2Swap s(u, v) = Equiv.swap u v := by
  unfold sym2Swap; rw [Sym2.lift_mk]; ext x; simp only [Equiv.swap_apply_def]
  by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2]
@[simp] theorem sym2Swap_inv (e : Sym2 V) : (sym2Swap e)⁻¹ = sym2Swap e := by
  classical induction e using Sym2.ind with | _ u v => simp [sym2Swap_mk]
theorem sym2Swap_of_isDiag {e : Sym2 V} (he : e.IsDiag) : sym2Swap e = 1 := by
  classical
  rw [← Sym2.diag_diagElem he]; change sym2Swap s(_, _) = 1; rw [sym2Swap_mk, Equiv.swap_self]; rfl
def sym2DiffNormSq (f : EuclideanSpace ℂ V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ ‖f u - f v‖ ^ 2, fun u v ↦ by dsimp only; rw [norm_sub_rev]⟩ e
@[simp, grind =] theorem sym2DiffNormSq_mk (f : EuclideanSpace ℂ V) (u v : V) :
    sym2DiffNormSq f s(u, v) = ‖f u - f v‖ ^ 2 := rfl
theorem sym2DiffNormSq_nonneg (f : EuclideanSpace ℂ V) (e : Sym2 V) :
    0 ≤ sym2DiffNormSq f e := by induction e using Sym2.ind with | _ u v => exact sq_nonneg _
section FintypePairRate
variable [Fintype V]
def rwGenerator (q : Sym2 V → ℝ) : Module.End ℂ (EuclideanSpace ℂ V) :=
  ∑ e : Sym2 V, (q e : ℂ) • permVertexLap (sym2Swap e)
theorem rwGenerator_def (q : Sym2 V → ℝ) :
    rwGenerator q = ∑ e : Sym2 V, (q e : ℂ) • permVertexLap (sym2Swap e) := rfl
@[simp] theorem rwGenerator_constOne (q : Sym2 V → ℝ) : rwGenerator q (constOne V) = 0 := by
  simp [rwGenerator_def]
def ipGenerator (q : Sym2 V → ℝ) : Module.End ℂ (EuclideanSpace ℂ (Equiv.Perm V)) :=
  ∑ e : Sym2 V, (q e : ℂ) • permLeftRegLap (sym2Swap e)
theorem ipGenerator_def (q : Sym2 V → ℝ) :
    ipGenerator q = ∑ e : Sym2 V, (q e : ℂ) • permLeftRegLap (sym2Swap e) := rfl
@[simp] theorem ipGenerator_constOne (q : Sym2 V → ℝ) :
    ipGenerator q (constOne (Equiv.Perm V)) = 0 := by
  simp [ipGenerator_def]
def rwSpectralGap (q : Sym2 V → ℝ) : ℝ := markovSpectralGap (rwGenerator q)
theorem rwSpectralGap_def (q : Sym2 V → ℝ) :
    rwSpectralGap q = markovSpectralGap (rwGenerator q) := rfl
def ipSpectralGap (q : Sym2 V → ℝ) : ℝ := by
  classical exact markovSpectralGap (ipGenerator q)
theorem ipSpectralGap_def [DecidableEq V] (q : Sym2 V → ℝ) :
    ipSpectralGap q = markovSpectralGap (ipGenerator q) :=
  congrArg (fun inst ↦ @markovSpectralGap _ inst (ipGenerator q)) (Subsingleton.elim _ _)
end FintypePairRate
end PairRate
end ProbabilityTheory
namespace SimpleGraph
section GraphBridge
variable {V : Type*}
def edgeRate (G : SimpleGraph V) (e : Sym2 V) : ℝ := by
  classical exact if e ∈ G.edgeSet then 1 else 0
@[simp, grind =] theorem edgeRate_of_mem {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.edgeRate e = 1 := by classical simp [edgeRate, he]
@[simp, grind =] theorem edgeRate_of_notMem {G : SimpleGraph V} {e : Sym2 V} (he : e ∉ G.edgeSet) :
    G.edgeRate e = 0 := by classical simp [edgeRate, he]
theorem edgeRate_mk (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.edgeRate s(u, v) = if G.Adj u v then 1 else 0 := by by_cases h : G.Adj u v <;> simp [h]
def rwSpectralGap [Fintype V] (G : SimpleGraph V) : ℝ := ProbabilityTheory.rwSpectralGap G.edgeRate
theorem rwSpectralGap_def [Fintype V] (G : SimpleGraph V) :
    G.rwSpectralGap = ProbabilityTheory.rwSpectralGap G.edgeRate := rfl
def ipSpectralGap [Fintype V] (G : SimpleGraph V) : ℝ := ProbabilityTheory.ipSpectralGap G.edgeRate
theorem ipSpectralGap_def [Fintype V] (G : SimpleGraph V) :
    G.ipSpectralGap = ProbabilityTheory.ipSpectralGap G.edgeRate := rfl
end GraphBridge
end SimpleGraph
end
end
end
section
section
noncomputable section
namespace ProbabilityTheory
section AldousCondition
variable {V : Type*} [Fintype V]
@[expose]
def SatisfiesAldousCondition (q : Sym2 V → ℝ) : Prop :=
  ipSpectralGap q = rwSpectralGap q
@[simp, grind =]
theorem satisfiesAldousCondition_iff {q : Sym2 V → ℝ} :
    SatisfiesAldousCondition q ↔ ipSpectralGap q = rwSpectralGap q := Iff.rfl
end AldousCondition
section SmallSystems
@[expose]
def extendPermLast {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun x ↦ (τ x).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun x ↦ (τ.symm x).castSucc)
  left_inv x := by refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp
  right_inv x := by refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp
@[simp, grind =]
theorem extendPermLast_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendPermLast τ (Fin.last m) = Fin.last m := by
  simp [extendPermLast]
@[simp, grind =]
theorem extendPermLast_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (x : Fin m) :
    extendPermLast τ x.castSucc = (τ x).castSucc := by
  simp [extendPermLast]
@[simp]
theorem extendPermLast_one {m : ℕ} :
    extendPermLast (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x; refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp
theorem extendPermLast_mul {m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    extendPermLast (τ₁ * τ₂) = extendPermLast τ₁ * extendPermLast τ₂ := by
  ext x; refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp [Equiv.Perm.mul_apply]
@[simp]
theorem extendPermLast_inv {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendPermLast τ⁻¹ = (extendPermLast τ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← extendPermLast_mul, inv_mul_cancel, extendPermLast_one]
@[expose]
def permFiberEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := extendPermLast p.2 * Equiv.swap p.1 (Fin.last m)
  invFun σ :=
    let k := σ⁻¹ (Fin.last m)
    let ρ := σ * Equiv.swap k (Fin.last m)
    have hfix : ρ (Fin.last m) = Fin.last m := by
      simp [ρ, k, Equiv.Perm.mul_apply]
    have hfix_inv : ρ.symm (Fin.last m) = Fin.last m :=
      (Equiv.symm_apply_eq ρ).mpr hfix.symm
    (k, {
      toFun := fun x ↦ ⟨(ρ x.castSucc).val,
        Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.injective (h.trans hfix.symm))⟩
      invFun := fun x ↦ ⟨(ρ.symm x.castSucc).val,
        Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.symm.injective (h.trans hfix_inv.symm))⟩
      left_inv := fun x ↦ Fin.ext <| by
        have hcast : (⟨(ρ x.castSucc).val,
            Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.injective (h.trans hfix.symm))⟩ :
            Fin m).castSucc = ρ x.castSucc := Fin.ext rfl
        change (ρ.symm _).val = x.val
        rw [hcast, Equiv.symm_apply_apply]; rfl
      right_inv := fun x ↦ Fin.ext <| by
        have hcast : (⟨(ρ.symm x.castSucc).val,
            Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x
              (ρ.symm.injective (h.trans hfix_inv.symm))⟩ :
            Fin m).castSucc = ρ.symm x.castSucc := Fin.ext rfl
        change (ρ _).val = x.val
        rw [hcast, Equiv.apply_symm_apply]; rfl
    })
  left_inv p := by
    rcases p with ⟨k, τ⟩
    have hk : (extendPermLast τ * Equiv.swap k (Fin.last m))⁻¹ (Fin.last m) = k := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      simp [Equiv.Perm.mul_apply]
    apply Prod.ext
    · exact hk
    · ext x
      change ((extendPermLast τ * Equiv.swap k (Fin.last m) *
        Equiv.swap ((extendPermLast τ * Equiv.swap k (Fin.last m))⁻¹ (Fin.last m)) (Fin.last m))
        x.castSucc).val = (τ x).val
      rw [hk, mul_assoc, Equiv.swap_mul_self, mul_one, extendPermLast_castSucc, Fin.val_castSucc]
  right_inv σ := by
    dsimp only
    suffices h : extendPermLast _ = σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m) by
      rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]
    ext z
    refine Fin.lastCases ?_ (fun y ↦ ?_) z
    · rw [extendPermLast_last]; simp [Equiv.Perm.mul_apply]
    · rw [extendPermLast_castSucc]; rfl
@[simp, grind =]
theorem permFiberEquiv_apply (m : ℕ) (p : Fin (m + 1) × Equiv.Perm (Fin m)) :
    permFiberEquiv m p = extendPermLast p.2 * Equiv.swap p.1 (Fin.last m) := rfl
@[simp, grind =]
theorem permFiberEquiv_symm_apply_fst (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    ((permFiberEquiv m).symm σ).1 = σ⁻¹ (Fin.last m) := rfl
@[simp, grind =]
theorem permFiberEquiv_symm_apply_snd_castSucc (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (x : Fin m) :
    (((permFiberEquiv m).symm σ).2 x).castSucc =
      (σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m)) x.castSucc :=
  Fin.ext rfl
end SmallSystems
section HandjaniJungreis
end HandjaniJungreis
section Counterexample
end Counterexample
end ProbabilityTheory
namespace SimpleGraph
section AldousGraph
@[expose]
def IsAldousGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ProbabilityTheory.SatisfiesAldousCondition G.edgeRate
@[simp, grind =]
theorem isAldousGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsAldousGraph ↔ G.ipSpectralGap = G.rwSpectralGap := by
  rw [IsAldousGraph, ProbabilityTheory.satisfiesAldousCondition_iff,
    ← G.ipSpectralGap_def, ← G.rwSpectralGap_def]
end AldousGraph
end SimpleGraph
end
end
end
section
local instance {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsMulApplyEqComp (Module.End R M) M := ⟨fun _ _ _ ↦ rfl⟩
local instance {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsOneApplyEqSelf (Module.End R M) M := ⟨fun _ ↦ rfl⟩
noncomputable section
open scoped InnerProductSpace
namespace ProbabilityTheory
section OctopusHelpers
end OctopusHelpers
end ProbabilityTheory
end
section
noncomputable section
open scoped InnerProductSpace
namespace ProbabilityTheory
section OctopusInequality
end OctopusInequality
section AldousConjecture
def kronReduceRate {m : ℕ} (q : Sym2 (Fin (m + 1)) → ℝ) (e : Sym2 (Fin m)) : ℝ :=
  q (e.map Fin.castSucc) +
    (∑ i : Fin m, q s(Fin.last m, i.castSucc))⁻¹ *
      Sym2.lift ⟨fun i j ↦ q s(Fin.last m, i.castSucc) * q s(Fin.last m, j.castSucc),
        fun _ _ ↦ mul_comm _ _⟩ e
@[simp, grind =]
theorem kronReduceRate_mk {m : ℕ} (q : Sym2 (Fin (m + 1)) → ℝ) (i j : Fin m) :
    kronReduceRate q s(i, j) = q s(i.castSucc, j.castSucc) +
      (∑ k : Fin m, q s(Fin.last m, k.castSucc))⁻¹ *
        (q s(Fin.last m, i.castSucc) * q s(Fin.last m, j.castSucc)) := rfl
end AldousConjecture
end ProbabilityTheory
namespace SimpleGraph
end SimpleGraph
end
end
end
section
namespace DaviesPort.Permutation
open Matrix DaviesMFHeis MFHeisGibbs ProbabilityTheory
variable {n : ℕ}
end DaviesPort.Permutation
end
section
section
open scoped Matrix InnerProductSpace
namespace SimpleGraph
section UniversalUpperBound
variable {V : Type*}
end UniversalUpperBound
section CompleteAndPathSpectra
variable {V : Type*}
end CompleteAndPathSpectra
end SimpleGraph
end
end
section
namespace DaviesPort.Permutation
open Matrix DaviesMFHeis MFHeisGibbs DaviesMissionPort
open scoped InnerProductSpace
private theorem swap_kms_adjoint {n : ℕ} (i j : Fin n) (β : ℝ) (X Y : Op n) :
    kmsInner β (swapOp i j * X * swapOp i j) Y =
      kmsInner β X (swapOp i j * Y * swapOp i j) := by
  let S := swapOp i j
  let R := rhoPow β (1 / 2) n
  have hS : Sᴴ = S := by
    change (permU (Equiv.swap i j))ᴴ = permU (Equiv.swap i j)
    rw [SpinSymmetry.permU_adjoint, Equiv.swap_inv]
  have hH : Commute (Hn n) S := (SpinSymmetry.permU_commutes_casimir (Equiv.swap i j)).symm.smul_left _
  have hRS : Commute R S := ((hH.smul_left _).exp_left).smul_left _
  change (R * (S * X * S)ᴴ * R * Y).trace = (R * Xᴴ * R * (S * Y * S)).trace
  calc
    _ = (S * (R * Xᴴ * R * S * Y)).trace := by
      simp only [conjTranspose_mul, hS, mul_assoc]
      rw [hRS.left_comm, hRS.symm.left_comm Y]
    _ = _ := by rw [Matrix.trace_mul_comm S]; simp only [mul_assoc]
set_option maxHeartbeats 1000000 in
theorem LSn_kms_symmetric {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (β : ℝ) (X Y : Op n) : kmsInner β (LSn G X) Y = kmsInner β X (LSn G Y) := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  change inner ℂ (LSn G X) Y = inner ℂ X (LSn G Y)
  simp only [LSn, LinearMap.sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right]
    apply congrArg (· - inner ℂ X Y)
    change kmsInner β _ _ = kmsInner β _ _
    simpa only [mul_assoc] using swap_kms_adjoint i j β X Y
  · simp
end DaviesPort.Permutation
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesMissionPort
open scoped InnerProductSpace MatrixOrder ComplexOrder
namespace PhaseDiagram.Interchange
variable {n : ℕ}
private theorem swap_star (i j : Fin n) : (swapOp i j)ᴴ = swapOp i j := by
  rw [swapOp, SpinSymmetry.permU_adjoint, Equiv.swap_inv]
theorem fixedSpace (X : Op n) : X ∈ Pn n ↔ X ∈ commSn n := by
  change _ ↔ X ∈ ⨅ _, _
  rw [Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, adL, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, sub_eq_zero]
  constructor
  · intro h π
    have all (i j : Fin n) (hne : i ≠ j) : Commute (swapOp i j) X := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact (h i j hlt).symm
      · change permU (Equiv.swap i j) * X = X * permU (Equiv.swap i j)
        simpa [swapOp, Equiv.swap_comm j i] using (h j i hgt).symm
    induction π using Equiv.Perm.swap_induction_on with
    | one =>
      have he : permU (1 : Equiv.Perm (Fin n)) = 1 := by
        ext x y
        simp [permU, Matrix.one_apply, funext_iff]
      simp [he]
    | swap_mul π i j hne ih =>
      rw [← SpinSymmetry.permU_mul]
      exact (all i j hne).mul_left ih
  · intro h i j _
    exact (h (Equiv.swap i j)).symm
private theorem commute_density (β : ℝ) (i j : Fin n) :
    Commute (rhoPow β (1 / 2) n) (swapOp i j) := by
  have h : Commute (Hn n) (swapOp i j) :=
    (SpinSymmetry.permU_commutes_casimir (Equiv.swap i j)).symm.smul_left _
  exact ((h.smul_left _).exp_left).smul_left _
private theorem swap_energy (β : ℝ) (X : Op n) (i j : Fin n) :
    (kmsInner β X (X - swapOp i j * X * (swapOp i j)ᴴ)).re =
      (1/2 : ℝ) * kmsNormSq β (X - swapOp i j * X * (swapOp i j)ᴴ) := by
  let S := swapOp i j
  let R := rhoPow β (1/2) n
  let A := S * X * S
  have hS : Sᴴ = S := swap_star i j
  have hSS : S * S = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (SpinSymmetry.permU_unitary (Equiv.swap i j))
    change S * Sᴴ = 1 at h
    rwa [hS] at h
  have hcomm : Commute R S := commute_density β i j
  have hform : kmsInner β A A = kmsInner β X X := by
    change (R * (S * X * S)ᴴ * R * (S * X * S)).trace = _
    simp only [conjTranspose_mul, hS, mul_assoc]
    rw [hcomm.left_comm, Matrix.trace_mul_comm S]
    simp only [mul_assoc]
    rw [hSS, mul_one, hcomm.symm.left_comm, ← mul_assoc S S, hSS, one_mul]
    simp only [kmsInner, mul_assoc, R]
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  rw [swap_star]
  change (inner ℂ X (X-A)).re = _ * (inner ℂ (X-A) (X-A)).re
  change inner ℂ A A = inner ℂ X X at hform
  simp only [inner_sub_left, inner_sub_right, Complex.sub_re, hform]
  have hsym : (inner ℂ A X).re = (inner ℂ X A).re := inner_re_symm (𝕜 := ℂ) A X
  rw [hsym]
  ring
theorem energy (β : ℝ) (X : Op n) : dirichlet β (LIP n) X =
    (1 / 2) * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      kmsNormSq β (X - swapOp i j * X * (swapOp i j)ᴴ) := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  change (inner ℂ X (-(LIP n X))).re = _
  simp only [LIP, LinearMap.neg_apply, neg_neg, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.id_apply, inner_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => swap_energy β X i j
end PhaseDiagram.Interchange
open PhaseDiagram.Interchange
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
def permutationInvariant (n : ℕ) : Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    where
  carrier := {X | ∀ (σ : Equiv.Perm (Fin n)) x y, X (x ∘ σ) (y ∘ σ) = X x y}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy σ x y := congrArg₂ (· + ·) (hx σ x y) (hy σ x y)
  smul_mem' c _ hX σ x y := congrArg (c * ·) (hX σ x y)
theorem commSn_eq_permutationInvariant (n : ℕ) : commSn n = permutationInvariant n := by
  apply Submodule.ext
  intro X
  simp only [commSn, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ σ, permU σ * X - X * permU σ = 0) ↔
    ∀ (σ : Equiv.Perm (Fin n)) x y, X (x ∘ σ) (y ∘ σ) = X x y
  simp only [sub_eq_zero]
  constructor
  · intro h σ x y
    have he := congr_fun₂ (h σ) x (y ∘ σ)
    simpa [SpinSymmetry.permU_mul_left, SpinSymmetry.permU_mul_right, Function.comp_assoc] using he
  · intro h σ
    ext x y
    simpa [SpinSymmetry.permU_mul_left, SpinSymmetry.permU_mul_right, Function.comp_assoc] using
      h σ x (y ∘ σ.symm)
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
private def bitPairs {n : ℕ} (x y : Fin n → Bool) (i : Fin n) : Bool × Bool := (x i, y i)
def entryProfile {n : ℕ} (x y : Fin n → Bool) : EntryProfile n :=
  ⟨fun p ↦ Fintype.card {i // bitPairs x y i = p}, by
    simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv (bitPairs x y)))⟩
theorem entryProfile_apply {n : ℕ} (x y : Fin n → Bool) (p : Bool × Bool) :
    (entryProfile x y).val p = (Finset.univ.filter fun i ↦ (x i, y i) = p).card := by
  change Fintype.card {i : Fin n // bitPairs x y i = p} = _
  exact Fintype.card_of_subtype _ (p := fun i ↦ bitPairs x y i = p) (by simp [bitPairs])
theorem entryProfile_eq_iff {n : ℕ} (x y z w : Fin n → Bool) :
    entryProfile x y = entryProfile z w ↔
      ∃ σ : Equiv.Perm (Fin n), x = z ∘ σ ∧ y = w ∘ σ := by
  classical
  constructor
  · intro h
    have he (p : Bool × Bool) : {i // bitPairs x y i = p} ≃ {i // bitPairs z w i = p} :=
      Fintype.equivOfCardEq (congrFun (congrArg Subtype.val h) p)
    exact ⟨Equiv.ofFiberEquiv he, funext (fun i ↦
      congrArg Prod.fst (Equiv.ofFiberEquiv_map he i).symm),
      funext (fun i ↦ congrArg Prod.snd (Equiv.ofFiberEquiv_map he i).symm)⟩
  · rintro ⟨σ, rfl, rfl⟩
    apply Subtype.ext
    funext p
    exact Fintype.card_congr (σ.subtypeEquiv (p := fun i ↦ bitPairs (z ∘ σ) (w ∘ σ) i = p)
      (q := fun i ↦ bitPairs z w i = p) (fun _ ↦ Iff.rfl))
theorem exists_entryProfile (n : ℕ) (c : EntryProfile n) :
    ∃ x y : Fin n → Bool, entryProfile x y = c := by
  classical
  let e : Fin n ≃ Σ p : Bool × Bool, Fin (c.val p) :=
    Fintype.equivOfCardEq (by simpa using c.property.symm)
  refine ⟨fun i ↦ (e i).1.1, fun i ↦ (e i).1.2, Subtype.ext (funext fun p ↦ ?_)⟩
  change Fintype.card {i : Fin n // (e i).1 = p} = c.val p
  have f : {i : Fin n // (e i).1 = p} ≃ Fin (c.val p) :=
    (e.subtypeEquiv (q := fun v ↦ v.1 = p) (fun _ ↦ Iff.rfl)).trans
      { toFun := fun v ↦ v.property ▸ v.val.2
        invFun := fun j ↦ ⟨⟨p, j⟩, rfl⟩
        left_inv := by rintro ⟨⟨p', j⟩, rfl⟩; rfl
        right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr f
noncomputable def invariantProfileEquiv (n : ℕ) :
    (EntryProfile n → ℂ) ≃ₗ[ℂ] permutationInvariant n := by
  classical
  let F : (EntryProfile n → ℂ) →ₗ[ℂ] permutationInvariant n :=
    { toFun := fun f ↦ ⟨fun x y ↦ f (entryProfile x y), fun σ x y ↦
        congrArg f ((entryProfile_eq_iff _ _ _ _).mpr ⟨σ, rfl, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    funext c
    obtain ⟨x, y, rfl⟩ := exists_entryProfile n c
    exact congr_fun₂ (congrArg Subtype.val h) x y
  · intro X
    choose x y hxy using exists_entryProfile n
    refine ⟨fun c ↦ X.val (x c) (y c), Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
    obtain ⟨σ, h, h'⟩ := (entryProfile_eq_iff _ _ _ _).mp (hxy (entryProfile a b))
    change X.val (x (entryProfile a b)) (y (entryProfile a b)) = X.val a b
    rw [h, h']
    exact X.property σ a b
theorem invariantProfileEquiv_apply (n : ℕ) (f : EntryProfile n → ℂ) (x y : Fin n → Bool) :
    (invariantProfileEquiv n f).val x y = f (entryProfile x y) := rfl
def profileWeight {n : ℕ} (c : EntryProfile n) : ℤ :=
  (c.val (false, true) : ℤ) - c.val (true, false)
private theorem profile_sum {n : ℕ} (c : EntryProfile n) :
    c.val (false, false) + c.val (false, true) + c.val (true, false) + c.val (true, true) = n := by
  have h := c.property
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  omega
private def profileOfFour (a b c d : ℕ) : Bool × Bool → ℕ
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d
private def weightProfileEquiv (n q : ℕ) :
    {c : EntryProfile n // profileWeight c = (q : ℤ)} ≃
      Σ r : Fin (n + 1), Fin (n + 1 - (q + 2 * (r : ℕ))) where
  toFun c := by
    let h := profile_sum c.val
    have hw := c.property
    dsimp only [profileWeight] at hw
    refine ⟨⟨c.val.val (true, false), by omega⟩, ⟨c.val.val (false, false), ?_⟩⟩
    change c.val.val (false, false) < n + 1 - (q + 2 * c.val.val (true, false))
    omega
  invFun rd := by
    let r := rd.1.val
    let a := rd.2.val
    have ha : a < n + 1 - (q + 2 * r) := rd.2.isLt
    refine ⟨⟨profileOfFour a (r + q) r (n - (a + 2 * r + q)), ?_⟩, ?_⟩
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, profileOfFour]
      omega
    · simp [profileWeight, profileOfFour]
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    have hw := c.property
    dsimp only [profileWeight] at hw
    have hs := profile_sum c.val
    obtain ⟨i, j⟩ := p
    cases i <;> cases j <;> dsimp only [profileOfFour] <;> omega
  right_inv rd := by cases rd; rfl
theorem card_weight_profiles (n q : ℕ) :
    Nat.card {c : EntryProfile n // profileWeight c = (q : ℤ)} =
      ∑ r : Fin (n + 1), (n + 1 - (q + 2 * (r : ℕ))) := by
  rw [Nat.card_congr (weightProfileEquiv n q), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp
theorem card_weight_profiles_succ (n q : ℕ) :
    Nat.card {c : EntryProfile n // profileWeight c = (q : ℤ)} =
      Nat.card {c : EntryProfile n // profileWeight c = ((q + 1 : ℕ) : ℤ)} +
        (Finset.univ.filter fun r : Fin (n + 1) ↦ q + 2 * (r : ℕ) ≤ n).card := by
  have hcard : (Finset.univ.filter fun r : Fin (n + 1) ↦ q + 2 * (r : ℕ) ≤ n).card =
      ∑ r : Fin (n + 1), (if q + 2 * (r : ℕ) ≤ n then 1 else 0) := by simp
  rw [card_weight_profiles, card_weight_profiles, hcard, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> omega
end DaviesPort.ScalarSector
end
section
namespace DaviesMissionPort
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace ComplexConjugate ComplexOrder
@[simp] private theorem adL_apply {d : Type} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ) :
    adL A X = A * X - X * A := rfl
private theorem adjoint_commutator {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    adL A ∘ₗ adL B - adL B ∘ₗ adL A =
      adL (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, adL_apply]
  noncomm_ring
private theorem adjoint_smul {d : Type} [Fintype d] [DecidableEq d] (c : ℂ) (A : Matrix d d ℂ) :
    adL (c • A) = c • adL A := by
  ext1 X
  simp only [LinearMap.smul_apply, adL_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private theorem cartesian_starRep (X Y Z : Module.End ℂ E)
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hz : Z.IsSymmetric)
    (hxy : X ∘ₗ Y - Y ∘ₗ X = Complex.I • Z)
    (hyz : Y ∘ₗ Z - Z ∘ₗ Y = Complex.I • X)
    (hzx : Z ∘ₗ X - X ∘ₗ Z = Complex.I • Y) :
    IsSl2StarRep Z (X + Complex.I • Y) (X - Complex.I • Y) where
  sz_isSymmetric := hz
  sp_adjoint_sm u v := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, inner_sub_right, inner_smul_right, Complex.conj_I, hx u v, hy u v]
    ring
  comm_sp_sm := by
    calc
      _ = (-2 * Complex.I) • (X ∘ₗ Y - Y ∘ₗ X) := by
        simp only [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_sub,
          LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hxy, smul_smul]; simp [mul_assoc]
  comm_sz_sp := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) - Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
  comm_sz_sm := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) + Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
private theorem variational_RankSpectrum_cartesian_casimir (X Y Z : Module.End ℂ E) :
    casimirOp Z (X + Complex.I • Y) (X - Complex.I • Y) = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  rw [casimirOp_def]
  simp only [sq, Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
  match_scalars <;> ring_nf
  simp
end
def downCount {n : ℕ} (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i ↦ b i = true).card
private theorem spinZ_diag {n : ℕ} (i : Fin n) :
    spinAt i 2 = diagonal (fun b ↦ (1 / 2 : ℂ) - if b i = true then 1 else 0) := by
  ext b t
  by_cases h : b = t
  · subst t
    cases he : b i <;> norm_num [spinAt,siteOp,pauli,he,Matrix.smul_apply]
  · by_cases ho : ∀ j ≠ i, b j = t j
    · have hi : b i ≠ t i := by
        intro he; apply h; funext j; by_cases hj : j = i
        · simpa [hj] using he
        · exact ho j hj
      simp [spinAt,siteOp,pauli,h,hi,Matrix.smul_apply]
    · simp [spinAt,siteOp,ho,h]
theorem magnetization_diagonal (n : ℕ) :
    Stot n 2 = diagonal (fun b ↦ (n : ℂ) / 2 - (downCount b : ℂ)) := by
  have hs : Stot n 2 = ∑ i, spinAt i 2 := by simp [Stot,spinAt_eq_half,Finset.smul_sum]
  ext b t
  by_cases he : b = t
  · subst t
    simp only [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_eq, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole, downCount]
    ring
  · simp [hs, Matrix.sum_apply, spinZ_diag, diagonal_apply_ne _ he]
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Op n) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Op n) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := adL (Stot n a)
theorem observableSl2StarRep (n : ℕ) :
    IsSl2StarRep (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) := by
  let J := fun a ↦ adL (Stot n a)
  have sym (a) : (J a).IsSymmetric := by
    intro A B
    change (B * 1 * (adL (Stot n a) A)ᴴ).trace =
      (adL (Stot n a) B * 1 * Aᴴ).trace
    simp only [adL_apply, mul_one, conjTranspose_sub, conjTranspose_mul,
      (Stot_isHermitian n a).eq, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    rw [← Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  obtain ⟨hxy, hyz, hzx⟩ := DaviesPort.Stot_commutators n
  exact cartesian_starRep (J 0) (J 1) (J 2) (sym 0) (sym 1) (sym 2)
    (by dsimp only [J]; rw [adjoint_commutator, hxy, adjoint_smul])
    (by dsimp only [J]; rw [adjoint_commutator, hyz, adjoint_smul])
    (by dsimp only [J]; rw [adjoint_commutator, hzx, adjoint_smul])
theorem physical_adjoint_casimir (n : ℕ) :
    casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) = (-2 : ℂ) • Lsu2 n := by
  rw [variational_RankSpectrum_cartesian_casimir, Lsu2, Finset.smul_sum, Fin.sum_univ_three]
  simp only [smul_smul, show (-2 : ℂ) * (-(1 / 2)) = 1 by norm_num, one_smul,
    pow_two, Module.End.mul_eq_comp,adjointAxis]
end DaviesMissionPort
end
section
namespace DaviesPort.ScalarSector
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis DaviesMissionPort Papers.arxiv_2607_21798
open scoped DaviesMissionPort.ObservableHilbert
private theorem adjoint_preserves_permutations (n : ℕ) (a : Fin 3)
    {X : Op n} (h : X ∈ permutationInvariant n) :
    adjointAxis n a X ∈ permutationInvariant n := by
  rw [← commSn_eq_permutationInvariant, commSn, Submodule.mem_iInf] at h ⊢
  intro π
  have hp : Commute (permU π) X := sub_eq_zero.mp (h π)
  have hs := SpinSymmetry.permU_commutes_Stot π a
  exact sub_eq_zero.mpr ((hs.mul_right hp).sub_right (hp.mul_right hs)).eq
noncomputable def invariantAxis (n : ℕ) (a : Fin 3) :
    Module.End ℂ (permutationInvariant n) :=
  (adjointAxis n a).restrict (fun _ h ↦ adjoint_preserves_permutations n a h)
theorem invariantSl2StarRep (n : ℕ) :
    IsSl2StarRep (invariantAxis n 2) (invariantAxis n 0 + Complex.I • invariantAxis n 1)
      (invariantAxis n 0 - Complex.I • invariantAxis n 1) := by
  let h := observableSl2StarRep n
  refine ⟨fun v w ↦ h.sz_isSymmetric v.val w.val, fun v w ↦ h.sp_adjoint_sm v.val w.val,
    ?_, ?_, ?_⟩
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sp_sm v.val)
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sz_sp v.val)
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sz_sm v.val)
private theorem count_down_eq_sum {n : ℕ} (x : Fin n → Bool) :
    (downCount x : ℤ) = ∑ i, if x i = true then (1 : ℤ) else 0 := by
  simp [downCount]
private theorem profile_weight_entry {n : ℕ} (x y : Fin n → Bool) :
    profileWeight (entryProfile x y) = (downCount y : ℤ) - downCount x := by
  have h (p : Bool × Bool) : ((entryProfile x y).val p : ℤ) =
      ∑ i, if (x i, y i) = p then (1 : ℤ) else 0 := by simp [entryProfile_apply]
  rw [profileWeight, h, h, count_down_eq_sum, count_down_eq_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp
theorem invariantAxis_z_apply (n : ℕ) (X : permutationInvariant n) (x y : Fin n → Bool) :
    (invariantAxis n 2 X).val x y = (profileWeight (entryProfile x y) : ℂ) * X.val x y := by
  change (Stot n 2 * X.val - X.val * Stot n 2) x y = _
  rw [ magnetization_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    profile_weight_entry]
  push_cast
  ring
noncomputable abbrev invariantMagneticSpace (n : ℕ) (q : ℤ) :=
  Module.End.eigenspace ((2 : ℂ) • invariantAxis n 2) (2 * (q : ℂ))
private theorem magnetic_mem_iff {n : ℕ} {q : ℤ} (X : permutationInvariant n) :
    X ∈ invariantMagneticSpace n q ↔
      ∀ x y, profileWeight (entryProfile x y) ≠ q → X.val x y = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro he x y hne
    have hh := congr_fun₂ (congrArg Subtype.val he) x y
    change 2 * ((invariantAxis n 2 X).val x y) = 2 * (q : ℂ) * X.val x y at hh
    rw [invariantAxis_z_apply] at hh
    have h : ((profileWeight (entryProfile x y) : ℂ) - q) * X.val x y = 0 := by
      linear_combination hh / 2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
  · intro h
    apply Subtype.ext
    ext x y
    change 2 * ((invariantAxis n 2 X).val x y) = 2 * (q : ℂ) * X.val x y
    rw [invariantAxis_z_apply]
    by_cases he : profileWeight (entryProfile x y) = q
    · rw [he, mul_assoc]
    · simp [h x y he]
private noncomputable def weightOrbitMap (n : ℕ) (q : ℤ) :
    ({c : EntryProfile n // profileWeight c = q} → ℂ) →ₗ[ℂ] invariantMagneticSpace n q where
  toFun f := by
    classical
    let F (c : EntryProfile n) := if h : profileWeight c = q then f ⟨c, h⟩ else 0
    refine ⟨invariantProfileEquiv n F, (magnetic_mem_iff _).mpr ?_⟩
    intro x y h
    simp [invariantProfileEquiv_apply, F, h]
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    change (if h : profileWeight (entryProfile x y) = q then (f + g) ⟨_, h⟩ else 0) = _
    by_cases he : profileWeight (entryProfile x y) = q <;> simp [he, invariantProfileEquiv_apply]
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    change (if h : profileWeight (entryProfile x y) = q then (c • f) ⟨_, h⟩ else 0) = _
    by_cases he : profileWeight (entryProfile x y) = q <;> simp [he, invariantProfileEquiv_apply]
theorem finrank_invariantMagneticSpace (n : ℕ) (q : ℤ) :
    Module.finrank ℂ (invariantMagneticSpace n q) =
      Nat.card {c : EntryProfile n // profileWeight c = q} := by
  classical
  let W := {c : EntryProfile n // profileWeight c = q}
  let : Fintype W := Fintype.ofFinite W
  have hb : Function.Bijective (weightOrbitMap n q) := by
    constructor
    · intro f g he
      funext c
      obtain ⟨x, y, hxy⟩ := exists_entryProfile n c.val
      have h := congr_fun₂ (congrArg (fun v : invariantMagneticSpace n q ↦ v.val.val) he) x y
      change (if hh : profileWeight (entryProfile x y) = q then f ⟨_, hh⟩ else 0) =
        (if hh : profileWeight (entryProfile x y) = q then g ⟨_, hh⟩ else 0) at h
      simpa [hxy, c.property] using h
    · intro X
      let f := (invariantProfileEquiv n).symm X.val
      refine ⟨fun c ↦ f c.val, Subtype.ext (Subtype.ext (Matrix.ext fun x y ↦ ?_))⟩
      have he : f (entryProfile x y) = X.val.val x y := by
        exact (invariantProfileEquiv_apply n f x y).symm.trans
          (congr_fun₂ (congrArg Subtype.val ((invariantProfileEquiv n).apply_symm_apply X.val)) x y)
      change (if h : profileWeight (entryProfile x y) = q then f (entryProfile x y) else 0) = _
      by_cases hh : profileWeight (entryProfile x y) = q
      · simpa [hh] using he
      · simp [hh, (magnetic_mem_iff X.val).mp X.property x y hh]
  rw [← (LinearEquiv.ofBijective _ hb).finrank_eq]
  change Module.finrank ℂ (W → ℂ) = Nat.card W
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
noncomputable abbrev invariantTensorSector (n l : ℕ) (q : ℤ) :=
  sector (invariantAxis n 2) (invariantAxis n 0 + Complex.I • invariantAxis n 1)
    (invariantAxis n 0 - Complex.I • invariantAxis n 1) (2 * l) (2 * q)
private theorem count_rank_support (n : ℕ+) (l : ℕ) :
    (Finset.univ.filter fun r : Fin ((n : ℕ) + 1) ↦ l + 2 * (r : ℕ) ≤ n).card =
      Fintype.card {u : SpinLevel n // l ≤ twiceSectorSpin n u} := by
  let e : {r : Fin ((n : ℕ) + 1) // l + 2 * (r : ℕ) ≤ n} ≃
      {u : SpinLevel n // l ≤ twiceSectorSpin n u} :=
    { toFun := fun r ↦ ⟨⟨r.val.val, by have h := r.property; omega⟩, by
        have h := r.property
        have he := twiceSectorSpin_add n ⟨r.val.val, by omega⟩
        dsimp only at he
        omega⟩
      invFun := fun u ↦ ⟨⟨u.val.val, by have h := u.val.isLt; omega⟩, by
        change l + 2 * u.val.val ≤ (n : ℕ)
        have h := twiceSectorSpin_add n u.val
        have hl := u.property
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_subtype _).symm.trans (Fintype.card_congr e)
theorem finrank_invariantTensorSector_top (n : ℕ+) (l : ℕ) :
    Module.finrank ℂ (invariantTensorSector n l l) =
      Fintype.card {u : SpinLevel n // l ≤ twiceSectorSpin n u} := by
  have h := (invariantSl2StarRep n).finrank_sector_top_add_finrank_eigenspace (2 * l)
  have hp : (((2 * l : ℕ) : ℂ) + 2) = 2 * (((l + 1 : ℕ) : ℤ) : ℂ) := by push_cast; ring
  have hq : ((2 * l : ℕ) : ℂ) = 2 * ((l : ℤ) : ℂ) := by push_cast; rfl
  rw [hp, hq, finrank_invariantMagneticSpace, finrank_invariantMagneticSpace] at h
  have hd := card_weight_profiles_succ n l
  rw [count_rank_support] at hd
  dsimp only [invariantTensorSector]
  push_cast at h hd ⊢
  omega
theorem finrank_scalar_orbits (n : ℕ+) :
    Module.finrank ℂ (Asec n 0) = Fintype.card (SpinLevel n) := by
  let Z := invariantAxis n 2
  let P := invariantAxis n 0 + Complex.I • invariantAxis n 1
  let M := invariantAxis n 0 - Complex.I • invariantAxis n 1
  have hmap : (casimirSector Z P M 0).map (permutationInvariant n).subtype = Asec n 0 := by
    ext X
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨by rw [commSn_eq_permutationInvariant]; exact w.property, ?_⟩
      have h := congrArg Subtype.val (mem_casimirSector_iff.mp hw)
      change (casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
        (adjointAxis n 0 - Complex.I • adjointAxis n 1)) w.val = casimirEigenvalue 0 • w.val at h
      rw [physical_adjoint_casimir] at h
      simpa [SetLike.mem_coe,LinearMap.mem_ker,casimirEigenvalue_def] using h
    · rintro ⟨hperm, hcas⟩
      rw [commSn_eq_permutationInvariant] at hperm
      let w : permutationInvariant n := ⟨X, hperm⟩
      refine ⟨w, mem_casimirSector_iff.mpr (Subtype.ext ?_), rfl⟩
      change (casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
        (adjointAxis n 0 - Complex.I • adjointAxis n 1)) X = casimirEigenvalue 0 • X
      rw [physical_adjoint_casimir]
      simpa [SetLike.mem_coe,LinearMap.mem_ker,casimirEigenvalue_def] using hcas
  rw [← hmap, Submodule.finrank_map_subtype_eq, (invariantSl2StarRep n).finrank_casimirSector_eq]
  simpa [Z,P,M,invariantTensorSector] using finrank_invariantTensorSector_top n 0
end DaviesPort.ScalarSector
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
open scoped ComplexOrder
private theorem spin_nonneg {n : ℕ} (s : spins n) : 0 ≤ (s : ℝ) := by
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp s.property
  have : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  have h : (2 : ℝ) * k ≤ n := by exact_mod_cast this
  linarith
theorem spin_proj_mul (n : ℕ) (s t : spins n) :
    Pi n s * Pi n t = if s = t then Pi n s else 0 := by
  classical
  by_cases h : s = t
  · subst t
    rw [if_pos rfl, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
      ((S2tot n).finite_real_spectrum.continuousOn _)]
    apply cfc_congr
    intro x hx
    by_cases he : x = s.val * (s.val + 1) <;> simp [he]
  · rw [if_neg h]
    apply Pi_mul_Pi_of_ne
    intro e
    have hz : (s.val-t.val) * (s.val+t.val+1) = 0 := by nlinarith
    have hp : 0 < s.val+t.val+1 := by linarith [spin_nonneg s, spin_nonneg t]
    exact h (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')))
end DaviesPort.ScalarSector
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
private theorem sum_consecutive_pairs {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (∑ u, ∑ v, if v.val = u.val + 1 then f u v else 0) =
      ∑ i : Fin N, f i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have hz : (∑ v : Fin (N + 1), if v.val = (Fin.last N).val + 1 then f (Fin.last N) v else 0) = 0 :=
    sum_eq_zero fun v _ ↦ if_neg (by have := v.isLt; simp only [Fin.val_last]; omega)
  rw [hz, add_zero]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single i.succ]
  · simp
  · intro j _ hj
    exact if_neg (fun h ↦ hj (Fin.ext h))
  · simp
theorem path_sum_adjacent {N : ℕ} (T : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hT : ∀ u v, u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → T u v = 0) :
    (∑ u, ∑ v, T u v) = (∑ i : Fin N, T i.castSucc i.succ) + ∑ i : Fin N, T i.succ i.castSucc := by
  have hsplit (u v : Fin (N + 1)) : T u v =
      (if v.val = u.val + 1 then T u v else 0) + (if u.val = v.val + 1 then T u v else 0) := by
    by_cases h₁ : v.val = u.val + 1
    · have h₂ : u.val ≠ v.val + 1 := by omega
      rw [if_neg h₂, if_pos h₁, add_zero]
    by_cases h₂ : u.val = v.val + 1
    · rw [if_neg h₁, if_pos h₂, zero_add]
    simp only [if_neg h₁, if_neg h₂, add_zero, hT u v h₂ h₁]
  trans ∑ u, ∑ v, ((if v.val = u.val + 1 then T u v else 0) +
    (if u.val = v.val + 1 then T u v else 0))
  · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ hsplit u v
  simp only [sum_add_distrib]
  rw [sum_consecutive_pairs, Finset.sum_comm (f := fun u v : Fin (N + 1) ↦
    if u.val = v.val + 1 then T u v else 0), sum_consecutive_pairs]
private def edgeIndicator {N : ℕ} (i : Fin N) (x : Fin (N + 1)) : ℝ :=
  if i.castSucc < x then 1 else 0
private theorem path_telescope {N : ℕ} (g : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    ∑ i, edgeIndicator i x * (g i.succ - g i.castSucc) = g x - g 0 := by
  induction x using Fin.induction with
  | zero => simp [edgeIndicator]
  | succ i ih =>
    have hstep (j : Fin N) : edgeIndicator j i.succ = edgeIndicator j i.castSucc +
        if j = i then 1 else 0 := by
      simp only [edgeIndicator, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [h.not_ge, h.not_gt, h.ne']
    simp_rw [hstep, add_mul, sum_add_distrib]
    rw [ih]
    simp [ite_mul]
private theorem path_partition {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) :
    (∑ u ∈ Iic i.castSucc, p u) + (∑ u ∈ Ici i.succ, p u) = ∑ u, p u := by
  rw [← sum_union]
  · congr 1
    ext u
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    change u.val ≤ i.val ∨ i.val + 1 ≤ u.val
    omega
  · apply disjoint_left.mpr
    intro u hl hr
    have h₁ := mem_Iic.mp hl
    have h₂ := mem_Ici.mp hr
    exact (not_le_of_gt Fin.castSucc_lt_succ) (h₂.trans h₁)
private theorem path_median {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) :
    ∃ m : Fin (N + 1), ∀ i : Fin N,
      (i.castSucc < m →
        ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc →
        ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u) := by
  classical
  let A := univ.filter fun x : Fin (N + 1) ↦ 1 / 2 ≤ ∑ u ∈ Iic x, p u
  have hlast : (Iic (Fin.last N)) = univ := by ext u; simp [Fin.le_last]
  have hA : A.Nonempty := ⟨Fin.last N, mem_filter.mpr ⟨mem_univ _, by rw [hlast, hnorm]; norm_num⟩⟩
  let m := A.min' hA
  have hm : 1 / 2 ≤ ∑ u ∈ Iic m, p u := (mem_filter.mp (A.min'_mem hA)).2
  refine ⟨m, fun i ↦ ?_⟩
  have hpart := (path_partition p i).trans hnorm
  constructor
  · intro hlt
    have hn : i.castSucc ∉ A := fun h ↦ hlt.not_ge (A.min'_le _ h)
    have hh : ∑ u ∈ Iic i.castSucc, p u < 1 / 2 :=
      lt_of_not_ge (fun h ↦ hn (mem_filter.mpr ⟨mem_univ _, h⟩))
    linarith
  · intro hle
    have hh := sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hle) (fun u _ _ ↦ hp u)
    linarith only [hh, hpart, hm]
private theorem path_anchored_sum {N : ℕ} (p g : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    ∑ x, p x * (g x - g m) =
      ∑ i : Fin N, (∑ x, p x * (edgeIndicator i x - edgeIndicator i m)) *
        (g i.succ - g i.castSucc) := by
  calc
    _ = ∑ x, ∑ i : Fin N, p x * (edgeIndicator i x - edgeIndicator i m) *
        (g i.succ - g i.castSucc) := by
      apply sum_congr rfl
      intro x _
      simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, path_telescope]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]
private theorem path_coefficient {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) (m : Fin (N + 1)) (i : Fin N)
    (hm : (i.castSucc < m → ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc → ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u)) :
    |∑ x, p x * (edgeIndicator i x - edgeIndicator i m)| =
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := by
  have hset : univ.filter (fun x : Fin (N + 1) ↦ i.castSucc < x) = Ici i.succ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    change i.val < x.val ↔ i.val + 1 ≤ x.val
    omega
  have hright : (∑ x, p x * edgeIndicator i x) = ∑ u ∈ Ici i.succ, p u := by
    simp only [edgeIndicator, mul_ite, mul_one, mul_zero, ← sum_filter, hset]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hright, hnorm]
  have hpart := (path_partition p i).trans hnorm
  rcases lt_or_ge i.castSucc m with h | h
  · rw [edgeIndicator, if_pos h, one_mul, min_eq_left (hm.1 h)]
    have hh := sum_nonneg (s := Iic i.castSucc) (fun u _ ↦ hp u)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [edgeIndicator, if_neg (not_lt_of_ge h), mul_zero, sub_zero,
      abs_of_nonneg (sum_nonneg fun u _ ↦ hp u), min_eq_right (hm.2 h)]
theorem path_dirichlet_cheeger {N : ℕ} (p : Fin (N + 1) → ℝ) (c : Fin N → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hnorm : ∑ u, p u = 1) (hc : ∀ i, 0 ≤ c i)
    {Φ B : ℝ} (hΦ : 0 ≤ Φ) (hB : 0 ≤ B)
    (hcut : ∀ i : Fin N, Φ * min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) ≤ c i)
    (hdeg : ∀ u : Fin (N + 1),
      (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) ≤ B * p u)
    (f : Fin (N + 1) → ℝ) :
    Φ ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * B * ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2 := by
  obtain ⟨m, hm⟩ := path_median hp hnorm
  let g := fun u ↦ f u - f m
  let S := ∑ u, p u * (g u) ^ 2
  let E := ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2
  let K (i : Fin N) := ∑ x, p x * (edgeIndicator i x - edgeIndicator i m)
  let d (i : Fin N) := g i.succ - g i.castSucc
  let b (i : Fin N) := g i.succ + g i.castSucc
  have hS : 0 ≤ S := sum_nonneg fun u _ ↦ mul_nonneg (hp u) (sq_nonneg _)
  have hE : 0 ≤ E := sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have he : (∑ i, c i * (d i) ^ 2) = E := by
    dsimp [E, d, g]
    simp only [sub_sub_sub_cancel_right]
  have hrepr : S = ∑ i, K i * (d i * b i) := by
    have h := path_anchored_sum p (fun x ↦ (g x) ^ 2) m
    have h0 : g m = 0 := sub_self _
    have hadd (i : Fin N) : g i.succ ^ 2 - g i.castSucc ^ 2 = d i * b i := by
      dsimp [d, b]
      ring
    simpa only [h0, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero,
      hadd, S, K] using h
  have hL : Φ * S ≤ ∑ i, c i * |d i| * |b i| := by
    rw [hrepr, mul_sum]
    apply sum_le_sum
    intro i _
    have kk := (path_coefficient hp hnorm m i (hm i))
    have hi : Φ * |K i| ≤ c i := by dsimp only [K]; rw [kk]; exact hcut i
    calc
      _ ≤ Φ * |K i * (d i * b i)| := mul_le_mul_of_nonneg_left (le_abs_self _) hΦ
      _ = (Φ * |K i|) * (|d i| * |b i|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ c i * |d i| * |b i| := by
        rw [mul_assoc (c i)]
        exact mul_le_mul_of_nonneg_right hi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsumB : (∑ i, c i * b i ^ 2) ≤ 2 * B * S := by
    have hpoint (i : Fin N) : b i ^ 2 ≤ 2 * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      dsimp [b]
      nlinarith only [sq_nonneg (g i.succ - g i.castSucc)]
    have hid (i : Fin N) :
        (∑ u, (if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2) =
          c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      have hf (u : Fin (N + 1)) : (if u = i.castSucc ∨ u = i.succ then c i else 0) =
          (if u = i.castSucc then c i else 0) + (if u = i.succ then c i else 0) := by
        have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
        by_cases hl : u = i.castSucc <;> by_cases hr : u = i.succ <;> simp_all
      simp only [hf, add_mul, ite_mul, zero_mul, sum_add_distrib]
      simp [mul_add]
    calc
      _ ≤ ∑ i, 2 * (c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2)) := by
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (hpoint i) (hc i)]
      _ = 2 * ∑ u, (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2 := by
        rw [← mul_sum]
        simp_rw [← hid, sum_mul]
        rw [sum_comm]
      _ ≤ 2 * ∑ u, B * p u * (g u) ^ 2 := by
        gcongr with u
        exact hdeg u
      _ = _ := by dsimp only [S]; simp only [mul_assoc, mul_sum]
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin N))
    (r := fun i ↦ c i * |d i| * |b i|) (f := fun i ↦ c i * (d i) ^ 2)
    (g := fun i ↦ c i * (b i) ^ 2) (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _))
    (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)) (by
      intro i _
      apply le_of_eq
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring)
  rw [he] at hCS
  have hfin : Φ ^ 2 * S ≤ 2 * B * E := by
    rcases hS.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = (Φ * S) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hΦ hS) hL 2
      _ ≤ _ := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumB hE
      _ = _ := by ring
  have hvar : (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤ S := by
    let μ := ∑ v, p v * f v
    have hh (a : ℝ) : ∑ u, p u * (f u - a) ^ 2 =
        (∑ u, p u * (f u) ^ 2) - 2 * a * μ + a ^ 2 := by
      have heq (u) : p u * (f u - a) ^ 2 =
          p u * (f u) ^ 2 - (2 * a) * (p u * f u) + a ^ 2 * p u := by ring
      simp only [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, mul_one, μ]
    change (∑ u, p u * (f u - μ) ^ 2) ≤ ∑ u, p u * (f u - f m) ^ 2
    rw [hh, hh]
    nlinarith only [sq_nonneg (μ - f m)]
  exact (mul_le_mul_of_nonneg_left hvar (sq_nonneg Φ)).trans hfin
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
variable {N : ℕ}
noncomputable def pathGeneratorNorm (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  univ.sup' univ_nonempty fun u ↦ ∑ v, |L u v|
noncomputable def pathPrefixConductance [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i : Fin N ↦
    p i.castSucc * L i.succ i.castSucc /
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
private theorem path_energy_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (p i.castSucc * L i.succ i.castSucc) * (f i.succ - f i.castSucc) ^ 2) =
      -(∑ u, p u * f u * ∑ v, L v u * f v) := by
  have hinc (u) : (∑ v, L v u * f v) = ∑ v, L v u * (f v - f u) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hcol, zero_mul, sub_zero]
  simp_rw [hinc, mul_sum]
  let T (u v) := p u * f u * (L v u * (f v - f u))
  have hed := path_sum_adjacent T (by
    intro u v h₁ h₂
    by_cases he : u = v
    · simp [T, he]
    · simp [T, hband u v he h₁ h₂])
  change _ = -(∑ u, ∑ v, T u v)
  rw [hed, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [T]
  linear_combination f i.succ * (f i.succ - f i.castSucc) * hrev i.castSucc i.succ
private theorem path_degree_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (u : Fin (N + 1)) :
    (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then p i.castSucc * L i.succ i.castSucc else 0) =
      p u * (-L u u) := by
  let T (a b) := if u = a ∧ a ≠ b then p a * L b a else 0
  have hedge := path_sum_adjacent T (by
    intro a b h₁ h₂
    by_cases e : a = b
    · simp [T, e]
    · simp [T, hband a b e h₁ h₂])
  have hrow (a) : (∑ b, T a b) = (if u = a then p a * (-L a a) else 0) := by
    by_cases h : u = a
    · have hsplit (b) : L b a = (if a ≠ b then L b a else 0) + (if a = b then L b a else 0) := by
        by_cases e : a = b <;> simp [e]
      have hsum := sum_congr (s₁ := univ) rfl (fun b _ ↦ hsplit b)
      simp only [sum_add_distrib, hcol, sum_ite_eq, mem_univ, ite_true] at hsum
      have hneg : (∑ b, if a ≠ b then L b a else 0) = -L a a := by linarith only [hsum]
      rw [← hneg, mul_sum]
      simp [T, h, mul_ite]
    · simp [T, h]
  simp only [hrow, sum_ite_eq, mem_univ, ite_true] at hedge
  rw [← sum_add_distrib] at hedge
  rw [hedge]
  apply sum_congr rfl
  intro i _
  have hlr : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
  simp only [T, hrev i.succ i.castSucc]
  by_cases he : u = i.castSucc <;> by_cases he' : u = i.succ <;> simp_all
theorem pathGenerator_poincare [NeZero N] (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    pathPrefixConductance L p ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * pathGeneratorNorm L * (-(∑ u, p u * f u * ∑ v, L v u * f v)) := by
  let c (i : Fin N) := p i.castSucc * L i.succ i.castSucc
  let t (i : Fin N) := min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
  let Φ := pathPrefixConductance L p
  let B := pathGeneratorNorm L
  have hc (i : Fin N) : 0 ≤ c i := mul_nonneg (hp _).le (hoff _ _ (ne_of_lt Fin.castSucc_lt_succ))
  have ht (i : Fin N) : 0 < t i := lt_min
    (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
    (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
  have hΦ : 0 ≤ Φ := le_inf' _ _ (fun i _ ↦ div_nonneg (hc i) (ht i).le)
  have hcut (i) : Φ * t i ≤ c i := (le_div_iff₀ (ht i)).mp
    (inf'_le (fun j : Fin N ↦ c j / t j) (mem_univ i))
  have hnormB (u) : -L u u ≤ B := calc
    _ ≤ |L u u| := neg_le_abs _
    _ ≤ ∑ v, |L u v| := single_le_sum (fun v _ ↦ abs_nonneg (L u v)) (mem_univ u)
    _ ≤ _ := le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ u)
  have hB : 0 ≤ B := (sum_nonneg (s := univ) (fun v _ ↦ abs_nonneg (L 0 v))).trans
    (le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ 0))
  have hCheeg := path_dirichlet_cheeger p c (fun u ↦ (hp u).le) hnorm hc hΦ hB hcut
    (fun u ↦ (path_degree_eq hcol hband hrev u).le.trans
      ((mul_le_mul_of_nonneg_left (hnormB u) (hp u).le).trans_eq (mul_comm ..))) f
  have henergy := path_energy_eq hcol hband hrev f
  rw [← henergy]
  exact hCheeg
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Finset
theorem pathGenerator_complex_bound {N : ℕ} [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v)
    (μ : ℂ) (hμ : μ ≠ 0) (x : Fin (N + 1) → ℂ) (hx : x ≠ 0)
    (he : ∀ u, ∑ v, (L u v : ℂ) * x v = μ * x u) :
    pathPrefixConductance L p ^ 2 / (2 * pathGeneratorNorm L) ≤ -μ.re := by
  classical
  let f (u) := x u / (p u : ℂ)
  have hpf (u) : (p u : ℂ) * f u = x u := mul_div_cancel₀ _ (by exact_mod_cast (hp u).ne')
  have hzero : ∑ u, x u = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hμ
    rw [mul_sum]
    simp_rw [← he, sum_comm (f := fun u v ↦ (L u v : ℂ) * x v), ← sum_mul,
      ← Complex.ofReal_sum, hcol, Complex.ofReal_zero, zero_mul, sum_const_zero]
  have center := hzero
  simp_rw [← hpf] at center
  have hR := congrArg Complex.re center
  have hI := congrArg Complex.im center
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hR
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at hI
  have back (u) : ∑ v, (L v u : ℂ) * f v = μ * f u := by
    have ht (v) : (L u v : ℂ) * x v = (p u : ℂ) * ((L v u : ℂ) * f v) := by
      rw [← hpf v, ← mul_assoc, ← mul_assoc, mul_comm (L u v : ℂ), ← Complex.ofReal_mul,
        ← hrev u v, Complex.ofReal_mul]
    have h := he u
    simp only [ht, ← mul_sum] at h
    rw [← hpf u, mul_left_comm] at h
    exact mul_left_cancel₀ (by exact_mod_cast (hp u).ne') h
  have br (u) := congrArg Complex.re (back u)
  have bi (u) := congrArg Complex.im (back u)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at br
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at bi
  let Q := fun (g : Fin (N+1) → ℝ) ↦ ∑ u, p u * g u ^ 2
  have obs := pathGenerator_poincare L p hp hnorm hcol hoff hband hrev
  have r := obs (fun u ↦ (f u).re)
  have i := obs (fun u ↦ (f u).im)
  simp only [hR, sub_zero, br] at r
  simp only [hI, sub_zero, bi] at i
  have energy :
      -(∑ u, p u * (f u).re * (μ.re * (f u).re - μ.im * (f u).im)) +
      -(∑ u, p u * (f u).im * (μ.re * (f u).im + μ.im * (f u).re)) =
      -μ.re * (Q (fun u ↦ (f u).re) + Q (fun u ↦ (f u).im)) := by
    simp only [Q, ← sum_neg_distrib, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have bound := add_le_add r i
  rw [← mul_add, ← mul_add, energy, ← mul_assoc] at bound
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  have hfu : f u ≠ 0 := div_ne_zero hu (by exact_mod_cast (hp u).ne')
  have hq : 0 < Q (fun v ↦ (f v).re) + Q (fun v ↦ (f v).im) := by
    simp only [Q, ← sum_add_distrib, ← mul_add]
    apply sum_pos' (fun v _ ↦ mul_nonneg (hp v).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine ⟨u, mem_univ _, mul_pos (hp u) ?_⟩
    simpa only [pow_two, Complex.normSq_apply] using Complex.normSq_pos.mpr hfu
  have hB : 0 < pathGeneratorNorm L := by
    by_contra! h
    have hz (a b) : L a b = 0 := by
      apply abs_nonpos_iff.mp
      exact (single_le_sum (fun j _ ↦ abs_nonneg (L a j)) (mem_univ b)).trans
        ((le_sup' (fun z ↦ ∑ j, |L z j|) (mem_univ a)).trans h)
    have hc := he u
    simp only [hz, Complex.ofReal_zero, zero_mul, sum_const_zero] at hc
    exact (mul_ne_zero hμ hu) hc.symm
  exact (div_le_iff₀ (mul_pos two_pos hB)).mpr
    ((le_of_mul_le_mul_right bound hq).trans_eq (mul_comm ..))
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
noncomputable def spinLogRatio (n β t : ℝ) : ℝ :=
  β * t / n + Real.log (n + 2 - t) - Real.log (n + 2 + t) +
    2 * (Real.log (t + 1) - Real.log (t - 1))
theorem hasDerivAt_spinLogRatio {n β t : ℝ} (hn : 0 < n) (ht : 1 < t) (htn : t ≤ n) :
    HasDerivAt (spinLogRatio n β)
      (β / n - 2 * (n + 2) / ((n + 2) ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1)) t := by
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have htp : 0 < t + 1 := by linarith
  have htm : 0 < t - 1 := by linarith
  have h := (((((hasDerivAt_id t).const_mul β).div_const n).add
    (((hasDerivAt_id t).const_sub (n + 2)).log hm.ne')).sub
    (((hasDerivAt_id t).const_add (n + 2)).log hp.ne')).add
    (((((hasDerivAt_id t).add_const 1).log htp.ne').sub
      (((hasDerivAt_id t).sub_const 1).log htm.ne')).const_mul 2)
  change HasDerivAt _ _ _ at h
  convert h using 1 <;> first | rfl | skip
  · simp only [id_eq, mul_one]
    rw [show (n + 2) ^ 2 - t ^ 2 = (n + 2 - t) * (n + 2 + t) by ring,
      show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
    field_simp
    ring
theorem deriv_spinLogRatio_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t ≤ n) :
    deriv (spinLogRatio n β) t ≤ (β - 2) / n - 1 / (n * Real.sqrt n) := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := by linarith
  let a := n + 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hta : t < a := by dsimp [a]; linarith
  have hden : 0 < a ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hta) (add_pos ha ht0)]
  have hdent : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have h₁ : 2 / a + 2 * t ^ 2 / a ^ 3 ≤ 2 * a / (a ^ 2 - t ^ 2) := by
    rw [le_div_iff₀ hden]
    field_simp
    nlinarith [sq_nonneg (t ^ 2)]
  have h₂ : 4 / t ^ 2 ≤ 4 / (t ^ 2 - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  have ha' : a ^ 3 ≤ 8 * n ^ 3 := by
    have hle : a ≤ 2 * n := by dsimp [a]; linarith
    calc
      _ ≤ (2 * n) ^ 3 := pow_le_pow_left₀ ha.le hle 3
      _ = _ := by ring
  have h₃ : t ^ 2 / (4 * n ^ 3) ≤ 2 * t ^ 2 / a ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg t)]
  let u := Real.sqrt n
  have hu : 0 < u := Real.sqrt_pos.mpr hn0
  have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
  have hu4 : 4 ≤ u := by nlinarith
  have h₄ : 2 / (n * u) ≤ t ^ 2 / (4 * n ^ 3) + 4 / t ^ 2 := by
    rw [← hsq]
    field_simp
    nlinarith only [sq_nonneg (t ^ 2 - 4 * u ^ 3)]
  have h₅ : 2 / n - 1 / (n * u) ≤ 2 / a := by
    rw [sub_le_iff_le_add]
    field_simp
    dsimp only [a]
    nlinarith [sq_nonneg (u - 2)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * a / (a ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  rw [sub_div]
  change _ ≤ β / n - 2 / n - 1 / (n * u)
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅
theorem log_spinProbability_sub_log (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    Real.log (spinProbability n β v) - Real.log (spinProbability n β u) =
      spinLogRatio n β (twiceSectorSpin n u + 2) := by
  let j := twiceSectorSpin n u
  let t : ℝ := j + 2
  let N : ℝ := n
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = j + 2 := by dsimp [j]; omega
  have hN : 2 * (v : ℕ) + (j + 2) = (n : ℕ) := by dsimp [j]; omega
  have hNr : (2 : ℝ) * (v : ℕ) + ((j : ℝ) + 2) = N := by dsimp only [N]; exact_mod_cast hN
  have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have htn : t ≤ N := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) v.val]
  let a : ℝ := spinSectorDimension (v.val + 1) j
  let b : ℝ := spinSectorDimension v.val (j + 2)
  have hp := spinProposal_balance v.val j
  change a * spinUpProposal (v.val + 1) j = b * spinDownProposal v.val (j + 2) at hp
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hp
  have hel : a * ((N + 2 - t) * (t + 1) ^ 2) = b * ((N + 2 + t) * (t - 1) ^ 2) := by
    have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (j : ℝ) + 2 + 1 ≠ 0 := by positivity
    field_simp at hp
    rw [← hNr]
    dsimp only [t]
    linear_combination 2 * hp
  have hA : 0 < N + 2 - t := by linarith
  have hB : 0 < N + 2 + t := by linarith
  have hC : 0 < t + 1 := by linarith
  have hD : 0 < t - 1 := by linarith
  have ha : 0 < a := by dsimp [a]; exact_mod_cast spinSectorDimension_pos _ _
  have hb : 0 < b := by dsimp [b]; exact_mod_cast spinSectorDimension_pos _ _
  have hlog := congrArg Real.log hel
  rw [Real.log_mul ha.ne' (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_mul hA.ne' (by positivity), Real.log_mul hB.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hz : 0 < ∑ i, spinGibbsWeight n β i :=
    Finset.sum_pos (fun i _ => spinGibbsWeight_pos n β i) Finset.univ_nonempty
  have hw := workingEnergy_spin_step n j
  unfold spinProbability
  rw [Real.log_div (spinGibbsWeight_pos n β v).ne' hz.ne',
    Real.log_div (spinGibbsWeight_pos n β u).ne' hz.ne']
  unfold spinGibbsWeight
  rw [hj, hu]
  change Real.log (b * Real.exp (-β * workingEnergy n (((j + 2 : ℕ) : ℝ) / 2))) - _ -
    (Real.log (a * Real.exp (-β * workingEnergy n ((j : ℝ) / 2))) - _) = spinLogRatio N β t
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  simp only [Nat.cast_add, Nat.cast_ofNat] at *
  unfold spinLogRatio
  have hmul : -β * workingEnergy n (((j : ℝ) + 2) / 2) + β * workingEnergy n ((j : ℝ) / 2) =
      β * t / N := by
    dsimp only [t, N]
    linear_combination -β * hw
  linarith only [hlog, hmul]
theorem spinLogRatio_step_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t + 2 ≤ n) :
    spinLogRatio n β (t + 2) ≤ spinLogRatio n β t +
      2 * ((β - 2) / n - 1 / (n * Real.sqrt n)) := by
  have hh (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
    hasDerivAt_spinLogRatio (β := β) (by linarith : 0 < n)
      (ht.trans_le hy.1) (hy.2.trans htn)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
    (fun y hy => (hh y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hh y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt)
  have hle := deriv_spinLogRatio_le (β := β) hn (ht.trans hc.1) (hc.2.le.trans htn)
  rw [he, show t + 2 - t = 2 by ring] at hle
  linarith only [hle]
theorem spinProbability_log_second_difference (n : ℕ+) (hn : 16 ≤ (n : ℕ)) (β : ℝ)
    (a b c : SpinLevel n) (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) :
    Real.log (spinProbability n β c) - Real.log (spinProbability n β b) ≤
      Real.log (spinProbability n β b) - Real.log (spinProbability n β a) +
        2 * ((β - 2) / n - 1 / ((n : ℝ) * Real.sqrt n)) := by
  have ha := twiceSectorSpin_add n a
  have hb := twiceSectorSpin_add n b
  have hc := twiceSectorSpin_add n c
  have h₁ : twiceSectorSpin n b = twiceSectorSpin n c + 2 := by omega
  have h₂ : twiceSectorSpin n c + 2 + 2 ≤ (n : ℕ) := by omega
  have h₃ : (1 : ℝ) < (twiceSectorSpin n c : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n c)]
  have h := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) h₃
    (by exact_mod_cast h₂)
  have hr := log_spinProbability_sub_log n β a b hab
  rw [h₁, Nat.cast_add, Nat.cast_ofNat] at hr
  linarith only [hr, log_spinProbability_sub_log n β b c hbc, h]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
open scoped Topology ContDiff
noncomputable def spinFreeEnergy (β x : ℝ) : ℝ :=
  -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2)
theorem continuous_spinFreeEnergy (β : ℝ) : Continuous (spinFreeEnergy β) := by
  unfold spinFreeEnergy
  fun_prop
private theorem spinFreeEnergy_deriv_log (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (spinFreeEnergy β)
      (-β / 2 * x + (Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have hplus : 0 < 1 + x := by linarith [hx.1]
  have hminus : 0 < 1 - x := by linarith [hx.2]
  have hp0 : (1 + x) / 2 ≠ 0 := by positivity
  have hp1 : (1 + x) / 2 ≠ 1 := by linarith
  have h := (((hasDerivAt_id x).pow 2).const_mul (-β / 4)).sub
    ((Real.hasDerivAt_binEntropy hp0 hp1).comp x (((hasDerivAt_id x).const_add 1).div_const 2))
  convert h using 1 <;> try rfl
  rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]
  rw [Real.log_div hplus.ne' (by norm_num), Real.log_div hminus.ne' (by norm_num)]
  simp
  ring
theorem deriv_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    deriv (spinFreeEnergy β) x = -β / 2 * x + Real.artanh x := by
  rw [(spinFreeEnergy_deriv_log β hx).deriv, Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  ring
private theorem spinFreeEnergy_deriv2_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (deriv (spinFreeEnergy β)) (-β / 2 + 1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul (-β / 2)).add
    (((((hasDerivAt_id x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2)
  have heq : deriv (spinFreeEnergy β) =ᶠ[𝓝 x] fun y =>
      -β / 2 * y + (Real.log (1 + y) - Real.log (1 - y)) / 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (spinFreeEnergy_deriv_log β hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp
    ring
theorem deriv2_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (spinFreeEnergy β) x = -β / 2 + 1 / (1 - x ^ 2) := by
  simpa [iteratedDeriv_succ] using (spinFreeEnergy_deriv2_at β hx).deriv
theorem strictMonoOn_curvature_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioo (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  rw [deriv2_spinFreeEnergy β hx', deriv2_spinFreeEnergy β hy']
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt
  · nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  · nlinarith [sq_lt_sq' (by linarith [hx.1]) hxy]
private theorem spinFreeEnergy_deriv_continuousOn (β : ℝ) :
    ContinuousOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
  intro y hy
  exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
theorem spinFreeEnergy_slope_trial {β : ℝ} (hβ : 0 < β) :
    0 < deriv (spinFreeEnergy β) (1 - Real.exp (-β)) := by
  have h : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < Real.exp (-β) := Real.exp_pos _
  have hx : 1 - Real.exp (-β) ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  rw [(spinFreeEnergy_deriv_log β hx).deriv]
  rw [show 1 - (1 - Real.exp (-β)) = Real.exp (-β) by ring, Real.log_exp]
  have hl : 0 < Real.log (1 + (1 - Real.exp (-β))) := Real.log_pos (by linarith)
  nlinarith [mul_pos hβ hp]
private theorem spinFreeEnergy_low_temperature_data {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)),
      (deriv (spinFreeEnergy β) m = 0 ∧ 0 < iteratedDeriv 2 (spinFreeEnergy β) m ∧
        ∀ x ∈ Icc 0 1, x ≠ m → spinFreeEnergy β m < spinFreeEnergy β x) ∧
        (∃ a ∈ Ioo (0 : ℝ) 1, deriv (spinFreeEnergy β) a < 0 ∧
          0 < iteratedDeriv 2 (spinFreeEnergy β) a) ∧ Real.sqrt (1 - 2 / β) < m ∧
          ∀ x ∈ Ioo 0 m, deriv (spinFreeEnergy β) x < 0 := by
  let t := Real.sqrt (1 - 2 / β)
  let r := 1 - Real.exp (-β)
  let f := spinFreeEnergy β
  have hβp : 0 < β := by linarith
  have ha : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβp).mpr hβ)
  have ht0 : 0 < t := Real.sqrt_pos.mpr ha
  have htsq : t ^ 2 = 1 - 2 / β := Real.sq_sqrt ha.le
  have ht1 : t < 1 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hβp]
  have hr0 : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht : t ∈ Ico 0 1 := ⟨ht0.le, ht1⟩
  have hcurv : iteratedDeriv 2 f t = 0 := by
    rw [deriv2_spinFreeEnergy β ⟨by linarith, ht1⟩, htsq]
    field_simp
    ring
  have hD0 : deriv f 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  have hc := spinFreeEnergy_deriv_continuousOn β
  have hd_eq {x : ℝ} : deriv (deriv f) x = iteratedDeriv 2 f x := by
    simp [iteratedDeriv_succ]
  have hleft : StrictAntiOn (deriv f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht1⟩)
    intro x hx
    rw [interior_Icc] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ⟨hx.1.le, hx.2.trans ht1⟩ ht hx.2
  have hright : StrictMonoOn (deriv f) (Ico t 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ht0.le.trans hx.1.le, hx.2⟩ hx.1
  have hDt : deriv f t < 0 := (hleft ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0).trans_eq hD0
  have hDr : 0 < deriv f r := spinFreeEnergy_slope_trial hβp
  have htr : t < r := by
    by_contra! hrt
    have := hleft ⟨le_rfl, ht0.le⟩ ⟨hr0.le, hrt⟩ hr0
    linarith
  have hct : ContinuousOn (deriv f) (Icc t r) :=
    hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2.trans_lt hr1⟩
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc htr.le hct ⟨hDt.le, hDr.le⟩
  have htm : t < m := lt_of_le_of_ne hm.1 (fun h => by rw [← h] at hm0; linarith)
  have hmr : m < r := lt_of_le_of_ne hm.2 (fun h => by rw [h] at hm0; linarith)
  have hm1 := hmr.trans hr1
  have hmp := ht0.trans htm
  have hneg : StrictAntiOn f (Icc 0 m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
  have hpos : StrictMonoOn f (Icc m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hm0.symm.trans_lt (hright ⟨htm.le, hm1⟩ ⟨(htm.trans hx.1).le, hx.2⟩ hx.1)
  refine ⟨m, ⟨hmp, hmr⟩, ⟨hm0, ?_, ?_⟩, ?_, htm, ?_⟩
  · rw [← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨hmp.le, hm1⟩ htm
  · intro x hx hxm
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · exact hneg ⟨hx.1, hlt.le⟩ ⟨hmp.le, le_rfl⟩ hlt
    · exact hpos ⟨le_rfl, hm1.le⟩ ⟨hgt.le, hx.2⟩ hgt
  · obtain ⟨a, hta, ham⟩ := exists_between htm
    have ha0 := ht0.trans hta
    have ha1 := ham.trans hm1
    refine ⟨a, ⟨ha0, ha1⟩, ?_, ?_⟩
    · exact (hright ⟨hta.le, ha1⟩ ⟨htm.le, hm1⟩ ham).trans_eq hm0
    · rw [← hcurv]
      exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ha0.le, ha1⟩ hta
  · intro x hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
private theorem spinFreeEnergy_slope_on_left {β a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : deriv (spinFreeEnergy β) a < 0) :
    ∃ d > 0, ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  have hcon : ConvexOn ℝ (Ico 0 1) (deriv (spinFreeEnergy β)) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) (spinFreeEnergy_deriv_continuousOn β)
    · intro y hy
      rw [interior_Ico] at hy
      exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ico]
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn.mono Ioo_subset_Ico_self
  have hzero : deriv (spinFreeEnergy β) 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  refine ⟨-deriv (spinFreeEnergy β) a / a, div_pos (neg_pos.mpr hs) ha.1, ?_⟩
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [hzero]
  have hh := hcon.secant_mono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1, hy.2.trans_lt ha.2⟩
    ⟨ha.1.le, ha.2⟩ hy0.ne' ha.1.ne' hy.2
  rw [hzero, sub_zero, sub_zero, sub_zero, sub_zero, div_le_iff₀ hy0] at hh
  simpa [neg_div] using hh
theorem exists_spinFreeEnergy_drift_cut {β : ℝ} (hβ : 2 < β) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ d > 0, 0 < iteratedDeriv 2 (spinFreeEnergy β) a ∧
      ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  obtain ⟨_, _, _, ⟨a, ha, hs, hc⟩, _⟩ := spinFreeEnergy_low_temperature_data hβ
  obtain ⟨d, hd, h⟩ := spinFreeEnergy_slope_on_left ha hs
  exact ⟨a, ha, d, hd, hc, h⟩
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
theorem spinLogRatio_left {β n a d t : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n) (ht : 1 < t)
    (ha : a < 1) (hd : 0 < d) (hcut : t / (n + 2) ≤ a)
    (hdrift : ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y) :
    min d 1 / Real.sqrt n ≤ spinLogRatio n β t := by
  let x := t / (n + 2)
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n + 2 := by linarith
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := div_pos ht0 hn2
  have hx1 : x < 1 := hcut.trans_lt ha
  have htm : 0 < t - 1 := by linarith
  have htp : 0 < t + 1 := by linarith
  have htn : t < n + 2 := (div_lt_one hn2).mp hx1
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have hx : x ∈ Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hform : 2 * Real.artanh x = Real.log (n + 2 + t) - Real.log (n + 2 - t) := by
    rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩]
    have he : (1 + x) / (1 - x) = (n + 2 + t) / (n + 2 - t) := by
      dsimp [x]
      field_simp
    rw [he, Real.log_div hp.ne' hm.ne']
    ring
  have hphys := hdrift x ⟨hx0.le, hcut⟩
  rw [deriv_spinFreeEnergy β hx] at hphys
  have htemp : β * x ≤ β * t / n := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht0.le hn0 (by linarith)) hβ
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos htp htm)
  rw [Real.log_div htp.ne' htm.ne', inv_div] at hlog
  have hpoly : 2 / t ≤ 2 * (Real.log (t + 1) - Real.log (t - 1)) := by
    have hq : 1 / t ≤ 1 - (t - 1) / (t + 1) := by
      field_simp
      linarith
    linear_combination 2 * hq + 2 * hlog
  have hlarge : d * t / n ≤ 2 * d * x := by
    dsimp only [x]
    field_simp
    linarith only [hn]
  have hu : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsq := Real.sq_sqrt hn0.le
  have hscale : min d 1 / Real.sqrt n ≤ d * t / n + 2 / t := by
    rcases le_or_gt t (Real.sqrt n) with h | h
    · have hh : min d 1 / Real.sqrt n ≤ 1 / t :=
        div_le_div₀ (by norm_num) (min_le_right _ _) ht0 h
      linear_combination hh + (div_nonneg (mul_nonneg hd.le ht0.le) hn0.le) +
        (div_nonneg zero_le_one ht0.le)
    · have hh : min d 1 / Real.sqrt n ≤ d * t / n := by
        calc
          _ ≤ d / Real.sqrt n := div_le_div_of_nonneg_right (min_le_left _ _) hu.le
          _ = d * Real.sqrt n / n := by field_simp; nlinarith only [hsq]
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.le hd.le) hn0.le
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
  unfold spinLogRatio
  linarith only [hscale, hlarge, hpoly, hphys, hform, htemp]
private theorem spinLogRatio_right_deriv {β n a t H : ℝ} (hn : 2 ≤ n)
    (ht : 1 < t) (htn : t ≤ n) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hcut : a ≤ t / (n + 2)) (hH : 0 < H) (hdef : β + H = 2 / (1 - a ^ 2))
    (hsize : 4 * β ≤ H * n) : deriv (spinLogRatio n β) t ≤ -H / (4 * n) := by
  have hn0 : 0 < n := by linarith
  let A := n + 2
  have hA : 0 < A := by dsimp [A]; linarith
  have htA : t < A := by dsimp [A]; linarith
  have ht0 : 0 < t := by linarith
  have hgap : 0 < 1 - a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < 1 + a by linarith [ha.1])]
  have hmat : 0 < A ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr htA) (add_pos hA ht0)]
  have hc : a * A ≤ t := (le_div_iff₀ hA).mp hcut
  have hmain : (β + H) / A ≤ 2 * A / (A ^ 2 - t ^ 2) := by
    rw [hdef, div_div, div_le_div_iff₀ (mul_pos hgap hA) hmat]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg ha.1.le hA.le) hc 2]
  have hd : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have hbase : β / n - (β + H) / A ≤ -H / (4 * n) := by
    field_simp
    dsimp only [A]
    nlinarith only [hsize, mul_nonneg hH.le (sub_nonneg.mpr hn)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * A / (A ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  linarith only [hbase, hmain, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd.le]
theorem exists_low_temperature_logRatio_drift {β : ℝ} (hβ : 2 < β) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  obtain ⟨a, ha, d, hd, hcurv, hdrift⟩ := exists_spinFreeEnergy_drift_cut hβ
  have hβp : 0 < β := by linarith
  let H := 2 / (1 - a ^ 2) - β
  have hH : 0 < H := by
    dsimp [H]
    rw [deriv2_spinFreeEnergy β ⟨by linarith [ha.1], ha.2⟩] at hcurv
    linear_combination 2 * hcurv
  have hdef : β + H = 2 / (1 - a ^ 2) := by dsimp [H]; ring
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * β / H)
  let c := min (min d 1) (H / 2)
  have hc : 0 < c := lt_min (lt_min hd zero_lt_one) (by positivity)
  refine ⟨c, hc, max 2 K, ?_⟩
  intro n hn t ht htn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsize : 4 * β ≤ H * n := by
    have h := (div_le_iff₀ hH).mp (hK.trans hKn)
    linarith only [h]
  have hn0 : 0 < (n : ℝ) := by linarith
  by_cases hcut : t / (n + 2 : ℝ) ≤ a
  · exact Or.inl ((div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (spinLogRatio_left hβp.le hn2 ht ha.2 hd hcut hdrift))
  · right
    have hda (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
      hasDerivAt_spinLogRatio (β := β) hn0 (ht.trans_le hy.1) (hy.2.trans htn)
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
      (fun z hz => (hda z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hda z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
    have hyc : a ≤ y / (n + 2 : ℝ) := (le_of_not_ge hcut).trans
      (div_le_div_of_nonneg_right hy.1.le (by positivity))
    have hle := spinLogRatio_right_deriv hn2 (ht.trans hy.1) (hy.2.le.trans htn)
      ha hyc hH hdef hsize
    rw [he, show t + 2 - t = 2 by ring] at hle
    have hch : c / (n : ℝ) ≤ (H / 2) / n :=
      div_le_div_of_nonneg_right (min_le_right _ _) hn0.le
    have hh : 2 * (-H / (4 * n)) = -((H / 2) / (n : ℝ)) := by ring
    linarith only [hle, hch, hh]
private theorem exists_noncritical_logRatio_drift {β : ℝ} (hβ : β ≠ 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  rcases lt_or_gt_of_ne hβ with h | h
  · refine ⟨2 * (2 - β), by linarith, 16, fun n hn t ht htn => Or.inr ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hh := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) ht htn
    have hz : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    linear_combination hh + 2 * hz
  · exact exists_low_temperature_logRatio_drift h
noncomputable def spinCDFWidth (n : ℕ+) (β A : ℝ) : ℝ :=
  A * (n : ℝ) ^ (if β = 2 then 3 / 4 else 1 / 2 : ℝ)
theorem exists_spinProbability_drift (β : ℝ) :
    ∃ A > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      let W := spinCDFWidth n β A
      1 ≤ W ∧ ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
        1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
        Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
          Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2 := by
  by_cases hb : β = 2
  · subst β
    refine ⟨1, zero_lt_one, 16, fun n hn => ?_⟩
    let w := (n : ℝ) ^ (3 / 4 : ℝ)
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    have he : spinCDFWidth n 2 1 = w := by simp [spinCDFWidth, w]
    have hsq : w ^ 2 = (n : ℝ) * Real.sqrt n := by
      dsimp only [w]
      rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn0.ne']
      ring
    rw [he]
    refine ⟨Real.one_le_rpow hn1 (by norm_num), fun v u z hv hu => Or.inr ?_⟩
    have h := spinProbability_log_second_difference n hn 2 z u v hu hv
    have hpos : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    rw [hsq]
    linear_combination h + hpos
  · obtain ⟨c, hc, N, hdrift⟩ := exists_noncritical_logRatio_drift hb
    let A := max 1 (1 / c)
    have hA : 1 ≤ A := le_max_left _ _
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    have hAc : 1 ≤ c * A := by
      have := (div_le_iff₀ hc).mp (le_max_right 1 (1 / c))
      linarith only [this]
    have hAc2 : 1 ≤ c * A ^ 2 := by
      have hm : A ≤ A ^ 2 := by nlinarith [mul_nonneg hA0.le (sub_nonneg.mpr hA)]
      exact hAc.trans (mul_le_mul_of_nonneg_left hm hc.le)
    refine ⟨A, hA0, N, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    let u := Real.sqrt (n : ℝ)
    have hu : 0 < u := Real.sqrt_pos.mpr hn0
    have hu1 : 1 ≤ u := (Real.one_le_sqrt).mpr hn1
    have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
    have he : spinCDFWidth n β A = A * u := by simp [spinCDFWidth, hb, u, Real.sqrt_eq_rpow]
    rw [he]
    refine ⟨one_le_mul_of_one_le_of_one_le hA hu1, fun v y z hv hy => ?_⟩
    have hvn := twiceSectorSpin_add n v
    have hyn := twiceSectorSpin_add n y
    have hzn := twiceSectorSpin_add n z
    let t : ℝ := twiceSectorSpin n v + 2
    have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n v)]
    have htn : t + 2 ≤ n := by
      dsimp only [t]
      exact_mod_cast (show twiceSectorSpin n v + 2 + 2 ≤ (n : ℕ) by omega)
    have hj : twiceSectorSpin n y = twiceSectorSpin n v + 2 := by omega
    have hlog₁ := log_spinProbability_sub_log n β y v hv
    have hlog₂ := log_spinProbability_sub_log n β z y hy
    rw [hj, Nat.cast_add, Nat.cast_ofNat] at hlog₂
    rcases hdrift n hn t ht htn with hl | hr
    · left
      rw [hlog₁]
      refine le_trans ?_ hl
      change 1 / (A * u) ≤ c / u
      field_simp
      linarith only [hAc]
    · right
      rw [hlog₁, hlog₂]
      apply le_trans hr
      have hs : 1 / (A * u) ^ 2 ≤ c / n := by
        rw [mul_pow, hsq]
        field_simp
        linarith only [hAc2]
      linarith only [hs]
end
end Papers.arxiv_2607_21798
end
section
section
namespace PaperLib
open Finset Real
private theorem sum_range_le_of_eventual_ratio {f : ℕ → ℝ} {n A : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hf : ∀ k ≤ n, 0 ≤ f k) (hmono : ∀ k < n, f (k + 1) ≤ f k)
    (hratio : ∀ k < n, A ≤ k → (W + 1) * f (k + 1) ≤ W * f k) :
    ∑ k ∈ range (n + 1), f k ≤ (W + 1 + A) * f 0 := by
  suffices bound : ∀ r k : ℕ, k + r ≤ n →
      ∑ j ∈ range (r + 1), f (k + j) ≤ (W + 1 + (↑(A - k) : ℝ)) * f k by
    simpa using bound n 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [Nat.zero_add, sum_range_one, Nat.add_zero]
    have hfk := hf k (by omega)
    have hA : (0 : ℝ) ≤ ↑(A - k) := by positivity
    nlinarith [mul_nonneg hfk (add_nonneg hW hA)]
  | succ r ih =>
    intro k hk
    rw [sum_range_succ' _ (r + 1)]
    simp only [Nat.add_zero, ← Nat.add_assoc]
    have hb := ih (k + 1) (by omega)
    simp only [Nat.add_right_comm k 1] at hb
    apply (add_le_add_left hb (f k)).trans
    by_cases hAk : A ≤ k
    · simp only [Nat.sub_eq_zero_of_le hAk,
        Nat.sub_eq_zero_of_le (show A ≤ k + 1 by omega), Nat.cast_zero, add_zero]
      linarith [hratio k (by omega) hAk]
    · have hdiff : A - k = (A - (k + 1)) + 1 := by omega
      rw [hdiff, Nat.cast_add, Nat.cast_one]
      have hc : 0 ≤ W + 1 + (↑(A - (k + 1)) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hmono k (by omega)) hc]
private theorem sum_range_le_of_log_decay {f : ℕ → ℝ} {n : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hf : ∀ k ≤ n, 0 < f k)
    (hstart : 0 < n → 0 ≤ log (f 0) - log (f 1))
    (hstep : ∀ k, k + 1 < n → 0 ≤ log (f k) - log (f (k + 1)) →
      1 / W ≤ log (f (k + 1)) - log (f (k + 2)) ∨
      log (f k) - log (f (k + 1)) + 1 / W ^ 2 ≤ log (f (k + 1)) - log (f (k + 2))) :
    ∑ k ∈ range (n + 1), f k ≤ 4 * W * f 0 := by
  have hWp : 0 < W := by linarith
  let d (k : ℕ) := log (f k) - log (f (k + 1))
  have hd (k) (hk : k < n) : 1 / W ≤ d k ∨ (k : ℝ) / W ^ 2 ≤ d k := by
    induction k with
    | zero => exact Or.inr (by simpa [d] using hstart hk)
    | succ k ih =>
      obtain ha | ha := ih (by omega)
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · exact Or.inl (by dsimp [d] at *; linarith [show 0 ≤ 1 / W ^ 2 by positivity])
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · right
          rw [Nat.cast_succ, add_div]
          exact (add_le_add_left ha _).trans hb
  have hnonneg (k) (hk : k < n) : 0 ≤ d k := by
    obtain ha | ha := hd k hk <;> exact le_trans (by positivity) ha
  have hmono (k) (hk : k < n) : f (k + 1) ≤ f k :=
    (Real.log_le_log_iff (hf _ (by omega)) (hf _ (by omega))).mp (sub_nonneg.mp (hnonneg k hk))
  have hratio (k) (hk : k < n) (hA : ⌈W⌉₊ ≤ k) : (W + 1) * f (k + 1) ≤ W * f k := by
    have hWk : W ≤ k := (Nat.le_ceil W).trans (by exact_mod_cast hA)
    have hrate : 1 / W ≤ d k := by
      obtain ha | ha := hd k hk
      · exact ha
      · apply le_trans _ ha
        apply (le_div_iff₀ (by positivity : 0 < W ^ 2)).2
        rwa [pow_two, ← mul_assoc, one_div_mul_cancel hWp.ne', one_mul]
    have hr := (Real.add_one_le_exp (d k))
    have he : Real.exp (d k) = f k / f (k + 1) := by
      dsimp [d]
      rw [← Real.log_div (hf _ (by omega)).ne' (hf _ (by omega)).ne',
        Real.exp_log (div_pos (hf _ (by omega)) (hf _ (by omega)))]
    rw [he] at hr
    have hb := (le_div_iff₀ (hf (k + 1) (by omega))).mp ((add_le_add_left hrate 1).trans hr)
    have hc := mul_le_mul_of_nonneg_left hb hWp.le
    calc
      (W + 1) * f (k + 1) = W * ((1 / W + 1) * f (k + 1)) := by
        rw [← mul_assoc, mul_add, mul_one_div_cancel hWp.ne', mul_one, add_comm]
      _ ≤ W * f k := hc
  apply (sum_range_le_of_eventual_ratio hWp.le (fun k hk ↦ (hf k hk).le) hmono hratio).trans
  apply mul_le_mul_of_nonneg_right _ (hf 0 (by omega)).le
  linarith [Nat.ceil_lt_add_one hWp.le]
theorem min_sum_Icc_le_of_logSlope_drop {w : ℕ → ℝ} {m N : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hm : m ≤ N) (hw : ∀ i ≤ N, 0 < w i)
    (hdrop : ∀ i, i + 1 < N →
      1 / W ≤ log (w (i + 1)) - log (w i) ∨
      log (w (i + 2)) - log (w (i + 1)) ≤ log (w (i + 1)) - log (w i) - 1 / W ^ 2) :
    min (∑ i ∈ Icc 0 m, w i) (∑ i ∈ Icc m N, w i) ≤ 4 * W * w m := by
  have hWp : 0 < W := by linarith
  by_cases hmN : m = N
  · subst N
    apply (min_le_right ..).trans
    simp only [Icc_self, sum_singleton]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * W - 1) (hw m (by omega)).le]
  by_cases hdir : log (w (m + 1)) ≤ log (w m)
  · apply (min_le_right ..).trans
    have hr := sum_range_le_of_log_decay (f := fun k ↦ w (m + k)) (n := N - m) hW
      (fun k hk ↦ hw _ (by omega)) (fun _ ↦ by simpa using sub_nonneg.mpr hdir) (by
        intro k hk hs
        right
        obtain h | h := hdrop (m + k) (by omega)
        · exfalso
          simp only [Nat.add_assoc] at h
          linarith [show 0 < 1 / W by positivity]
        · simp only [Nat.add_assoc] at h
          linarith)
    have he : Icc m N = Ico m (N + 1) := by ext k; simp
    rw [he, sum_Ico_eq_sum_range, show N + 1 - m = N - m + 1 by omega]
    simpa using hr
  · apply (min_le_left ..).trans
    have hl := sum_range_le_of_log_decay (f := fun k ↦ w (m - k)) (n := m) hW
      (fun k _ ↦ hw _ (by omega)) (by
        intro hpos
        obtain h | h := hdrop (m - 1) (by omega)
        all_goals rw [show m - 1 + 1 = m by omega] at h
        · simp only [Nat.sub_zero]
          linarith [show 0 < 1 / W by positivity]
        · rw [show m - 1 + 2 = m + 1 by omega] at h
          simp only [Nat.sub_zero]
          linarith [show 0 ≤ 1 / W ^ 2 by positivity]) (by
        intro k hk _
        obtain h | h := hdrop (m - (k + 2)) (by omega)
        all_goals rw [show m - (k + 2) + 1 = m - (k + 1) by omega] at h
        · exact Or.inl h
        · rw [show m - (k + 2) + 2 = m - k by omega] at h
          exact Or.inr (by linarith))
    rw [← Nat.range_succ_eq_Icc_zero, ← sum_range_reflect w]
    simpa using hl
end PaperLib
end
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
theorem spinProbability_pos (n : ℕ+) (β : ℝ) (m : SpinLevel n) : 0 < spinProbability n β m :=
  div_pos (spinGibbsWeight_pos n β m)
    (sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) univ_nonempty)
def spinLevelFromBottom (n : ℕ+) (i : ℕ) : SpinLevel n :=
  ⟨(n : ℕ) / 2 - i, by omega⟩
private theorem spinCDF_of_drift {n : ℕ+} {β W : ℝ} (hW : 1 ≤ W)
    (hd : ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
      1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
      Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
        Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2)
    (m : SpinLevel n) :
    min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
      4 * W * spinProbability n β m := by
  let N := (n : ℕ) / 2
  let j := N - m.val
  let w := fun i ↦ spinProbability n β (spinLevelFromBottom n i)
  have hm : m.val ≤ N := Nat.le_of_lt_succ m.isLt
  have h := PaperLib.min_sum_Icc_le_of_logSlope_drop (w := w) (N := N) hW
    (show j ≤ N from Nat.sub_le ..) (fun i _ ↦ spinProbability_pos ..) (by
      intro i hi
      apply hd
      all_goals dsimp [spinLevelFromBottom, N] at *; omega)
  have hleft : (∑ i ∈ Icc 0 j, w i) = ∑ u ∈ Ici m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      simp only [mem_Icc] at hi
      apply mem_Ici.mpr
      change m.val ≤ N - i
      dsimp [j] at hi
      omega
    · intro u hu
      replace hu := mem_Ici.mp hu
      change m.val ≤ u.val at hu
      exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le_sub_left hu _⟩
    · intro i hi
      change N - (N - i) = i
      have := (mem_Icc.mp hi).2
      dsimp [j] at this
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hright : (∑ i ∈ Icc j N, w i) = ∑ u ∈ Iic m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      apply mem_Iic.mpr
      change N - i ≤ m.val
      have hh := (mem_Icc.mp hi).1
      dsimp [j] at hh
      omega
    · intro u hu
      replace hu := mem_Iic.mp hu
      change u.val ≤ m.val at hu
      exact mem_Icc.mpr ⟨Nat.sub_le_sub_left hu _, Nat.sub_le ..⟩
    · intro i hi
      change N - (N - i) = i
      have hh := (mem_Icc.mp hi).2
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hm' : spinLevelFromBottom n j = m := by
    apply Fin.ext
    change N - (N - m.val) = m.val
    omega
  rw [hleft, hright] at h
  simpa only [w, hm'] using h
theorem spinProbability_cumulative_bound (β : ℝ) :
    ∃ C > 0, ∀ (n : ℕ+) (m : SpinLevel n),
      min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
        spinCDFWidth n β C * spinProbability n β m := by
  obtain ⟨A, hA, N, hd⟩ := exists_spinProbability_drift β
  let B (n : ℕ+) := ∑ u, 1 / spinProbability n β u
  have hB n : 0 ≤ B n := sum_nonneg fun _ _ ↦ (one_div_pos.mpr (spinProbability_pos ..)).le
  let S := ∑ k ∈ range N, B k.succPNat
  let C := 4 * A + S
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ hB _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n m ↦ ?_⟩
  let p := spinProbability n β
  have hp := spinProbability_pos n β m
  let r : ℝ := if β = 2 then 3 / 4 else 1 / 2
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  have hr : 1 ≤ (n : ℝ) ^ r := Real.one_le_rpow hn₁ (by dsimp [r]; split <;> norm_num)
  by_cases hn : N ≤ (n : ℕ)
  · obtain ⟨hw, hdrop⟩ := hd n hn
    refine (spinCDF_of_drift hw hdrop m).trans ?_
    apply mul_le_mul_of_nonneg_right _ hp.le
    change 4 * (A * (n : ℝ) ^ r) ≤ C * (n : ℝ) ^ r
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) (by positivity)
  · have hni := n.natPred_add_one
    have hk : n.natPred ∈ range N := mem_range.mpr (by omega)
    have hb := single_le_sum (fun k (_ : k ∈ range N) ↦ hB k.succPNat) hk
    rw [PNat.succPNat_natPred] at hb
    have hm := single_le_sum (fun u (_ : u ∈ univ) ↦
      (one_div_pos.mpr (spinProbability_pos n β u)).le) (mem_univ m)
    have hmc : 1 / (p m) ≤ C := by change _ ≤ B n at hm; dsimp [C]; linarith only [hm, hb, hA]
    have htot : (∑ u ∈ Ici m, p u) ≤ 1 := by
      rw [← spinProbability_sum n β]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ (spinProbability_pos ..).le)
    refine (min_le_left ..).trans (htot.trans ?_)
    change 1 ≤ (C * (n : ℝ) ^ r) * p m
    exact ((div_le_iff₀ hp).mp hmc).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hr) hp.le)
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinEdgeCapacity (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) : ℝ :=
  spinProbability n β i.castSucc * spinRate n β i.succ i.castSucc
theorem spinProbability_detailed_balance (n : ℕ+) (β : ℝ) (u v : SpinLevel n) :
    spinProbability n β u * spinRate n β v u = spinProbability n β v * spinRate n β u v := by
  unfold spinProbability
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, spinRate_detailed_balance]
theorem spinEdgeCapacity_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (i : Fin ((n : ℕ) / 2)),
      c * n / spinCDFWidth n β 1 *
        min (∑ u ∈ Iic i.castSucc, spinProbability n β u)
          (∑ u ∈ Ici i.succ, spinProbability n β u) ≤
      spinEdgeCapacity n β i := by
  obtain ⟨C, hC, htail⟩ := spinProbability_cumulative_bound β
  refine ⟨Real.exp (-β) / (12 * C), by positivity, fun n i ↦ ?_⟩
  let p := spinProbability n β
  let m := i.castSucc
  let l := ∑ u ∈ Iic m, p u
  let r := ∑ u ∈ Ici i.succ, p u
  let w := spinCDFWidth n β 1
  have hw : 0 < w := by dsimp [w, spinCDFWidth]; positivity
  have hwC : spinCDFWidth n β C = C * w := by simp [spinCDFWidth, w]
  have hr : r ≤ ∑ u ∈ Ici m, p u := by
    apply sum_le_sum_of_subset_of_nonneg (Ici_subset_Ici.mpr (Fin.castSucc_le_succ i))
    exact fun j _ _ ↦ (spinProbability_pos n β j).le
  have hcut : min l r ≤ C * w * p m :=
    (min_comm l r).le.trans ((min_le_min_right _ hr).trans (hwC ▸ htail n m))
  have hscale : 0 ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w := by positivity
  calc
    _ ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w * (C * w * p m) :=
      mul_le_mul_of_nonneg_left hcut hscale
    _ = p m * ((n : ℝ) * Real.exp (-β) / 12) := by field_simp
    _ ≤ spinEdgeCapacity n β i :=
      mul_le_mul_of_nonneg_left (spinRate_down_lower n hβ _ _ rfl) (spinProbability_pos ..).le
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
open Finset Papers.arxiv_2607_21798
namespace DaviesPort
private theorem adjacent_sum_le {N : ℕ} (u : Fin (N + 1)) (f : Fin (N + 1) → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ v, f v ≤ B)
    (hzero : ∀ v, v.val ≠ u.val + 1 → u.val ≠ v.val + 1 → f v = 0) : ∑ v, f v ≤ 2 * B := by
  have step (P : Fin (N + 1) → Prop) [DecidablePred P]
      (hq : ∀ j k, P j → P k → j = k) : (∑ v, if P v then f v else 0) ≤ B := by
    by_cases hw : ∃ j, P j
    · obtain ⟨j, hj⟩ := hw
      rw [sum_eq_single j]
      · simpa [hj] using hb j
      · intro b _ hne
        simp [show ¬P b from fun hh ↦ hne (hq b j hh hj)]
      · simp
    · push Not at hw
      simpa [hw] using hB
  have hs (v) : f v = (if v.val = u.val + 1 then f v else 0) +
      (if u.val = v.val + 1 then f v else 0) := by
    split_ifs with h₁ h₂ <;> first | omega | simp_all
  rw [sum_congr rfl (fun v _ ↦ hs v), sum_add_distrib]
  have h₁ := step (fun v ↦ v.val = u.val + 1) (fun j k hj hk ↦ Fin.ext (by omega))
  have h₂ := step (fun v ↦ u.val = v.val + 1) (fun j k hj hk ↦ Fin.ext (by omega))
  linarith
private theorem spinRate_norm_le (n : ℕ+) (β : ℝ) :
    pathGeneratorNorm (Matrix.of (spinRate n β)) ≤ 4 * (n : ℝ) := by
  have hz (u v : SpinLevel n) (h : u.val ≠ v.val + 1) (h' : v.val ≠ u.val + 1) :
      spinJumpRate n β u v = 0 := by simp [spinJumpRate, h, h']
  have hinc (u : SpinLevel n) : (∑ v, spinJumpRate n β u v) ≤ 2 * (n : ℝ) :=
    adjacent_sum_le _ _ _ (by positivity) (fun _ ↦ spinJumpRate_le_size ..) (fun v h h' ↦ hz u v h' h)
  have hdec (u : SpinLevel n) : (∑ v, spinJumpRate n β v u) ≤ 2 * (n : ℝ) :=
    adjacent_sum_le _ _ _ (by positivity) (fun _ ↦ spinJumpRate_le_size ..) (fun v h h' ↦ hz v u h h')
  apply sup'_le
  intro u _
  calc
    ∑ v, |Matrix.of (spinRate n β) u v| ≤ ∑ v, (spinJumpRate n β u v +
        if u = v then ∑ w, spinJumpRate n β w u else 0) := by
      apply sum_le_sum
      intro v _
      by_cases huv : u = v
      · subst v
        have h := abs_sub (spinJumpRate n β u u) (∑ w, spinJumpRate n β w u)
        simpa [spinRate, abs_of_nonneg (spinJumpRate_nonneg ..),
          abs_of_nonneg (sum_nonneg (fun w _ ↦ spinJumpRate_nonneg n β w u))] using h
      · simp [spinRate, huv, abs_of_nonneg (spinJumpRate_nonneg ..)]
    _ ≤ _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]; linarith [hinc u, hdec u]
theorem spinRate_complex_eigenvalue_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (μ : ℂ), μ ≠ 0 → ∀ x : SpinLevel n → ℂ, x ≠ 0 →
    (∀ u, ∑ v, (spinRate n β u v : ℂ) * x v = μ * x u) →
      c * (if β = 2 then (Real.sqrt n)⁻¹ else 1) ≤ -μ.re := by
  obtain ⟨a, ha, hcut⟩ := spinEdgeCapacity_lower hβ
  refine ⟨a ^ 2 / 8, by positivity, fun n μ hμ x hx he ↦ ?_⟩
  by_cases hn : (n : ℕ) / 2 = 0
  · have hz (v u : SpinLevel n) : spinJumpRate n β v u = 0 := by
      have huv := u.isLt
      have hvu := v.isLt
      simp [spinJumpRate, show u.val ≠ v.val + 1 by omega, show v.val ≠ u.val + 1 by omega]
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    have h := he u
    simp [spinRate, hz] at h
    exact (h.elim hμ hu).elim
  let : NeZero ((n : ℕ) / 2) := ⟨hn⟩
  let L := Matrix.of (spinRate n β)
  let p := spinProbability n β
  have hp : ∀ u, 0 < p u := fun _ ↦ spinProbability_pos ..
  have hΦ : a * n / spinCDFWidth n β 1 ≤ pathPrefixConductance L p := by
    apply le_inf'
    intro i _
    have ht : 0 < min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := lt_min
      (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
      (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
    exact (le_div_iff₀ ht).mpr (hcut n i)
  have hl := pathGenerator_complex_bound L p hp (spinProbability_sum ..) (spinRate_column_sum n β)
    (fun u v h ↦ by simp [L, spinRate, h.symm, spinJumpRate_nonneg])
    (fun u v h h₁ h₂ ↦ by simp [L, spinRate, spinJumpRate, h.symm, h₁, h₂])
    (spinProbability_detailed_balance n β) μ hμ x hx he
  have hnorm : 0 < pathGeneratorNorm L := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    by_contra! h
    have hz (i j) : L i j = 0 := abs_nonpos_iff.mp <|
      (single_le_sum (fun v _ ↦ abs_nonneg (L i v)) (mem_univ j)).trans
        ((le_sup' (fun z ↦ ∑ v, |L z v|) (mem_univ i)).trans h)
    have he' : ∑ v, (L u v : ℂ) * x v = μ * x u := he u
    simp [hz] at he'
    exact he'.elim hμ hu
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hw : 0 < spinCDFWidth n β 1 := by unfold spinCDFWidth; positivity
  have hsq := pow_le_pow_left₀ (show 0 ≤ a * (n : ℝ) / spinCDFWidth n β 1 by positivity) hΦ 2
  have hbd : (a * n / spinCDFWidth n β 1) ^ 2 / (8 * (n : ℝ)) ≤ -μ.re := by
    apply le_trans _ hl
    exact div_le_div₀ (sq_nonneg _) hsq (mul_pos two_pos hnorm)
      (by linarith [spinRate_norm_le n β] : 2 * pathGeneratorNorm L ≤ 8 * (n : ℝ))
  have hs : (spinCDFWidth n β 1) ^ 2 = (n : ℝ) * (if β = 2 then Real.sqrt n else 1) := by
    unfold spinCDFWidth
    split_ifs <;> simp only [one_mul, mul_one]
    · rw [← Real.rpow_mul_natCast hnpos.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hnpos.ne']
      ring
    · rw [← Real.rpow_mul_natCast hnpos.le]
      norm_num
  convert hbd using 1
  rw [div_pow, hs]
  split_ifs <;> field_simp
end DaviesPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable def spinLabelEquiv (n : ℕ+) : SpinLevel n ≃ spins n := by
  classical
  let e (u : SpinLevel n) : spins n := ⟨gridSpin n u,
    Finset.mem_image.mpr ⟨u.val, Finset.mem_range.mpr u.isLt, (gridSpin_eq n u).symm⟩⟩
  apply Equiv.ofBijective e
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    change gridSpin n i = gridSpin n j at he
    simp only [gridSpin_eq, sub_right_inj] at he
    apply Fin.ext
    exact_mod_cast he
  · intro s
    obtain ⟨k, hk, hks⟩ := Finset.mem_image.mp s.property
    refine ⟨⟨k, Finset.mem_range.mp hk⟩, Subtype.ext ?_⟩
    change gridSpin _ _ = _
    exact (gridSpin_eq _ _).trans hks
@[simp] theorem spinLabelEquiv_apply (n : ℕ+) (u : SpinLevel n) :
    (spinLabelEquiv n u : ℝ) = gridSpin n u := rfl
theorem physical_matGap_of_rates (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+),
      (∀ u v : SpinLevel n, Lcg β n (gridSpin n u) (gridSpin n v) = (spinRate n β u v : ℂ)) →
      ((c * (if β = 2 then (Real.sqrt (n : ℝ))⁻¹ else 1) : ℝ) : EReal) ≤ matGap (LcgMat β n) := by
  obtain ⟨c, hc, h⟩ := spinRate_complex_eigenvalue_lower hβ
  refine ⟨c, hc, fun n hL ↦ ?_⟩
  apply le_sInf
  rintro _ ⟨μ, ⟨⟨x, _, hx, he⟩, hμ⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  let e := spinLabelEquiv n
  apply h n μ hμ (x ∘ e)
  · intro hz
    apply hx
    ext i
    obtain ⟨u, rfl⟩ := e.surjective i
    exact congrFun hz u
  · intro u
    have h' := congrFun he (e u)
    change (∑ v : spins n, Lcg β n (e u) v * x v) = μ * x (e u) at h'
    rw [← Equiv.sum_comp e (fun v ↦ Lcg β n (e u) v * x v)] at h'
    simpa only [e, spinLabelEquiv_apply, hL, Function.comp_apply] using h'
end DaviesPort
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
private theorem spin_projector_scalar (n : ℕ) (s : ℝ) : Pi n s ∈ Asec n 0 := by
  have hspin (a : Fin 3) : Commute (Stot n a) (Pi n s) := by
    rw [spinProj_eq_cfc]
    exact ((casimir_commutes n a).cfc_real _).symm
  have hzero (a : Fin 3) : adL (Stot n a) (Pi n s) = 0 := sub_eq_zero.mpr (hspin a).eq
  constructor
  · change Pi n s ∈ commSn n
    rw [commSn, Submodule.mem_iInf]
    intro π
    change permU π * Pi n s - Pi n s * permU π = 0
    apply sub_eq_zero.mpr
    rw [spinProj_eq_cfc]
    exact (((SpinSymmetry.permU_commutes_casimir π).symm.cfc_real _).symm).eq
  · simp [SetLike.mem_coe, LinearMap.mem_ker, Lsu2, LinearMap.sum_apply, hzero]
private theorem spin_projector_independent (n : ℕ+) :
    LinearIndependent ℂ (fun s : spins n ↦ Pi n s) := by
  classical
  have hnz (t : spins n) : Pi n t ≠ 0 := by
    obtain ⟨u,rfl⟩ := (spinLabelEquiv n).surjective t
    intro hz
    have h := Spin.trace_Pi_grid n u
    change (Pi n (gridSpin n u)).trace = _ at h
    rw [← spinLabelEquiv_apply, hz, Matrix.trace_zero] at h
    exact (Nat.cast_ne_zero.mpr (spinSectorDimension_pos u _).ne' :
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) ≠ 0) h.symm
  apply Fintype.linearIndependent_iff.mpr
  intro b hb t
  have h := congrArg (fun Y ↦ Pi n t * Y) hb
  simp only [Finset.mul_sum, Matrix.mul_smul, spin_proj_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_zero] at h
  exact (smul_eq_zero.mp h).resolve_right (hnz t)
theorem span_spin_projectors_eq (n : ℕ) (hn : 1 ≤ n) :
    Submodule.span ℂ (Pi n '' (spins n : Set ℝ)) = Asec n 0 := by
  let m : ℕ+ := ⟨n,hn⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,_,rfl⟩
    exact spin_projector_scalar n s
  · rw [Set.image_eq_range]
    change Module.finrank ℂ (Submodule.span ℂ (Set.range (fun s : spins m ↦ Pi m s))) =
      Module.finrank ℂ (Asec m 0)
    rw [finrank_span_eq_card (spin_projector_independent m), finrank_scalar_orbits]
    exact Fintype.card_congr (spinLabelEquiv m).symm
end DaviesPort.ScalarSector
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort
open Papers.arxiv_2607_21798 (SpinLevel)
open scoped ComplexOrder
namespace PhaseDiagram
theorem scalar_ground_state (n : ℕ+) (η : Op n) (hη : IsState η)
    (hg : groundProj n * η = η) (hcollective : ∀ a, Commute (Stot n a) η) :
    η = rhoInf n := by
  have right : η * groundProj n = η := by
    simpa only [conjTranspose_mul,hη.1.isHermitian.eq,(ground_projection_hermitian _).eq] using
      congrArg Matrix.conjTranspose hg
  have hp : η ∈ Pn n := by
    intro i j hij
    have left := swap_fixes_ground n i j hij.ne
    have rightP : groundProj n * swapOp i j = groundProj n := by
      have q := congrArg Matrix.conjTranspose left
      simpa only [conjTranspose_mul,(ground_projection_hermitian _).eq,swapOp,SpinSymmetry.permU_adjoint,Equiv.swap_inv] using q
    calc
      η * swapOp i j = η * (groundProj n * swapOp i j) := by rw [← mul_assoc,right]
      _ = η := by rw [rightP,right]
      _ = swapOp i j * η := by rw [← hg,← mul_assoc,left]
  have hs : η ∈ Asec n 0 := by
    refine ⟨(Interchange.fixedSpace _).mp hp,?_⟩
    have zero (a : Fin 3) : adL (Stot n a) η = 0 := sub_eq_zero.mpr (hcollective a).eq
    simp [SetLike.mem_coe,LinearMap.mem_ker,Lsu2,LinearMap.sum_apply,zero]
  have hsSpan : η ∈ Submodule.span ℂ (Pi n '' (spins n : Set ℝ)) := by
    rw [ScalarSector.span_spin_projectors_eq (n:ℕ) n.property]
    exact hs
  let P := groundProj n
  have level : P = Radial.spinLevelProjector n 0 := by
    unfold P groundProj
    rw [ground_energy,HeisenbergPort.specProj_cfc]
    exact Radial.Hn_eigenspaceProj n (gridSpin n 0)
  have scalar (X : Op n) (hx : X ∈ Submodule.span ℂ (Pi n '' (spins n : Set ℝ))) :
      ∃ c : ℂ, P * X = c • P := by
    induction hx using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨s,hs,rfl⟩ := hX
      obtain ⟨u,eu⟩ := (spinLabelEquiv n).surjective ⟨s,hs⟩
      have grid : gridSpin n u = s := congrArg Subtype.val eu
      rw [← grid,level]
      change ∃ c : ℂ, Radial.spinLevelProjector n 0 * Radial.spinLevelProjector n u = c • _
      rw [Radial.spinLevelProjector_mul]
      split_ifs
      · exact ⟨1,(one_smul ..).symm⟩
      · exact ⟨0,(zero_smul ..).symm⟩
    | zero => exact ⟨0,by simp⟩
    | add x y hx hy ix iy =>
      obtain ⟨c,ec⟩ := ix
      obtain ⟨d,ed⟩ := iy
      exact ⟨c+d,by rw [mul_add,ec,ed,add_smul]⟩
    | smul r x hx ix =>
      obtain ⟨c,ec⟩ := ix
      exact ⟨r*c,by rw [Matrix.mul_smul,ec,smul_smul]⟩
  obtain ⟨c,eq⟩ := scalar η hsSpan
  change groundProj n * η = c • groundProj n at eq
  rw [hg] at eq
  have norm := hη.2
  rw [eq,trace_smul,smul_eq_mul] at norm
  have t : (groundProj n).trace ≠ 0 := by
    intro z
    rw [z,mul_zero] at norm
    exact zero_ne_one norm
  have cval : c = (groundProj n).trace⁻¹ := (mul_eq_one_iff_eq_inv₀ t).mp norm
  simpa only [rhoInf,cval] using eq
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
variable {n : ℕ}
private theorem left_ground_lower {w : ℝ} (hw : w < 0) (j : Fin n × Fin 3) :
    groundProj n * (sig j.1 j.2 w)ᴴ = 0 := by
  have q := congrArg Matrix.conjTranspose (negative_frequency_ground hw (pauliAt j.1 j.2))
  simpa only [conjTranspose_mul, (ground_projection_hermitian n).eq, conjTranspose_zero, sig] using q
theorem ground_pair_balance (n : ℕ) {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    ∑ j : Fin n × Fin 3, sig j.1 j.2 v * groundProj n * (sig j.1 j.2 u)ᴴ =
      (1/2:ℂ) • ((∑ j : Fin n × Fin 3, (sig j.1 j.2 u)ᴴ * sig j.1 j.2 v)*groundProj n +
        groundProj n*(∑ j : Fin n × Fin 3, (sig j.1 j.2 u)ᴴ * sig j.1 j.2 v)) := by
  classical
  by_cases same : u=v
  · subst v
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_or_eq_of_le hu with h | rfl
    · have a := negative_frequency_ground h (pauliAt j.1 j.2)
      change sig j.1 j.2 u * groundProj n = 0 at a
      have b := left_ground_lower h j
      simp only [a, zero_mul, mul_assoc (sig j.1 j.2 u)ᴴ, mul_zero,
        ← mul_assoc (groundProj n), b, zero_add, smul_zero]
    · have self : (sig j.1 j.2 0)ᴴ = sig j.1 j.2 0 := by simpa using (sig_reflect j.1 j.2 0).symm
      have commute := (zero_frequency_ground j.1 j.2).eq
      rw [self]
      have l : sig j.1 j.2 0 * sig j.1 j.2 0 * groundProj n =
          sig j.1 j.2 0 * groundProj n * sig j.1 j.2 0  := by
        calc
          _ = sig j.1 j.2 0 * (groundProj n * sig j.1 j.2 0) := (mul_assoc ..).trans (congrArg (sig j.1 j.2 0 * ·) commute)
          _ = _ := (mul_assoc ..).symm
      have r : groundProj n * (sig j.1 j.2 0 * sig j.1 j.2 0) =
          sig j.1 j.2 0 * groundProj n * sig j.1 j.2 0 := by rw [← mul_assoc,← commute]
      rw [l,r,← two_smul ℂ, smul_smul]
      norm_num
  · have hzero := offdiagonal_rate_zero (n:=n) same
    rw [Fintype.sum_prod_type (f := fun j : Fin n × Fin 3 => (sig j.1 j.2 u)ᴴ * sig j.1 j.2 v),hzero]
    simp only [zero_mul,mul_zero,zero_add,smul_zero]
    apply Finset.sum_eq_zero
    intro j _
    rcases lt_or_eq_of_le hv with h | rfl
    · change bohrComp (Hn_isHermitian n) (pauliAt j.1 j.2) v * groundProj n * _ = 0
      rw [negative_frequency_ground h,zero_mul]
    · rw [mul_assoc,left_ground_lower (lt_of_le_of_ne hu same) j,mul_zero]
private theorem sum_pair_first {J : Type} [Fintype J] {V : Type} [AddCommMonoid V]
    (S : Finset ℝ) (F : J → ℝ → ℝ → V) :
    ∑ j, ∑ u ∈ S, ∑ v ∈ S, F j u v = ∑ u ∈ S, ∑ v ∈ S, ∑ j, F j u v := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
set_option maxHeartbeats 650000 in
private theorem ground_trace_transition (n : ℕ) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, (0 < u ∨ 0 < v) → k u v = 0) (X : Op n) :
    (groundProj n * frequencyTransition k n X).trace = (1/2:ℂ) *
      (groundProj n * ((frequencyTransition k n 1) * X + X * (frequencyTransition k n 1))).trace := by
  let P := groundProj n
  let T := frequencyTransition k n
  let R := fun u v => ∑ j : Fin n × Fin 3, (sig j.1 j.2 u)ᴴ * sig j.1 j.2 v
  let G := fun u v => ∑ j : Fin n × Fin 3, sig j.1 j.2 v * P * (sig j.1 j.2 u)ᴴ
  have gain : (P*T X).trace = ∑ u ∈ bohr n, ∑ v ∈ bohr n, k u v * (G u v * X).trace := by
    simp only [T,frequencyTransition, conjMap, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
      G, Finset.sum_mul]
    rw [sum_pair_first]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro j _
    apply congrArg (k u v * ·)
    rw [← mul_assoc P,trace_mul_comm _ (sig j.1 j.2 v)]
    simp only [mul_assoc]
  have rate : T 1 = ∑ u ∈ bohr n, ∑ v ∈ bohr n, k u v • R u v := by
    simp only [T,frequencyTransition, conjMap, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, mul_one, R, Finset.smul_sum]
    rw [sum_pair_first]
  change (P*T X).trace = _
  rw [gain]
  change _ = _ * (P*(T 1*X+X*T 1)).trace
  rw [rate]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, mul_add,
    trace_add, trace_sum, trace_smul, smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  by_cases h : 0 < u ∨ 0 < v
  · simp [hk _ _ h]
  · have hb : G u v = (1/2:ℂ) • (R u v*P + P*R u v) :=
      ground_pair_balance n (le_of_not_gt (fun h' => h (Or.inl h'))) (le_of_not_gt (fun h' => h (Or.inr h')))
    rw [hb]
    simp only [Matrix.smul_mul, add_mul, trace_add, trace_smul, smul_eq_mul]
    have e : (R u v * P * X).trace = (P*(X*R u v)).trace := by rw [mul_assoc,trace_mul_comm _ (P*X)]; simp [mul_assoc]
    rw [e,mul_assoc P]
    ring
theorem cold_kernel_stationary (n : ℕ) (k : ℝ → ℝ → ℂ)
    (hk : ∀ u v, (0 < u ∨ 0 < v) → k u v = 0) :
    hsAdjoint (lindbladOf (frequencyTransition k n)) (rhoInf n) = 0 := by
  rw [rhoInf,map_smul]
  suffices h : hsAdjoint (lindbladOf (frequencyTransition k n)) (groundProj n) = 0 by rw [h,smul_zero]
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  have h := hsAdjoint_trace (lindbladOf (frequencyTransition k n)) Xᴴ (groundProj n)
  simp only [conjTranspose_conjTranspose] at h
  rw [h,mul_zero,trace_zero]
  have y := ground_trace_transition n k hk Xᴴ
  have t : (groundProj n * (lindbladOf (frequencyTransition k n) Xᴴ)).trace = 0 := by
    simp only [lindbladOf, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.mul_smul, mul_sub, trace_sub, trace_smul, smul_eq_mul]
    exact sub_eq_zero.mpr y
  have z := congrArg star t
  simpa only [← Matrix.trace_conjTranspose, conjTranspose_mul, (ground_projection_hermitian n).eq, star_zero] using z
theorem cold_stationarity (n : ℕ) (c₀ cm b : ℝ) :
    hsAdjoint (LCinf c₀ cm n) (rhoInf n) = 0 ∧ hsAdjoint (LDinf c₀ cm n) (rhoInf n) = 0 ∧
      hsAdjoint (LFinf cm b n) (rhoInf n) = 0 := by
  unfold LCinf LDinf LFinf
  rw [coherent_transition,davies_transition,davies_transition]
  refine ⟨cold_kernel_stationary n _ ?_,cold_kernel_stationary n _ ?_,cold_kernel_stationary n _ ?_⟩
  · intro u v h
    rcases h with hu | hv
    · simp [fInf,hu.not_gt,hu.ne']
    · simp [fInf,hv.not_gt,hv.ne']
  all_goals
    intro u v h
    by_cases he : v=u
    · subst v
      have hu : 0 < u := h.elim id id
      simp [fInf,hu.not_gt,hu.ne']
    · simp [he]
end PhaseDiagram
end
section
open Real Matrix MFHeisGibbs MeasureTheory ProbabilityTheory
namespace PhaseDiagram
theorem gaussian_kernel_overlap (f : ℝ → ℂ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (ν μ : ℝ) :
    oftKernel β s f ν μ =
      Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2)) *
        ∫ u : ℝ, ‖f (u + β * ((ν + μ)/2))‖ ^ 2 ∂(gaussianReal (s^2/2) (s^2).toNNReal) := by
  let m := (ν + μ)/2
  let c := s^2/2 - β*m
  let E := Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2))
  let G := fun u : ℝ => gaussianPDFReal (s^2/2) (s^2).toNNReal u * ‖f (u + β*m)‖^2
  have hv : (s^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have hco : ((s^2).toNNReal : ℝ) = s^2 := by simp [sq_nonneg]
  have hsqrt : Real.sqrt (2 * Real.pi * s^2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have product (ω : ℝ) : gHat β s (ω-ν) * gHat β s (ω-μ) =
      β * E * gaussianPDFReal (s^2/2) (s^2).toNNReal (β*ω+c) := by
    simp only [gHat, gaussianPDFReal, hco, hsqrt]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), ← Real.exp_add]
    dsimp only [E, c, m]
    have hpow : - (β^2 * (ω-ν)^2) / (4*s^2) + - (β^2 * (ω-μ)^2) / (4*s^2) =
        - (β*(ν-μ))^2 / (8*s^2) + - (β*ω+(s^2/2 - β*((ν+μ)/2))-s^2/2)^2 / (2*s^2) := by
      field_simp
      ring
    rw [hpow, Real.exp_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hshift : (∫ ω : ℝ, G (β*ω+c)) = β⁻¹ * ∫ u, G u := by
    change (∫ ω : ℝ, (fun y => G (y+c)) (β*ω)) = _
    have eq := Measure.integral_comp_mul_left (fun y => G (y+c)) β
    simpa only [integral_add_right_eq_self G c, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul] using eq
  rw [integral_gaussianReal_eq_integral_smul hv]
  change oftKernel β s f ν μ = E * ∫ u, G u
  calc
    _ = ∫ ω : ℝ, (β*E) * G (β*ω+c) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [mul_assoc, product]
      simp only [G, show β*ω+c+β*m=β*ω+s^2/2 by dsimp [c]; ring]
      ring
    _ = _ := by rw [integral_const_mul, hshift]; field_simp
end PhaseDiagram
end
section
open Set
namespace MFHeisGibbs
theorem rate_comparison {f : ℝ → ℂ} (hf : IsKMSFilter f) (x : ℝ) :
    cStar f * ‖fM x‖ ^ 2 ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ ‖fM x‖ ^ 2 := by
  have negHalf (y : ℝ) (hy : y ≤ 0) : cStar f ≤ ‖f y‖ ^ 2 ∧ ‖f y‖ ^ 2 ≤ 1 := by
    refine ⟨csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨y, hy, rfl⟩, ?_⟩
    nlinarith [hf.2.1 y, norm_nonneg (f y), sq_nonneg (1 - ‖f y‖),
      mul_nonneg (sub_nonneg.mpr (hf.2.1 y)) (add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (norm_nonneg (f y)))]
  by_cases hx : x ≤ 0
  · simpa [fM, hx] using negHalf x hx
  · have h := negHalf (-x) (by linarith)
    have he : ‖f x‖ = Real.exp (-x / 2) * ‖f (-x)‖ := by
      conv_lhs => rw [hf.1.2 x]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_conj]
    rw [he, mul_pow]
    simp only [fM, if_neg hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    constructor
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left h.1 (sq_nonneg (Real.exp (-x/2)))
    · simpa using mul_le_mul_of_nonneg_left h.2 (sq_nonneg (Real.exp (-x/2)))
end MFHeisGibbs
end
section
open MeasureTheory ProbabilityTheory MFHeisGibbs
namespace PhaseDiagram
theorem oft_diagonal_pos {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (u : ℝ) : 0 < oftKernel β s f u u := by
  let μ := gaussianReal (s^2/2) (s^2).toNNReal
  let g (x : ℝ) := ‖f (x+β*((u+u)/2))‖^2
  have positive (x : ℝ) : 0 < g x := by
    let y := x+β*((u+u)/2)
    have hM : 0 < ‖fM y‖^2 := by unfold fM; split_ifs <;> simp [Real.exp_ne_zero]
    exact (mul_pos hf.2.2 hM).trans_le (rate_comparison hf y).1
  have hint : Integrable g μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · exact ((hf.1.1.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (positive x)]
      simpa [g] using pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 (x+β*((u+u)/2))) 2
  rw [gaussian_kernel_overlap f hβ hs]
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, one_mul]
  apply (integral_pos_iff_support_of_nonneg (fun x => (positive x).le) hint).2
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun x => (positive x).ne'
  simp [hsupp, μ]
end PhaseDiagram
end
section
open Matrix MFHeisGibbs
open scoped ComplexOrder
namespace PhaseDiagram
private theorem cold_three_kernels (n : ℕ+) {c₀ cm b : ℝ} (hc : c₀ ≠ 0) (hb : b ≠ 0)
    (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n) :
    ∃ k : ℝ → ℝ → ℂ, L = lindbladOf (frequencyTransition k n) ∧
      k 0 0 ≠ 0 ∧ ∀ u v, (0<u ∨ 0<v) → k u v = 0 := by
  rcases hL with rfl | rfl | rfl
  · refine ⟨_, congrArg lindbladOf (coherent_transition _),?_,?_⟩
    · simp [fInf,hc]
    · rintro u v (hu|hv)
      · simp [fInf,hu.not_gt,hu.ne']
      · simp [fInf,hv.not_gt,hv.ne']
  · refine ⟨_,congrArg lindbladOf (davies_transition _),?_,?_⟩
    · simp [fInf,hc]
    · intro u v h
      by_cases same : v=u
      · subst v; have hu := h.elim id id; simp [fInf,hu.not_gt,hu.ne']
      · simp [same]
  · refine ⟨_,congrArg lindbladOf (davies_transition _),?_,?_⟩
    · simpa using hb
    · intro u v h
      by_cases same : v=u
      · subst v; have hu := h.elim id id; simp [hu.not_gt,hu.ne']
      · simp [same]
set_option maxHeartbeats 700000 in
theorem cold_unique (n : ℕ+) (c₀ cm b : ℝ) (hc : c₀ ≠ 0) (hm : cm ≠ 0) (hb : b ≠ 0)
    (L : Module.End ℂ (Op n))
    (hL : L = LCinf c₀ cm n ∨ L = LDinf c₀ cm n ∨ L = LFinf cm b n)
    (η : Op n) (hη : IsState η) : hsAdjoint L η = 0 ↔ η = rhoInf n := by
  constructor
  · intro hs
    have hg := (cold_stationary_supported n c₀ cm b hm L hL η hη.1 hs).1
    have drift : L (Hn n) = -(cm^2 : ℂ) • loweringLoss n := by
      obtain ⟨hC,hD,hF⟩ := cold_energy_drift n c₀ cm b
      rcases hL with rfl|rfl|rfl <;> assumption
    obtain ⟨k,lk,h0,hk⟩ := cold_three_kernels n hc hb L hL
    exact scalar_ground_state n η hη hg (collective_commutes_of_dark_stationary n k hk h0 η hη.1.isHermitian
      (fun _ hu hw i a => lowering_jump_zero_of_stationary hm drift hη.1 hs hu hw i a) (lk ▸ hs))
  · intro he
    rw [he]
    obtain ⟨hC,hD,hF⟩ := cold_stationarity n c₀ cm b
    rcases hL with e|e|e
    · exact e ▸ hC
    · exact e ▸ hD
    · exact e ▸ hF
theorem bSigma_pos {s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (hf : IsKMSFilter f) :
    0 < bSigma s f := by
  have h := oft_diagonal_pos (β:=1) (by norm_num) hs hf 0
  rw [gaussian_kernel_overlap _ (by norm_num) hs] at h
  simpa [bSigma] using h
end PhaseDiagram
end
open Matrix MFHeisGibbs Filter Topology
theorem solution :
    (∀ n : ℕ, 2 ≤ n → IsState (rhoInf n)) ∧
    (∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∀ cm : ℝ, c₀ ≤ cm → cm ≤ 1 →
      ∀ n : ℕ, 2 ≤ n → ∀ η : Op n, IsState η →
        (hsAdjoint (LCinf c₀ cm n) η = 0 ↔ η = rhoInf n) ∧
        (hsAdjoint (LDinf c₀ cm n) η = 0 ↔ η = rhoInf n)) ∧
    (∀ (f : ℝ → ℂ) (c₀ cm : ℝ), IsKMSFilter f → f 0 = c₀ →
      Tendsto f atBot (𝓝 (cm : ℂ)) → 0 < c₀ → c₀ ≤ cm → cm ≤ 1 →
      ∀ s : ℝ, 0 < s → ∀ n : ℕ, 2 ≤ n → ∀ η : Op n, IsState η →
        (hsAdjoint (LFinf cm (bSigma s f) n) η = 0 ↔ η = rhoInf n)) := by
  refine ⟨fun _ hn => PhaseDiagram.rhoInf_state (by omega),?_,?_⟩
  · intro c₀ hc _ cm hm _ n hn η hη
    let p : ℕ+ := ⟨n,by omega⟩
    have h := PhaseDiagram.cold_unique p c₀ cm 1 hc.ne' (lt_of_lt_of_le hc hm).ne' one_ne_zero
    exact ⟨h _ (Or.inl rfl) η hη,h _ (Or.inr (Or.inl rfl)) η hη⟩
  · intro f c₀ cm hf _ _ hc hm _ s hs n hn η hη
    let p : ℕ+ := ⟨n,by omega⟩
    exact PhaseDiagram.cold_unique p c₀ cm _ hc.ne' (lt_of_lt_of_le hc hm).ne'
      (PhaseDiagram.bSigma_pos hs hf).ne' _ (Or.inr (Or.inr rfl)) η hη

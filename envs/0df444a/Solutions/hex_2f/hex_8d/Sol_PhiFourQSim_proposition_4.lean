-- Prove2me | solution 1 for PhiFourQSim.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:40:53.884658+00:00
-- url     : https://prove2.me/submissions/0f1d574c-770e-4c2f-b93e-77e1988b967b

import Mathlib
import Definitions.hex_a9.hex_c7.Def_PhiFourQSim_physVol
import Definitions.hex_9d.hex_c5.Def_PhiFourQSim_expect
import Definitions.hex_f0.hex_24.Def_PhiFourQSim_hamiltonian
set_option autoImplicit false
namespace PhiFourQSim

section aux
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma ex_add (A B : K →ₗ[ℂ] K) (ψ : K) : expect (A + B) ψ = expect A ψ + expect B ψ := by
  simp [expect, inner_add_right]

lemma ex_smul (r : ℝ) (A : K →ₗ[ℂ] K) (ψ : K) : expect ((r : ℂ) • A) ψ = r * expect A ψ := by
  simp [expect, inner_smul_right]

lemma ex_sum {ι : Type*} (s : Finset ι) (A : ι → K →ₗ[ℂ] K) (ψ : K) :
    expect (∑ i ∈ s, A i) ψ = ∑ i ∈ s, expect (A i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ex_add, ih]

lemma ex_sq (A : K →ₗ[ℂ] K) (hA : A.IsSymmetric) (ψ : K) : expect (A ^ 2) ψ = ‖A ψ‖ ^ 2 := by
  have h : inner ℂ ψ ((A ^ 2) ψ) = inner ℂ (A ψ) (A ψ) := by
    rw [pow_two, Module.End.mul_apply]; exact (hA ψ (A ψ)).symm
  simp only [expect, h]
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

lemma sq_symm (A : K →ₗ[ℂ] K) (hA : A.IsSymmetric) : (A ^ 2).IsSymmetric := by
  intro x y
  simp only [pow_two, Module.End.mul_apply]
  rw [hA (A x) y, hA x (A y)]

lemma ex_sq_nonneg (A : K →ₗ[ℂ] K) (hA : A.IsSymmetric) (ψ : K) : 0 ≤ expect (A ^ 2) ψ := by
  rw [ex_sq A hA]; positivity

lemma ex_sq_le (A : K →ₗ[ℂ] K) (hA : A.IsSymmetric) (ψ : K) (hψ : ‖ψ‖ = 1) :
    expect (A ^ 2) ψ ^ 2 ≤ expect (A ^ 4) ψ := by
  have h4 : A ^ 4 = (A ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4, ex_sq _ (sq_symm A hA)]
  have h0 := ex_sq_nonneg A hA ψ
  have h1 : expect (A ^ 2) ψ ≤ ‖(A ^ 2) ψ‖ := by
    calc expect (A ^ 2) ψ = RCLike.re (inner ℂ ψ ((A ^ 2) ψ)) := rfl
      _ ≤ ‖inner ℂ ψ ((A ^ 2) ψ)‖ := RCLike.re_le_norm _
      _ ≤ ‖ψ‖ * ‖(A ^ 2) ψ‖ := norm_inner_le_norm _ _
      _ = ‖(A ^ 2) ψ‖ := by rw [hψ, one_mul]
  nlinarith

lemma gradSq_nonneg {Ω : Type*} [Fintype Ω] {d : ℕ} (φ : Ω → K →ₗ[ℂ] K)
    (hφ : ∀ x, (φ x).IsSymmetric) (c : Ω → Fin d → Ω → ℝ) (x : Ω) (ψ : K) :
    0 ≤ expect (gradSq φ c x) ψ := by
  unfold gradSq
  rw [ex_sum]
  apply Finset.sum_nonneg
  intro j _
  have hB : (gradComp φ c x j).IsSymmetric := by
    intro u v
    simp only [gradComp, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inner_smul_left, inner_smul_right, hφ y u v]
    simp
  have := ex_sq_nonneg _ hB ψ
  rw [pow_two] at this
  exact this

lemma ham_ex {Ω : Type*} [Fintype Ω] (a : ℝ) (d : ℕ) (m0sq lam0 : ℝ) (φ π : Ω → K →ₗ[ℂ] K)
    (c : Ω → Fin d → Ω → ℝ) (ψ : K) :
    expect (hamiltonian a d m0sq lam0 φ π c) ψ = ∑ x, a ^ d *
      (1 / 2 * expect (π x ^ 2) ψ + 1 / 2 * expect (gradSq φ c x) ψ +
        (m0sq / 2 * expect (φ x ^ 2) ψ + lam0 / 24 * expect (φ x ^ 4) ψ)) := by
  unfold hamiltonian onSitePotential
  rw [ex_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e1]
  simp only [ex_add, ex_smul]

end aux
end PhiFourQSim
namespace PhiFourQSim

lemma sum_lb {Ω : Type*} [Fintype Ω] (e : Ω → ℝ) (c : ℝ) (x : Ω) (h : ∀ y, c ≤ e y) :
    e x + ((Fintype.card Ω : ℝ) - 1) * c ≤ ∑ y, e y := by
  classical
  rw [← Finset.add_sum_erase Finset.univ e (Finset.mem_univ x)]
  have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase x) e c (fun y _ => h y)
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul] at h1
  have hc : 1 ≤ Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [Nat.cast_sub hc, Nat.cast_one] at h1
  linarith

lemma site_lb (m lam t q : ℝ) (hl : 0 < lam) (hq : t ^ 2 ≤ q) :
    lam / 24 * (t + 6 * m / lam) ^ 2 - 3 * m ^ 2 / (2 * lam) ≤ m / 2 * t + lam / 24 * q := by
  have : lam / 24 * (t + 6 * m / lam) ^ 2 - 3 * m ^ 2 / (2 * lam) = m / 2 * t + lam / 24 * t ^ 2 := by
    field_simp; ring
  rw [this]; nlinarith

lemma sq_form (m lam t : ℝ) (hl : 0 < lam) :
    (t + 6 * m / lam) ^ 2 = 24 / lam * (m / 2 * t + lam / 24 * t ^ 2) + 36 * m ^ 2 / lam ^ 2 := by
  field_simp; ring

end PhiFourQSim

open PhiFourQSim in
theorem solution {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a : ℝ) (d : ℕ) (m0sq lam0 E : ℝ) (ha : 0 < a) (hm : m0sq ≤ 0) (hlam : 0 < lam0)
    (φ π : Ω → K →ₗ[ℂ] K) (hφ : ∀ x, (φ x).IsSymmetric) (hπ : ∀ x, (π x).IsSymmetric)
    (c : Ω → Fin d → Ω → ℝ) (ψ : K) (hψ : ‖ψ‖ = 1)
    (hE : expect (hamiltonian a d m0sq lam0 φ π c) ψ ≤ E) (x : Ω) :
    expect (φ x ^ 2) ψ ≤
      -(24 * m0sq / lam0) +
        Real.sqrt (36 * m0sq ^ 2 / lam0 ^ 2 +
          24 / (lam0 * a ^ d) * (E + 3 * (physVol Ω a d - a ^ d) * m0sq ^ 2 / (2 * lam0))) ∧
    expect (π x ^ 2) ψ ≤ 2 / a ^ d * (E + 3 * physVol Ω a d * m0sq ^ 2 / (2 * lam0)) := by
  have had : 0 < a ^ d := pow_pos ha d
  rw [ham_ex] at hE
  set U : ℝ := -(3 * m0sq ^ 2 / (2 * lam0)) with hU
  set e : Ω → ℝ := fun y => a ^ d *
      (1 / 2 * expect (π y ^ 2) ψ + 1 / 2 * expect (gradSq φ c y) ψ +
        (m0sq / 2 * expect (φ y ^ 2) ψ + lam0 / 24 * expect (φ y ^ 4) ψ)) with he
  have hq : ∀ y, expect (φ y ^ 2) ψ ^ 2 ≤ expect (φ y ^ 4) ψ := fun y =>
    ex_sq_le _ (hφ y) ψ hψ
  have hsl : ∀ y, U + lam0 / 24 * (expect (φ y ^ 2) ψ + 6 * m0sq / lam0) ^ 2 ≤
      m0sq / 2 * expect (φ y ^ 2) ψ + lam0 / 24 * expect (φ y ^ 4) ψ := by
    intro y
    have := site_lb m0sq lam0 _ _ hlam (hq y)
    rw [hU]; linarith
  have hpi := fun y => ex_sq_nonneg _ (hπ y) ψ
  have hg := fun y => gradSq_nonneg φ hφ c y ψ
  have hlb : ∀ y, a ^ d * U ≤ e y := by
    intro y
    have h5 : 0 ≤ lam0 / 24 * (expect (φ y ^ 2) ψ + 6 * m0sq / lam0) ^ 2 := by positivity
    have := hsl y
    have h7 := hpi y
    have h8 := hg y
    simp only [he]
    apply le_trans (le_of_eq (mul_comm _ _)) 
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ had.le
    linarith
  set P := expect (π x ^ 2) ψ with hP
  set t := expect (φ x ^ 2) ψ with ht
  have hex : a ^ d * (1 / 2 * P + (m0sq / 2 * t + lam0 / 24 * expect (φ x ^ 4) ψ)) ≤ e x := by
    simp only [he]
    have := hg x
    apply mul_le_mul_of_nonneg_left _ had.le
    linarith
  have hsum := sum_lb e (a ^ d * U) x hlb
  have hcard : ((Fintype.card Ω : ℝ) - 1) * (a ^ d * U) = -(3 * (physVol Ω a d - a ^ d) * m0sq ^ 2 / (2 * lam0)) := by
    unfold physVol; rw [hU]; ring
  have hcard2 : (Fintype.card Ω : ℝ) * (a ^ d * U) = -(3 * physVol Ω a d * m0sq ^ 2 / (2 * lam0)) := by
    unfold physVol; rw [hU]; ring
  have hE' : e x + ((Fintype.card Ω : ℝ) - 1) * (a ^ d * U) ≤ E := le_trans hsum hE
  rw [hcard] at hE'
  have hs := hsl x
  have h5 : 0 ≤ lam0 / 24 * (t + 6 * m0sq / lam0) ^ 2 := by positivity
  have hP0 := hpi x
  constructor
  · set X := E + 3 * (physVol Ω a d - a ^ d) * m0sq ^ 2 / (2 * lam0) with hX
    have hu : a ^ d * (m0sq / 2 * t + lam0 / 24 * t ^ 2) ≤ X := by
      have hq' := hq x
      have : m0sq / 2 * t + lam0 / 24 * t ^ 2 ≤ m0sq / 2 * t + lam0 / 24 * expect (φ x ^ 4) ψ := by
        nlinarith
      have := mul_le_mul_of_nonneg_left this had.le
      have hp := mul_nonneg had.le hP0
      rw [hX]; nlinarith
    have hu' : m0sq / 2 * t + lam0 / 24 * t ^ 2 ≤ X / a ^ d := by
      rw [le_div_iff₀ had]; linarith
    have hsq := sq_form m0sq lam0 t hlam
    have hD : (t + 6 * m0sq / lam0) ^ 2 ≤ 36 * m0sq ^ 2 / lam0 ^ 2 + 24 / (lam0 * a ^ d) * X := by
      rw [hsq]
      have : 24 / lam0 * (m0sq / 2 * t + lam0 / 24 * t ^ 2) ≤ 24 / lam0 * (X / a ^ d) :=
        mul_le_mul_of_nonneg_left hu' (by positivity)
      have e2 : 24 / lam0 * (X / a ^ d) = 24 / (lam0 * a ^ d) * X := by
        field_simp
      linarith
    have h1 := Real.abs_le_sqrt hD
    have h2 := (abs_le.mp h1).2
    have h3 : 6 * m0sq / lam0 ≥ 24 * m0sq / lam0 := by
      apply div_le_div_of_nonneg_right _ hlam.le
      linarith
    have : -(24 * m0sq / lam0) ≥ -(6 * m0sq / lam0) := by linarith
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ had]
    have hu : U ≤ m0sq / 2 * t + lam0 / 24 * expect (φ x ^ 4) ψ := by linarith
    have : a ^ d * (1 / 2 * P + U) ≤ a ^ d * (1 / 2 * P + (m0sq / 2 * t + lam0 / 24 * expect (φ x ^ 4) ψ)) :=
      mul_le_mul_of_nonneg_left (by linarith) had.le
    have e3 : (Fintype.card Ω : ℝ) * (a ^ d * U) = ((Fintype.card Ω : ℝ) - 1) * (a ^ d * U) + a ^ d * U := by ring
    rw [hcard2, hcard] at e3
    nlinarith

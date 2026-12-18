-- Prove2me | solution 1 for CliffStabSim.Update.hook_square_commutes
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:17:19.399864+00:00
-- url     : https://prove2.me/submissions/e3ed6055-bb17-41ca-bab6-4c2a94d6c6c2

import Mathlib
import Definitions.hex_8a.hex_7e.Def_CliffStabSim_Update_Factorization
import Theorems.hex_3a.hex_e3.Thm_CliffStabSim_Update_appendix_B_1

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open CliffStabSim.Update

namespace HSq

variable {n : ℕ}

theorem pauliX_unitary (x : Fin n → ZMod 2) :
    GoodQLTC.pauliX x * (GoodQLTC.pauliX x)ᴴ = 1 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, GoodQLTC.pauliX, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (a - x)]
  · by_cases h : a = c
    · subst h; simp
    · have : ¬ c = a - x + x := by rw [sub_add_cancel]; exact Ne.symm h
      simp [h, this, Ne.symm h]
  · intro b _ hb
    have : ¬ a = b + x := by intro h'; apply hb; rw [h']; simp
    simp [this]
  · simp

theorem pauliZ_unitary (z : Fin n → ZMod 2) :
    GoodQLTC.pauliZ z * (GoodQLTC.pauliZ z)ᴴ = 1 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, GoodQLTC.pauliZ, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = c
    · subst h
      simp only [if_true]
      rw [star_pow, star_neg, star_one, ← mul_pow]
      norm_num
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem pauliXZ_unitary (x z : Fin n → ZMod 2) : pauliXZ x z * (pauliXZ x z)ᴴ = 1 := by
  unfold pauliXZ
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (GoodQLTC.pauliZ z),
    pauliZ_unitary, Matrix.one_mul, pauliX_unitary]

theorem isPauli_unitary {A : Op n} (hA : IsPauli A) : A * Aᴴ = 1 := by
  obtain ⟨k, x, z, rfl⟩ := hA
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, pauliXZ_unitary, smul_smul]
  have : Complex.I ^ k * star (Complex.I ^ k) = 1 := by
    rw [star_pow, ← mul_pow]
    simp
  rw [this, one_smul]

theorem pauliXZ_zero : pauliXZ (0 : Fin n → ZMod 2) 0 = 1 := by
  unfold pauliXZ
  have hX : GoodQLTC.pauliX (0 : Fin n → ZMod 2) = 1 := by
    ext a b; simp [GoodQLTC.pauliX, Matrix.one_apply]
  have hZ : GoodQLTC.pauliZ (0 : Fin n → ZMod 2) = 1 := by
    ext a b; simp [GoodQLTC.pauliZ, Matrix.one_apply]
  rw [hX, hZ, Matrix.one_mul]

theorem isPauli_one : IsPauli (1 : Op n) := ⟨0, 0, 0, by rw [pow_zero, one_smul, pauliXZ_zero]⟩

theorem clifford_unitary {U : Op n} (hU : IsClifford U) : U * Uᴴ = 1 := by
  have hA := hU 1 isPauli_one
  rw [Matrix.mul_one] at hA
  set A := U * Uᴴ with hAdef
  have hpsd : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose U
  have hherm : Aᴴ = A := hpsd.isHermitian
  have hsq : A * A = 1 := by
    have := isPauli_unitary hA
    rwa [hherm] at this
  have hpd : (A + 1).PosDef := by
    rw [add_comm]; exact Matrix.PosDef.add_posSemidef Matrix.PosDef.one hpsd
  have hdet : IsUnit (A + 1).det := (hpd.det_pos).ne'.isUnit
  have hinv : IsUnit (A + 1) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have h0 : (A - 1) * (A + 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hsq, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul]
    abel
  have : A - 1 = 0 := by
    obtain ⟨u, hu⟩ := hinv
    have := congrArg (· * (u⁻¹ : (Op n)ˣ).val) h0
    simp only [Matrix.zero_mul] at this
    rw [← hu, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
    exact this
  exact sub_eq_zero.mp this

theorem unitary_comm {U : Op n} (h : U * Uᴴ = 1) : Uᴴ * U = 1 := mul_eq_one_comm.mp h

theorem factor_unitary (F : FactoredGens n) {U : Op n} (hU : U ∈ factorSet F) : U * Uᴴ = 1 := by
  obtain ⟨j, hj⟩ := hU
  rcases F.factor_spec j U hj with ⟨hP, _⟩ | ⟨hC, _, _⟩
  · exact isPauli_unitary hP
  · exact clifford_unitary hC

theorem gcomm_unitary {A B : Op n} (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    gcomm A B * (gcomm A B)ᴴ = 1 := by
  have hA' := unitary_comm hA
  have hB' := unitary_comm hB
  unfold gcomm
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᴴ B, hB', Matrix.one_mul, ← Matrix.mul_assoc Aᴴ A, hA', Matrix.one_mul,
    ← Matrix.mul_assoc B Bᴴ, hB, Matrix.one_mul, hA]

theorem dressing_unitary (F : FactoredGens n) {D : Op n} (hD : D ∈ dressings F) : D * Dᴴ = 1 := by
  rcases hD with ⟨E, hE, U, hU, rfl⟩ | ⟨C, hC, rfl⟩
  · apply gcomm_unitary _ (factor_unitary F hU)
    rcases hE with ⟨q, a, b, rfl⟩ | hE
    · exact pauliXZ_unitary _ _
    · exact factor_unitary F hE.1
  · have hCu := factor_unitary F hC.1
    have hCu' := unitary_comm hCu
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Cᴴ C, hCu', Matrix.one_mul, hCu']

end HSq

open HSq in
theorem solution {n : ℕ} (F : FactoredGens n)
    (h91 : ∀ D ∈ pauliDressings F, ∀ D' ∈ pauliDressings F, Commute D D') :
    ∀ C ∈ LC F,
      (∀ D ∈ dressings F, D * (Cᴴ * Cᴴ) = (Cᴴ * Cᴴ) * D) ∧
        ∀ C' ∈ LC F, gcomm (Cᴴ * Cᴴ) C' = 1 ∨ gcomm (Cᴴ * Cᴴ) C' = -1 := by
  have hB1 := CliffStabSim.Update.appendix_B_1 F h91
  intro C hC
  have hCu := factor_unitary F hC.1
  have hCu' := unitary_comm hCu
  refine ⟨fun D hD => ?_, fun C' hC' => ?_⟩
  · have hDu' := unitary_comm (dressing_unitary F hD)
    -- `C D C† D† = ±1` gives `D C† = ± C† D`
    have key : ∀ s : ℂ, gcomm C D = s • (1 : Op n) → D * Cᴴ = s • (Cᴴ * D) := by
      intro s hs
      have h1 : C * D * Cᴴ = s • D := by
        have := congrArg (· * D) hs
        simp only [gcomm] at this
        rw [Matrix.mul_assoc (C * D * Cᴴ), hDu', Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
        exact this
      have := congrArg (Cᴴ * ·) h1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hCu', Matrix.one_mul, Matrix.mul_smul] at this
      exact this
    rcases hB1 C hC D hD with h | h
    · have hk := key 1 (by rw [h, one_smul])
      rw [one_smul] at hk
      rw [← Matrix.mul_assoc, hk, Matrix.mul_assoc, hk, Matrix.mul_assoc]
    · have hk := key (-1) (by rw [h, neg_one_smul])
      rw [← Matrix.mul_assoc, hk, Matrix.smul_mul, Matrix.mul_assoc, hk, Matrix.mul_smul, smul_smul]
      norm_num
      rw [Matrix.mul_assoc]
  · have hD : Cᴴ * Cᴴ ∈ dressings F := Or.inr ⟨C, hC, rfl⟩
    have hswap : gcomm (Cᴴ * Cᴴ) C' = (gcomm C' (Cᴴ * Cᴴ))ᴴ := by
      unfold gcomm
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hswap]
    rcases hB1 C' hC' (Cᴴ * Cᴴ) hD with h | h
    · left; rw [h, Matrix.conjTranspose_one]
    · right; rw [h, Matrix.conjTranspose_neg, Matrix.conjTranspose_one]

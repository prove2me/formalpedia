-- Prove2me | solution 1 for QAdvOpNorm.theorem_5_16
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:09:30.194847+00:00
-- url     : https://prove2.me/submissions/3732ac8d-6fb8-4ac4-89a8-4f85afdf5e40
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Definitions.hex_45.hex_8f.Def_QAdvOpNorm_Games
import Theorems.hex_2f.hex_84.Thm_QAdvOpNorm_theorem_4_5
import Theorems.hex_0b.hex_74.Thm_QAdvOpNorm_lemma_4_6
import Theorems.hex_6f.hex_f7.Thm_QAdvOpNorm_lemma_5_14

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open QAdvOpNorm
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace A8W

open QAdvOpNorm Matrix

/-- The primitive root `e^{2πi/m}`. -/
noncomputable def Z (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

lemma omega_eq_pow (m k : ℕ) : omega m k = Z m ^ k := by
  unfold omega Z
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma star_Z (m : ℕ) : star (Z m) = (Z m)⁻¹ := by
  unfold Z
  rw [← Complex.exp_neg]
  have : star (Complex.exp (2 * Real.pi * Complex.I / m)) =
      Complex.exp (star (2 * Real.pi * Complex.I / m)) := (Complex.exp_conj _).symm
  rw [this]
  congr 1
  simp [Complex.conj_ofReal]
  ring

lemma Z_ne (m : ℕ) : Z m ≠ 0 := Complex.exp_ne_zero _

lemma dft_orth (m : ℕ) (hm : 0 < m) (a b : Fin m) :
    ∑ v : Fin m, star (dftInv m v a) * dftInv m v b = if a = b then 1 else 0 := by
  have hprim : IsPrimitiveRoot (Z m) m := Complex.isPrimitiveRoot_exp m (Nat.pos_iff_ne_zero.mp hm)
  have hsq : ((Real.sqrt (m : ℝ))⁻¹ : ℂ) * ((Real.sqrt (m : ℝ))⁻¹ : ℂ) = 1 / m := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; ring
  have hstar_s : star (((Real.sqrt (m : ℝ))⁻¹ : ℂ)) = ((Real.sqrt (m : ℝ))⁻¹ : ℂ) := by
    simp [Complex.conj_ofReal]
  have hterm : ∀ v : Fin m, star (dftInv m v a) * dftInv m v b =
      (1 / m) * ((Z m) ^ (a : ℕ) * (Z m)⁻¹ ^ (b : ℕ)) ^ (v : ℕ) := by
    intro v
    unfold dftInv
    rw [star_mul', star_star, hstar_s, omega_eq_pow, omega_eq_pow, star_pow, star_Z]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have e : ((Real.sqrt (m : ℝ))⁻¹ : ℂ) * Z m ^ ((a : ℕ) * (v : ℕ)) *
        (((Real.sqrt (m : ℝ))⁻¹ : ℂ) * (Z m)⁻¹ ^ ((b : ℕ) * (v : ℕ))) =
        (((Real.sqrt (m : ℝ))⁻¹ : ℂ) * ((Real.sqrt (m : ℝ))⁻¹ : ℂ)) *
          (Z m ^ ((a : ℕ) * (v : ℕ)) * (Z m)⁻¹ ^ ((b : ℕ) * (v : ℕ))) := by ring
    rw [e, hsq]
  simp only [hterm, ← Finset.mul_sum]
  set x := (Z m) ^ (a : ℕ) * (Z m)⁻¹ ^ (b : ℕ) with hx
  have hsum : ∑ v : Fin m, x ^ (v : ℕ) = ∑ v ∈ Finset.range m, x ^ v :=
    Fin.sum_univ_eq_sum_range (fun v => x ^ v) m
  rw [hsum]
  by_cases hab : a = b
  · subst hab
    have hx1 : x = 1 := by rw [hx, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (Z_ne m))]
    rw [hx1, if_pos rfl]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  · rw [if_neg hab]
    have hxm : x ^ m = 1 := by
      have hZm : Z m ^ m = 1 := hprim.pow_eq_one
      calc x ^ m = (Z m ^ m) ^ (a : ℕ) * ((Z m ^ m)⁻¹) ^ (b : ℕ) := by rw [hx]; ring
        _ = 1 := by rw [hZm]; simp
    have hx1 : x ≠ 1 := by
      intro h
      apply hab
      have h2 : (Z m) ^ (a : ℕ) = (Z m) ^ (b : ℕ) := by
        rw [hx, inv_pow] at h
        have := Z_ne m
        field_simp at h
        exact h
      exact Fin.ext (hprim.pow_inj a.isLt b.isLt h2)
    rw [geom_sum_eq hx1, hxm, sub_self, zero_div, mul_zero]

lemma dftInv_unitary (m : ℕ) (hm : 0 < m) : IsUnitaryMat (dftInv m) := by
  unfold IsUnitaryMat
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply]
  exact dft_orth m hm a b

/-! ### Generic unitarity lemmas -/

lemma unitary_block {Zt X Y : Type} [Fintype Zt] [DecidableEq Zt] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (e : Zt ≃ X × Y) (F : Matrix X X ℂ) (hF : IsUnitaryMat F)
    (U : Matrix Zt Zt ℂ) (hU : ∀ r c, U r c = if (e r).2 = (e c).2 then F (e r).1 (e c).1 else 0) :
    IsUnitaryMat U := by
  unfold IsUnitaryMat at *
  rw [Matrix.mem_unitaryGroup_iff'] at *
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, hU]
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  have hF' : ∀ a b, ∑ x, star (F x a) * F x b = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hF a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  have inner : ∀ x : X, ∑ y : Y, star (if y = (e r).2 then F x (e r).1 else 0) *
      (if y = (e c).2 then F x (e c).1 else 0) =
      if (e r).2 = (e c).2 then star (F x (e r).1) * F x (e c).1 else 0 := by
    intro x
    rw [Finset.sum_eq_single (e r).2]
    · simp only [if_true]
      by_cases h : (e r).2 = (e c).2
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, mul_zero]
    · intro y _ hy
      rw [if_neg hy, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [inner]
  by_cases h2 : (e r).2 = (e c).2
  · simp only [if_pos h2]
    rw [hF']
    by_cases h1 : (e r).1 = (e c).1
    · rw [if_pos h1, if_pos]
      apply e.injective
      exact Prod.ext h1 h2
    · rw [if_neg h1, if_neg]
      intro hrc; apply h1; rw [hrc]
  · simp only [if_neg h2, Finset.sum_const_zero]
    rw [if_neg]
    intro hrc; apply h2; rw [hrc]

lemma unitary_perm {Zt : Type} [Fintype Zt] [DecidableEq Zt] (f : Zt ≃ Zt) (U : Matrix Zt Zt ℂ)
    (hU : ∀ r c, U r c = if r = f c then 1 else 0) : IsUnitaryMat U := by
  unfold IsUnitaryMat
  rw [Matrix.mem_unitaryGroup_iff']
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, hU]
  rw [Finset.sum_eq_single (f r)]
  · simp only [if_true, star_one, one_mul]
    by_cases h : r = c
    · subst h; simp
    · rw [if_neg (fun h' => h (f.injective h')), if_neg h]
  · intro x _ hx
    rw [if_neg hx, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma unitary_diag {Zt : Type} [Fintype Zt] [DecidableEq Zt] (d : Zt → ℂ)
    (hd : ∀ r, star (d r) * d r = 1) : IsUnitaryMat (Matrix.diagonal d) := by
  unfold IsUnitaryMat
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext r
  exact hd r

lemma unitary_one {Zt : Type} [Fintype Zt] [DecidableEq Zt] : IsUnitaryMat (1 : Matrix Zt Zt ℂ) :=
  Submonoid.one_mem _

lemma normSq_unifAmp (ι : Type) [Fintype ι] : Complex.normSq (unifAmp ι) = 1 / Fintype.card ι := by
  unfold unifAmp
  rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]

lemma star_omega_mul (m k : ℕ) : star (omega m k) * omega m k = 1 := by
  rw [omega_eq_pow, star_pow, star_Z, ← mul_pow, inv_mul_cancel₀ (Z_ne m), one_pow]

/-! ### Well-formedness of the four games -/

lemma yaoBox_WF (N : ℕ) (hN : 0 < N) : (yaoBox N hN).WF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ∑ r : (Fin N × Fin 2) × (Fin N × Fin 2 × (Fin N × Fin 2)), Complex.normSq
      (unifAmp (Fin N) * unifAmp (Fin 2) *
        (if r.2.1 = r.1.1 ∧ r.2.2.1 = 0 ∧ r.2.2.2 = (⟨0, hN⟩, 0) then 1 else 0)) = 1
    rw [Fintype.sum_prod_type]
    have hin : ∀ c : Fin N × Fin 2, ∑ p : Fin N × Fin 2 × (Fin N × Fin 2), Complex.normSq
        (unifAmp (Fin N) * unifAmp (Fin 2) *
          (if p.1 = c.1 ∧ p.2.1 = 0 ∧ p.2.2 = (⟨0, hN⟩, 0) then 1 else 0)) =
        Complex.normSq (unifAmp (Fin N)) * Complex.normSq (unifAmp (Fin 2)) := by
      intro c
      rw [Finset.sum_eq_single (c.1, 0, (⟨0, hN⟩, 0))]
      · simp [Complex.normSq_mul]
      · intro p _ hp
        rw [if_neg]
        · simp
        · rintro ⟨h1, h2, h3⟩
          apply hp
          ext <;> simp_all
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hin, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      normSq_unifAmp, nsmul_eq_mul]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  · intro i _
    exact unitary_one
  · intro i _
    show IsUnitaryMat (if i = 0 then Matrix.diagonal fun r : (Fin N × Fin 2) × (Fin N × Fin 2 × (Fin N × Fin 2)) =>
        if r.2.2.2.1 = r.1.1 ∧ r.2.2.2.2 = 1 then (-1 : ℂ) else 1 else 1)
    split_ifs
    · apply unitary_diag
      intro r
      split_ifs <;> simp
    · exact unitary_one
  · intro i _
    by_cases h : i = 0
    · subst h
      exact unitary_one
    · have hU : (yaoBox N hN).verify.U i = fun r c => if r.1.1 = c.1.1 ∧ r.2 = c.2 then
          dftInv 2 r.1.2 c.1.2 else 0 := if_neg h
      rw [hU]
      let e : (Fin N × Fin 2) × (Fin N × Fin 2 × (Fin N × Fin 2)) ≃
          Fin 2 × (Fin N × (Fin N × Fin 2 × (Fin N × Fin 2))) :=
        { toFun := fun r => (r.1.2, (r.1.1, r.2))
          invFun := fun p => ((p.2.1, p.1), p.2.2)
          left_inv := fun r => rfl
          right_inv := fun p => rfl }
      apply unitary_block e (dftInv 2) (dftInv_unitary 2 two_pos)
      intro r c
      simp only [e, Equiv.coe_fn_mk, Prod.mk.injEq]
      exact if_congr Iff.rfl rfl rfl

lemma permInv_WF (N : ℕ) (hN : 0 < N) : (permInv N hN).WF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ∑ r : (Fin N × Fin N) × (Fin N × Fin N × (Fin N × Fin N)), Complex.normSq
      (unifAmp (Fin N) * unifAmp (Fin N) *
        (if r.2.1 = r.1.1 ∧ r.2.2.1 = ⟨0, hN⟩ ∧ r.2.2.2 = (⟨0, hN⟩, ⟨0, hN⟩) then 1 else 0)) = 1
    rw [Fintype.sum_prod_type]
    have hin : ∀ c : Fin N × Fin N, ∑ p : Fin N × Fin N × (Fin N × Fin N), Complex.normSq
        (unifAmp (Fin N) * unifAmp (Fin N) *
          (if p.1 = c.1 ∧ p.2.1 = ⟨0, hN⟩ ∧ p.2.2 = (⟨0, hN⟩, ⟨0, hN⟩) then 1 else 0)) =
        Complex.normSq (unifAmp (Fin N)) * Complex.normSq (unifAmp (Fin N)) := by
      intro c
      rw [Finset.sum_eq_single (c.1, ⟨0, hN⟩, (⟨0, hN⟩, ⟨0, hN⟩))]
      · simp [Complex.normSq_mul]
      · intro p _ hp
        rw [if_neg]
        · simp
        · rintro ⟨h1, h2, h3⟩
          apply hp
          ext <;> simp_all
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hin, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      normSq_unifAmp, nsmul_eq_mul]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  · intro i _
    exact unitary_one
  · intro i _
    exact unitary_one
  · intro i _
    by_cases h : i = 0
    · subst h
      exact unitary_one
    · have hU : (permInv N hN).verify.U i = fun r c => if r.1.1 = c.1.1 ∧ r.2 = c.2 then
          dftInv N r.1.2 c.1.2 else 0 := if_neg h
      rw [hU]
      let e : (Fin N × Fin N) × (Fin N × Fin N × (Fin N × Fin N)) ≃
          Fin N × (Fin N × (Fin N × Fin N × (Fin N × Fin N))) :=
        { toFun := fun r => (r.1.2, (r.1.1, r.2))
          invFun := fun p => ((p.2.1, p.1), p.2.2)
          left_inv := fun r => rfl
          right_inv := fun p => rfl }
      apply unitary_block e (dftInv N) (dftInv_unitary N hN)
      intro r c
      simp only [e, Equiv.coe_fn_mk, Prod.mk.injEq]
      exact if_congr Iff.rfl rfl rfl

lemma prg_WF (N M : ℕ) (hN : 0 < N) (hM : 0 < M) : (prg N M hN hM).WF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ∑ r : (Fin 2 × Fin N × Fin M) × (Fin M × Fin 2 × (Fin N × Fin M)), Complex.normSq
      (unifAmp (Fin 2 × Fin N × Fin M) * unifAmp (Fin M) *
        (if r.2.2.1 = 0 ∧ r.2.2.2 = (⟨0, hN⟩, ⟨0, hM⟩) then 1 else 0)) = 1
    rw [Fintype.sum_prod_type]
    have hin : ∀ c : Fin 2 × Fin N × Fin M, ∑ p : Fin M × Fin 2 × (Fin N × Fin M), Complex.normSq
        (unifAmp (Fin 2 × Fin N × Fin M) * unifAmp (Fin M) *
          (if p.2.1 = 0 ∧ p.2.2 = (⟨0, hN⟩, ⟨0, hM⟩) then 1 else 0)) =
        M * (Complex.normSq (unifAmp (Fin 2 × Fin N × Fin M)) * Complex.normSq (unifAmp (Fin M))) := by
      intro c
      rw [Fintype.sum_prod_type]
      have hin2 : ∀ y : Fin M, ∑ q : Fin 2 × (Fin N × Fin M), Complex.normSq
          (unifAmp (Fin 2 × Fin N × Fin M) * unifAmp (Fin M) *
            (if (y, q).2.1 = 0 ∧ (y, q).2.2 = (⟨0, hN⟩, ⟨0, hM⟩) then 1 else 0)) =
          Complex.normSq (unifAmp (Fin 2 × Fin N × Fin M)) * Complex.normSq (unifAmp (Fin M)) := by
        intro y
        rw [Finset.sum_eq_single (0, (⟨0, hN⟩, ⟨0, hM⟩))]
        · simp [Complex.normSq_mul]
        · intro q _ hq
          rw [if_neg]
          · simp
          · rintro ⟨h1, h2⟩
            apply hq
            ext <;> simp_all
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl (fun y _ => hin2 y)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun c _ => hin c)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      normSq_unifAmp, nsmul_eq_mul]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  · intro i _
    by_cases h : i = 0
    · subst h
      apply unitary_diag
      intro r
      split_ifs
      · exact star_omega_mul _ _
      · simp
    · have hU : (prg N M hN hM).sample.U i = fun r c => if r.1 = c.1 ∧ r.2.2 = c.2.2 then
          dftInv M r.2.1 c.2.1 else 0 := if_neg h
      rw [hU]
      let e : (Fin 2 × Fin N × Fin M) × (Fin M × Fin 2 × (Fin N × Fin M)) ≃
          Fin M × ((Fin 2 × Fin N × Fin M) × (Fin 2 × (Fin N × Fin M))) :=
        { toFun := fun r => (r.2.1, (r.1, r.2.2))
          invFun := fun p => (p.2.1, (p.1, p.2.2))
          left_inv := fun r => rfl
          right_inv := fun p => rfl }
      apply unitary_block e (dftInv M) (dftInv_unitary M hM)
      intro r c
      simp only [e, Equiv.coe_fn_mk, Prod.mk.injEq]
      exact if_congr Iff.rfl rfl rfl
  · intro i _
    exact unitary_one
  · intro i _
    exact unitary_one


end A8W

open A8W

/-- Theorem 5.16 (QAI bound for salted permutation inversion game; arXiv:2609.37467v1, p. 29).
Let `PermInv_S` be the salted permutation inversion game with salt space `[K]`. For all integers
`S, T ≥ 0` and `K, N ≥ 1`, `δ^QAI_{PermInv_S}(S, T) = O(S(T + 1)/(KN) + (T + 1)²/N)`: there is a
universal `C > 0` with `δ^QAI_{PermInv_S}(S, T) ≤ C (S(T + 1)/(KN) + (T + 1)²/N)`. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (S T : ℕ),
      advQAI (saltedGame (permInv N hN) K hK) S T ≤
        C * ((S : ℝ) * (T + 1) / (K * N) + ((T : ℝ) + 1) ^ 2 / N) := by
  obtain ⟨C₀, hC₀, h514⟩ := QAdvOpNorm.lemma_5_14
  refine ⟨9 * C₀, by positivity, ?_⟩
  intro K N hK hN S T
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hcut : ∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg (permInv N hN).Pub T A),
      alg.WF → ∀ P : ℕ, sizeNorm ((BaseModel.qrpm N hN).projLe P) (purOp (permInv N hN) alg) ≤
        C₀ * ((T : ℝ) + 1) ^ 2 / N + C₀ * P / N := by
    intro A _ _ alg halg P
    refine le_trans ((h514 N hN T A alg halg).2 P) (le_trans (min_le_right _ _) (le_of_eq ?_))
    ring
  have hD := QAdvOpNorm.lemma_4_6 (BaseModel.qrpm N hN) (permInv N hN) (A8W.permInv_WF N hN) rfl T
    (C₀ * ((T : ℝ) + 1) ^ 2 / N) C₀ N (by positivity) hC₀ hN' hcut
  have h45 := QAdvOpNorm.theorem_4_5 (BaseModel.qrpm N hN) (permInv N hN) (A8W.permInv_WF N hN) T
    1 N _ _ hD S K hK
  have hr : Game.r (Ω := (BaseModel.qrpm N hN).space) (permInv N hN) T = 2 * (T + 1) := by
    show 2 * (0 + T + 1) = 2 * (T + 1); ring
  rw [hr, Real.rpow_one] at h45
  have hmax : ((max 1 (2 * (T + 1)) : ℕ) : ℝ) = 2 * ((T : ℝ) + 1) := by
    rw [max_eq_right (by omega)]; push_cast; ring
  rw [hmax] at h45
  have hA : 0 ≤ (S : ℝ) * (T + 1) := by positivity
  have hB : 1 ≤ (T : ℝ) + 1 := by have : (0 : ℝ) ≤ T := Nat.cast_nonneg T; linarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  set X := (S : ℝ) * (T + 1) / (K * N) with hXdef
  set Y := ((T : ℝ) + 1) ^ 2 / N with hYdef
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hin : 2 * (C₀ * ((T : ℝ) + 1) ^ 2 / N + C₀ * (2 * ((T : ℝ) + 1) - 1) / N) +
      2 * C₀ * ((S : ℝ) * ((2 * (T + 1) : ℕ) : ℝ) / (K * N)) ≤ C₀ * (6 * Y + 4 * X) := by
    have e1 : C₀ * (2 * ((T : ℝ) + 1) - 1) / N ≤ C₀ * (2 * Y) := by
      rw [hYdef]
      have : (2 * ((T : ℝ) + 1) - 1) ≤ 2 * ((T : ℝ) + 1) ^ 2 := by nlinarith
      calc C₀ * (2 * ((T : ℝ) + 1) - 1) / N ≤ C₀ * (2 * ((T : ℝ) + 1) ^ 2) / N := by
            apply div_le_div_of_nonneg_right _ hN'.le
            exact mul_le_mul_of_nonneg_left this hC₀.le
        _ = C₀ * (2 * (((T : ℝ) + 1) ^ 2 / N)) := by ring
    have e2 : C₀ * ((T : ℝ) + 1) ^ 2 / N = C₀ * Y := by rw [hYdef]; ring
    have e3 : 2 * C₀ * ((S : ℝ) * ((2 * (T + 1) : ℕ) : ℝ) / (K * N)) = C₀ * (4 * X) := by
      rw [hXdef]; push_cast; ring
    rw [e2, e3]
    nlinarith
  calc advQAI (saltedGame (permInv N hN) K hK) S T
      ≤ Real.sqrt 2 * (2 * (C₀ * ((T : ℝ) + 1) ^ 2 / N + C₀ * (2 * ((T : ℝ) + 1) - 1) / N) +
          2 * C₀ * ((S : ℝ) * ((2 * (T + 1) : ℕ) : ℝ) / (K * N))) := h45
    _ ≤ Real.sqrt 2 * (C₀ * (6 * Y + 4 * X)) := mul_le_mul_of_nonneg_left hin hs0
    _ ≤ 9 * C₀ * ((S : ℝ) * (T + 1) / (K * N) + ((T : ℝ) + 1) ^ 2 / N) := by
        rw [← hXdef, ← hYdef]
        have h6 : 0 ≤ C₀ * (6 * Y + 4 * X) := by positivity
        nlinarith [mul_nonneg hC₀.le hX0, mul_nonneg hC₀.le hY0]


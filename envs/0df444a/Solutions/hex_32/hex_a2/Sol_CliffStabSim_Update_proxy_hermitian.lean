-- Prove2me | solution 1 for CliffStabSim.Update.proxy_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:17:13.014739+00:00
-- url     : https://prove2.me/submissions/e704ba11-2b5a-4be8-b91d-9556c60fee0c

import Mathlib
import Definitions.hex_9a.hex_ab.Def_CliffStabSim_Update_Proxy

open Matrix
open CliffStabSim.Update
open scoped ComplexOrder

namespace A4Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(-1)^{val a}` for `a ∈ F₂`. -/
noncomputable def sg (a : ZMod 2) : ℂ := (-1 : ℂ) ^ (ZMod.val a)

lemma val_one2 : ZMod.val (1 : ZMod 2) = 1 := rfl

lemma sg_zero : sg 0 = 1 := by simp [sg]

lemma sg_one : sg 1 = -1 := by simp [sg, val_one2]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [sg_zero]
  · simp [sg_zero, sg_one]
  · simp [sg_zero, sg_one]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, sg_zero, sg_one]; norm_num

lemma sg_cases (a : ZMod 2) : sg a = 1 ∨ sg a = -1 := by
  rcases zmod2_cases a with rfl | rfl
  · left; exact sg_zero
  · right; exact sg_one

lemma star_sg (a : ZMod 2) : star (sg a) = sg a := by
  rcases sg_cases a with h | h <;> rw [h] <;> simp

lemma pZ_eq (z : ι → ZMod 2) :
    GoodQLTC.pauliZ z = Matrix.diagonal (fun b => sg (z ⬝ᵥ b)) := by
  ext b' b
  by_cases h : b' = b
  · subst h; simp [GoodQLTC.pauliZ, sg]
  · simp [GoodQLTC.pauliZ, h]

omit [Fintype ι] [DecidableEq ι] in
lemma add_self_fn (x : ι → ZMod 2) : x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x i = t
  fin_cases t <;> rfl

lemma pX_mul (x y : ι → ZMod 2) :
    GoodQLTC.pauliX x * GoodQLTC.pauliX y = GoodQLTC.pauliX (x + y) := by
  ext b' b
  simp only [GoodQLTC.pauliX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (b + y)]
  simp only [Finset.mem_univ, if_true]
  rw [add_assoc, add_comm y x]

lemma pX_zero : GoodQLTC.pauliX (0 : ι → ZMod 2) = 1 := by
  ext b' b
  simp [GoodQLTC.pauliX, Matrix.one_apply]

lemma pZ_zero : GoodQLTC.pauliZ (0 : ι → ZMod 2) = 1 := by
  rw [pZ_eq]
  simp [sg]

lemma pX_mul_self (x : ι → ZMod 2) : GoodQLTC.pauliX x * GoodQLTC.pauliX x = 1 := by
  rw [pX_mul, add_self_fn, pX_zero]

lemma pZ_mul (z w : ι → ZMod 2) :
    GoodQLTC.pauliZ z * GoodQLTC.pauliZ w = GoodQLTC.pauliZ (z + w) := by
  rw [pZ_eq, pZ_eq, pZ_eq, Matrix.diagonal_mul_diagonal]
  congr 1
  ext b
  rw [add_dotProduct, sg_add]

lemma pZ_mul_self (z : ι → ZMod 2) : GoodQLTC.pauliZ z * GoodQLTC.pauliZ z = 1 := by
  rw [pZ_mul, add_self_fn, pZ_zero]

lemma pX_ct (x : ι → ZMod 2) : (GoodQLTC.pauliX x)ᴴ = GoodQLTC.pauliX x := by
  ext b' b
  simp only [GoodQLTC.pauliX, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : b' = b + x
  · have h2 : b = b' + x := by rw [h, add_assoc, add_self_fn, add_zero]
    rw [if_pos h2, if_pos h, star_one]
  · have h2 : ¬ b = b' + x := by
      intro h2; apply h; rw [h2, add_assoc, add_self_fn, add_zero]
    rw [if_neg h2, if_neg h, star_zero]

lemma pZ_ct (z : ι → ZMod 2) : (GoodQLTC.pauliZ z)ᴴ = GoodQLTC.pauliZ z := by
  rw [pZ_eq, Matrix.diagonal_conjTranspose]
  congr 1
  ext b
  simp [star_sg]

lemma pZ_pX (z x : ι → ZMod 2) :
    GoodQLTC.pauliZ z * GoodQLTC.pauliX x
      = sg (z ⬝ᵥ x) • (GoodQLTC.pauliX x * GoodQLTC.pauliZ z) := by
  rw [pZ_eq]
  ext b' b
  rw [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [GoodQLTC.pauliX, Matrix.of_apply, smul_eq_mul]
  by_cases h : b' = b + x
  · subst h
    rw [dotProduct_add, sg_add]
    simp only [if_true]
    ring
  · simp [h]

variable {n : ℕ}

lemma pXZ_mul_ct (x z : Fin n → ZMod 2) : pauliXZ x z * (pauliXZ x z)ᴴ = 1 := by
  unfold pauliXZ
  rw [Matrix.conjTranspose_mul, pX_ct, pZ_ct, Matrix.mul_assoc,
    ← Matrix.mul_assoc (GoodQLTC.pauliZ z), pZ_mul_self, Matrix.one_mul, pX_mul_self]

lemma pXZ_mul (x z y w : Fin n → ZMod 2) :
    pauliXZ x z * pauliXZ y w = sg (z ⬝ᵥ y) • pauliXZ (x + y) (z + w) := by
  unfold pauliXZ
  calc GoodQLTC.pauliX x * GoodQLTC.pauliZ z * (GoodQLTC.pauliX y * GoodQLTC.pauliZ w)
      = GoodQLTC.pauliX x * (GoodQLTC.pauliZ z * GoodQLTC.pauliX y) * GoodQLTC.pauliZ w := by
        simp only [Matrix.mul_assoc]
    _ = GoodQLTC.pauliX x * (sg (z ⬝ᵥ y) • (GoodQLTC.pauliX y * GoodQLTC.pauliZ z))
          * GoodQLTC.pauliZ w := by rw [pZ_pX]
    _ = sg (z ⬝ᵥ y) • ((GoodQLTC.pauliX x * GoodQLTC.pauliX y)
          * (GoodQLTC.pauliZ z * GoodQLTC.pauliZ w)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = sg (z ⬝ᵥ y) • (GoodQLTC.pauliX (x + y) * GoodQLTC.pauliZ (z + w)) := by
        rw [pX_mul, pZ_mul]

lemma pXZ_sq (x z : Fin n → ZMod 2) : pauliXZ x z * pauliXZ x z = sg (z ⬝ᵥ x) • 1 := by
  rw [pXZ_mul, add_self_fn, add_self_fn]
  unfold pauliXZ
  rw [pX_zero, pZ_zero, Matrix.one_mul]

lemma I_pow_star_mul (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [star_pow, ← mul_pow]
  have : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I]; simp
  rw [this, one_pow]

lemma pauli_mul_ct {E : Op n} (hE : IsPauli E) : E * Eᴴ = 1 := by
  obtain ⟨k, x, z, rfl⟩ := hE
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_mul_ct,
    mul_comm, I_pow_star_mul, one_smul]

lemma sign_mul {s t : ℂ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    s * t = 1 ∨ s * t = -1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

lemma pauli_sq {E : Op n} (hE : IsPauli E) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ E * E = s • 1 := by
  obtain ⟨k, x, z, rfl⟩ := hE
  refine ⟨Complex.I ^ k * Complex.I ^ k * sg (z ⬝ᵥ x), ?_, ?_⟩
  · have h1 : Complex.I ^ k * Complex.I ^ k = (-1) ^ k := by
      rw [← mul_pow, Complex.I_mul_I]
    rw [h1]
    exact sign_mul (neg_one_pow_eq_or ℂ k) (sg_cases _)
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_sq, smul_smul]

lemma pauli_comm {P Q : Op n} (hP : IsPauli P) (hQ : IsPauli Q) :
    ∃ u : ℂ, (u = 1 ∨ u = -1) ∧ P * Q = u • (Q * P) := by
  obtain ⟨a, x, z, rfl⟩ := hP
  obtain ⟨b, y, w, rfl⟩ := hQ
  refine ⟨sg (z ⬝ᵥ y) * sg (w ⬝ᵥ x), sign_mul (sg_cases _) (sg_cases _), ?_⟩
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_mul]
  rw [add_comm y x, add_comm w z]
  have hw : sg (w ⬝ᵥ x) * sg (w ⬝ᵥ x) = 1 := by
    rcases sg_cases (w ⬝ᵥ x) with h | h <;> rw [h] <;> norm_num
  congr 1
  linear_combination (-(Complex.I ^ a * Complex.I ^ b * sg (z ⬝ᵥ y))) * hw

lemma isPauli_one : IsPauli (1 : Op n) :=
  ⟨0, 0, 0, by simp [pauliXZ, pX_zero, pZ_zero]⟩

lemma clifford_unitary {C : Op n} (hC : IsClifford C) : C * Cᴴ = 1 := by
  have hQ := hC 1 isPauli_one
  rw [Matrix.mul_one] at hQ
  have hQh : (C * Cᴴ)ᴴ = C * Cᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQQ : (C * Cᴴ) * (C * Cᴴ) = 1 := by
    have := pauli_mul_ct hQ
    rwa [hQh] at this
  have hpsd : (C * Cᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
  have hpd : (1 + C * Cᴴ).PosDef := Matrix.PosDef.one.add_posSemidef hpsd
  have hunit : IsUnit (1 + C * Cᴴ) := hpd.isUnit
  have h0 : (1 + C * Cᴴ) * (1 - C * Cᴴ) = 0 := by
    have : (1 + C * Cᴴ) * (1 - C * Cᴴ) = 1 - (C * Cᴴ) * (C * Cᴴ) := by noncomm_ring
    rw [this, hQQ, sub_self]
  have h1 := hunit.mul_right_eq_zero.mp h0
  exact (sub_eq_zero.mp h1).symm

/-- A Pauli operator equals `s` times its adjoint for a sign `s`. -/
lemma pauli_ct_eq {E : Op n} (hE : IsPauli E) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ Eᴴ = s • E := by
  obtain ⟨s, hs, hsq⟩ := pauli_sq hE
  refine ⟨s, hs, ?_⟩
  have hEE : Eᴴ * E = 1 := mul_eq_one_comm.mp (pauli_mul_ct hE)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : E * (s • E) = 1 := by rw [Matrix.mul_smul, hsq, smul_smul, hss, one_smul]
  calc Eᴴ = Eᴴ * (E * (s • E)) := by rw [h1, Matrix.mul_one]
    _ = (Eᴴ * E) * (s • E) := by rw [Matrix.mul_assoc]
    _ = s • E := by rw [hEE, Matrix.one_mul]


/-- Unitarity `A A† = I`. -/
def Uni (A : Op n) : Prop := A * Aᴴ = 1

lemma uni_ct_mul {A : Op n} (h : Uni A) : Aᴴ * A = 1 := mul_eq_one_comm.mp h

lemma uni_mul {A B : Op n} (hA : Uni A) (hB : Uni B) : Uni (A * B) := by
  unfold Uni at *
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

lemma uni_ct {A : Op n} (hA : Uni A) : Uni Aᴴ := by
  unfold Uni
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp hA

lemma uni_gcomm {A B : Op n} (hA : Uni A) (hB : Uni B) : Uni (gcomm A B) := by
  unfold gcomm
  exact uni_mul (uni_mul (uni_mul hA hB) (uni_ct hA)) (uni_ct hB)

lemma uni_one : Uni (1 : Op n) := by
  unfold Uni
  simp

lemma uni_list_prod (l : List (Op n)) (h : ∀ U ∈ l, Uni U) : Uni l.prod := by
  induction l with
  | nil => simpa using (uni_one (n := n))
  | cons a l ih =>
    rw [List.prod_cons]
    exact uni_mul (h a List.mem_cons_self) (ih (fun U hU => h U (List.mem_cons_of_mem _ hU)))

lemma uni_factor (F : FactoredGens n) {U : Op n} (hU : U ∈ factorSet F) : Uni U := by
  obtain ⟨j, hj⟩ := hU
  rcases F.factor_spec j U hj with ⟨hP, _⟩ | ⟨hC, _, _⟩
  · exact pauli_mul_ct hP
  · exact clifford_unitary hC

lemma uni_gen (F : FactoredGens n) (j : Fin n) : Uni (F.gen j) := by
  rw [F.gen_eq j]
  exact uni_list_prod _ (fun U hU => uni_factor F ⟨j, hU⟩)

lemma isPauli_single (q : Fin n) (a b : ZMod 2) : IsPauli (singlePauli q a b) :=
  ⟨0, Pi.single q a, Pi.single q b, by simp [singlePauli]⟩

lemma uni_dataError (F : FactoredGens n) {E : Op n} (hE : E ∈ dataErrors F) : Uni E := by
  rcases hE with ⟨q, a, b, rfl⟩ | ⟨hfac, _⟩
  · exact pauli_mul_ct (isPauli_single q a b)
  · exact uni_factor F hfac

lemma uni_dressing (F : FactoredGens n) {D : Op n} (hD : D ∈ dressings F) : Uni D := by
  rcases hD with ⟨E, hE, U, hU, rfl⟩ | ⟨C, ⟨hC, _⟩, rfl⟩
  · exact uni_gcomm (uni_dataError F hE) (uni_factor F hU)
  · exact uni_mul (uni_ct (uni_factor F hC)) (uni_ct (uni_factor F hC))

lemma uni_phase (k : ℕ) : Uni ((Complex.I ^ k) • (1 : Op n)) := by
  unfold Uni
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_one, mul_comm, I_pow_star_mul, one_smul]

lemma gcomm_phase {A : Op n} (hA : Uni A) (k : ℕ) :
    gcomm A ((Complex.I ^ k) • (1 : Op n)) = (1 : ℂ) • 1 := by
  unfold gcomm
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one]
  rw [hA, I_pow_star_mul]

lemma gcomm_one' {A : Op n} (hA : Uni A) : gcomm A 1 = (1 : ℂ) • 1 := by
  unfold gcomm
  rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one, hA, one_smul]

lemma gcomm_mul_of_scalar {A D1 D2 : Op n} (hA : Uni A) (s2 : ℂ)
    (h2 : gcomm A D2 = s2 • 1) : gcomm A (D1 * D2) = s2 • gcomm A D1 := by
  have hAA : Aᴴ * A = 1 := uni_ct_mul hA
  unfold gcomm at *
  calc A * (D1 * D2) * Aᴴ * (D1 * D2)ᴴ
      = (A * D1 * Aᴴ) * (A * D2 * Aᴴ * D2ᴴ) * D1ᴴ := by
        rw [Matrix.conjTranspose_mul]
        calc A * (D1 * D2) * Aᴴ * (D2ᴴ * D1ᴴ)
            = A * D1 * (Aᴴ * A) * D2 * Aᴴ * D2ᴴ * D1ᴴ := by
              rw [hAA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (A * D1 * Aᴴ) * (A * D2 * Aᴴ * D2ᴴ) * D1ᴴ := by simp only [Matrix.mul_assoc]
    _ = s2 • (A * D1 * Aᴴ * D1ᴴ) := by
        rw [h2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

lemma comm_of_gcomm {A D : Op n} (hA : Uni A) (hD : Uni D) {s : ℂ}
    (h : gcomm A D = s • 1) : A * D = s • (D * A) := by
  have hAA : Aᴴ * A = 1 := uni_ct_mul hA
  have hDD : Dᴴ * D = 1 := uni_ct_mul hD
  calc A * D = (A * D * Aᴴ * Dᴴ) * D * A := by
        calc A * D = A * D * (Aᴴ * A) := by rw [hAA, Matrix.mul_one]
          _ = A * D * Aᴴ * (Dᴴ * D) * A := by rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (A * D * Aᴴ * Dᴴ) * D * A := by simp only [Matrix.mul_assoc]
    _ = s • (D * A) := by
        unfold gcomm at h
        rw [h, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

end A4Pauli

open A4Pauli in
theorem solution {n : ℕ} (F : FactoredGens n) (P : Fin n → Op n)
    (hP : IsValidProxySet F P) (j : Fin n) (hG : (F.gen j)ᴴ = F.gen j)
    (D : Op n) (hD : D ∈ accDressings F) (hM : (D * F.gen j)ᴴ = D * F.gen j) :
    (D * P j)ᴴ = D * P j := by
  have hGu : Uni (F.gen j) := uni_gen F j
  have hPu : Uni (P j) := pauli_mul_ct (hP.1 j).1
  have hPh : (P j)ᴴ = P j := (hP.1 j).2
  -- Every accumulated dressing is unitary and has the same scalar commutator `±1` with the
  -- generator and with its proxy.
  have key : ∀ D ∈ accDressings F, Uni D ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      gcomm (F.gen j) D = s • 1 ∧ gcomm (P j) D = s • 1 := by
    intro D hD
    induction hD using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨k, rfl⟩
      · obtain ⟨h1, h2⟩ := hP.2.1 j x hx
        refine ⟨uni_dressing F hx, ?_⟩
        rcases h1 with h1 | h1
        · exact ⟨1, Or.inl rfl, by rw [h1, one_smul], by rw [h2, h1, one_smul]⟩
        · exact ⟨-1, Or.inr rfl, by rw [h1, neg_one_smul], by rw [h2, h1, neg_one_smul]⟩
      · exact ⟨uni_phase k, 1, Or.inl rfl, gcomm_phase hGu k, gcomm_phase hPu k⟩
    | one => exact ⟨uni_one, 1, Or.inl rfl, gcomm_one' hGu, gcomm_one' hPu⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hux, s, hs, hGx, hPx⟩ := hx
      obtain ⟨huy, t, ht, hGy, hPy⟩ := hy
      refine ⟨uni_mul hux huy, t * s, sign_mul ht hs, ?_, ?_⟩
      · rw [gcomm_mul_of_scalar hGu t hGy, hGx, smul_smul]
      · rw [gcomm_mul_of_scalar hPu t hPy, hPx, smul_smul]
  obtain ⟨hDu, s, hs, hGs, hPs⟩ := key D hD
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hDD : Dᴴ * D = 1 := uni_ct_mul hDu
  have hDD' : D * Dᴴ = 1 := hDu
  have hGG : F.gen j * (F.gen j)ᴴ = 1 := hGu
  -- `G D = s D G` and `P D = s D P`.
  have hGD : F.gen j * D = s • (D * F.gen j) := comm_of_gcomm hGu hDu hGs
  have hPD : P j * D = s • (D * P j) := comm_of_gcomm hPu hDu hPs
  -- Hermiticity of `D G`: `G D† = D G`.
  have hM' : F.gen j * Dᴴ = D * F.gen j := by
    rw [← hM, Matrix.conjTranspose_mul, hG]
  -- Hence `D† G = s G D† = s D G`, so `D† = s D`.
  have hDG : Dᴴ * F.gen j = s • (F.gen j * Dᴴ) := by
    calc Dᴴ * F.gen j = Dᴴ * (F.gen j * D) * Dᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hDD', Matrix.mul_one]
      _ = s • (F.gen j * Dᴴ) := by
          rw [hGD, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
  have hDct : Dᴴ = s • D := by
    calc Dᴴ = Dᴴ * F.gen j * (F.gen j)ᴴ := by rw [Matrix.mul_assoc, hGG, Matrix.mul_one]
      _ = s • D := by
          rw [hDG, hM', Matrix.smul_mul, Matrix.mul_assoc, hGG, Matrix.mul_one]
  -- Conclusion: `(D P)† = P D† = s P D = s² D P = D P`.
  rw [Matrix.conjTranspose_mul, hPh, hDct, Matrix.mul_smul, hPD, smul_smul, hss, one_smul]

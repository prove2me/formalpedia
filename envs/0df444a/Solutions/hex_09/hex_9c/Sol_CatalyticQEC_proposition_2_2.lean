-- Prove2me | solution 1 for CatalyticQEC.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:47:03.475425+00:00
-- url     : https://prove2.me/submissions/6e90ede2-2ae8-43ea-83df-0bef7d554692

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

open CatalyticQEC

namespace P2M_099ccee6

lemma z2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma sum_z2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ t, f t = f 0 + f 1 :=
  Fin.sum_univ_two f

def M1 (z' x' z x : ZMod 2) (a b : ZMod 2) : ℂ := ∑ t, star (pauli1 z' x' t a) * pauli1 z x t b

lemma M1_trace (z' x' z x : ZMod 2) :
    ∑ a, M1 z' x' z x a a = if z' = z ∧ x' = x then 2 else 0 := by
  rcases z2_cases z' with rfl | rfl <;> rcases z2_cases x' with rfl | rfl <;>
    rcases z2_cases z with rfl | rfl <;> rcases z2_cases x with rfl | rfl <;>
    simp [M1, pauli1, pauliX, pauliZ, pauliY, sum_z2] <;> norm_num

lemma M1_00 (x' z x : ZMod 2) :
    M1 0 x' z x 0 0 = if x' = x then (if z = 1 ∧ x = 1 then Complex.I else 1) else 0 := by
  rcases z2_cases x' with rfl | rfl <;>
    rcases z2_cases z with rfl | rfl <;> rcases z2_cases x with rfl | rfl <;>
    simp [M1, pauli1, pauliX, pauliZ, pauliY, sum_z2]

lemma M1_self (z x a b : ZMod 2) : M1 z x z x a b = if a = b then 1 else 0 := by
  rcases z2_cases z with rfl | rfl <;> rcases z2_cases x with rfl | rfl <;>
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [M1, pauli1, pauliX, pauliZ, pauliY, sum_z2]

def J {k ℓ c : ℕ} (m : Bits (Fin k)) (y : Bits (Fin c)) : Bits (CanonReg k ℓ c) :=
  Sum.elim m (Sum.elim 0 y)

lemma canonU0_apply (k ℓ c : ℕ) (x : Bits (CanonReg k ℓ c)) (m : Bits (Fin k)) (y : Bits (Fin c)) :
    canonU0 k ℓ c x (m, y) = if x = J m y then 1 else 0 := by
  unfold canonU0
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext i
    rcases i with i | i | i
    · exact congrFun h1 i
    · exact congrFun h2 i
    · exact congrFun h3 i
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

noncomputable def sc (c : ℕ) : ℂ := ((Real.sqrt 2 : ℂ) ^ c)⁻¹

lemma canonEnc_apply (k ℓ c : ℕ) (x : Bits (CanonReg k ℓ c)) (y : Bits (Fin c)) (m : Bits (Fin k)) :
    canonEnc k ℓ c (x, y) m = if x = J m y then sc c else 0 := by
  simp only [canonEnc, eaEncIso, Matrix.mul_apply, Matrix.kroneckerMap_apply, appendEbits, ebitVec,
    Fintype.sum_prod_type, Matrix.one_apply, Fintype.card_fin]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, mul_one]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : b = z
    · subst h1; simp [Ne.symm hb]
    · simp [h1]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [canonU0_apply, sc]

lemma sc_sq (c : ℕ) : star (sc c) * sc c * (2 : ℂ) ^ c = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  have hs : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  unfold sc
  rw [star_inv₀, star_pow, hs, ← mul_inv, ← pow_add, ← two_mul, pow_mul, h2]
  field_simp

noncomputable def W (k ℓ c : ℕ) (u : SympVec (CanonReg k ℓ c)) :
    Matrix (Bits (CanonReg k ℓ c) × Bits (Fin c)) (Bits (Fin k)) ℂ :=
  (pauliN u ⊗ₖ (1 : Matrix (Bits (Fin c)) (Bits (Fin c)) ℂ)) * canonEnc k ℓ c

lemma W_apply (k ℓ c : ℕ) (u : SympVec (CanonReg k ℓ c)) (x : Bits (CanonReg k ℓ c))
    (y : Bits (Fin c)) (m : Bits (Fin k)) :
    W k ℓ c u (x, y) m = pauliN u x (J m y) * sc c := by
  simp only [W, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    canonEnc_apply]
  simp only [mul_ite, mul_zero, mul_one]
  rw [Finset.sum_eq_single (J m y) (fun b _ hb => by
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : y = z
    · subst h1; simp [hb]
    · simp [h1]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

lemma WW_apply (k ℓ c : ℕ) (u u' : SympVec (CanonReg k ℓ c)) (m' m : Bits (Fin k)) :
    ((W k ℓ c u')ᴴ * W k ℓ c u) m' m =
      star (sc c) * sc c * ∑ y : Bits (Fin c),
        ∏ i, M1 (u'.1 i) (u'.2 i) (u.1 i) (u.2 i) (J m' y i) (J m y i) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [conjTranspose_apply, W_apply, pauliN, star_mul', star_prod]
  have : ∀ x : Bits (CanonReg k ℓ c),
      (∏ i, star (pauli1 (u'.1 i) (u'.2 i) (x i) (J m' y i))) * star (sc c) *
        ((∏ i, pauli1 (u.1 i) (u.2 i) (x i) (J m y i)) * sc c) =
      star (sc c) * sc c * ∏ i, (star (pauli1 (u'.1 i) (u'.2 i) (x i) (J m' y i)) *
        pauli1 (u.1 i) (u.2 i) (x i) (J m y i)) := by
    intro x; rw [Finset.prod_mul_distrib]; ring
  simp only [this, ← Finset.mul_sum]
  congr 1
  have h := Fintype.prod_sum (fun (i : CanonReg k ℓ c) (t : ZMod 2) =>
    star (pauli1 (u'.1 i) (u'.2 i) t (J m' y i)) * pauli1 (u.1 i) (u.2 i) t (J m y i))
  simp only [M1]
  exact h.symm


abbrev Syn (ℓ c : ℕ) := (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2)

lemma prod_split {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) (a b : Fin ℓ → ZMod 2)
    (a₁ a₂ : Fin c → ZMod 2) (a' b' : Fin ℓ → ZMod 2) (a₁' a₂' : Fin c → ZMod 2)
    (m' m : Bits (Fin k)) (y : Bits (Fin c)) :
    ∏ i, M1 ((s0Error α β a' b' a₁' a₂').1 i) ((s0Error α β a' b' a₁' a₂').2 i)
        ((s0Error α β a b a₁ a₂).1 i) ((s0Error α β a b a₁ a₂).2 i) (J m' y i) (J m y i) =
      (∏ i : Fin k, M1 (α (a', a₁', a₂') i) (β (a', a₁', a₂') i) (α (a, a₁, a₂) i)
          (β (a, a₁, a₂) i) (m' i) (m i)) *
      ((∏ i : Fin ℓ, M1 (b' i) (a' i) (b i) (a i) 0 0) *
       (∏ j : Fin c, M1 (a₂' j) (a₁' j) (a₂ j) (a₁ j) (y j) (y j))) := by
  simp only [Fintype.prod_sum_type, s0Error, J, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

lemma prod_delta {ι : Type} [Fintype ι] (m' m : ι → ZMod 2) :
    (∏ i, (if m' i = m i then (1 : ℂ) else 0)) = if m' = m then 1 else 0 := by
  by_cases h : m' = m
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

noncomputable def cph {ℓ : ℕ} (a b : Fin ℓ → ZMod 2) : ℂ :=
  ∏ i, (if b i = 1 ∧ a i = 1 then Complex.I else 1)

lemma cph_norm {ℓ : ℕ} (a b : Fin ℓ → ZMod 2) : star (cph a b) * cph a b = 1 := by
  unfold cph
  rw [star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> simp

lemma cph_zero {ℓ : ℕ} (a : Fin ℓ → ZMod 2) : cph a 0 = 1 := by
  unfold cph
  apply Finset.prod_eq_one
  intro i _
  simp

lemma key {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) (a b : Fin ℓ → ZMod 2)
    (a₁ a₂ : Fin c → ZMod 2) (a' : Fin ℓ → ZMod 2) (a₁' a₂' : Fin c → ZMod 2) :
    (W k ℓ c (s0Error α β a' 0 a₁' a₂'))ᴴ * W k ℓ c (s0Error α β a b a₁ a₂) =
      if (a', a₁', a₂') = (a, a₁, a₂) then cph a b • (1 : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ)
      else 0 := by
  ext m' m
  rw [WW_apply]
  simp only [prod_split]
  have hy : ∀ (A B : ℂ), (∑ y : Bits (Fin c), A * (B *
      ∏ j : Fin c, M1 (a₂' j) (a₁' j) (a₂ j) (a₁ j) (y j) (y j))) =
      A * (B * ∏ j : Fin c, (if a₂' j = a₂ j ∧ a₁' j = a₁ j then 2 else 0)) := by
    intro A B
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    rw [← Fintype.prod_sum (fun (j : Fin c) (t : ZMod 2) => M1 (a₂' j) (a₁' j) (a₂ j) (a₁ j) t t)]
    exact Finset.prod_congr rfl (fun j _ => M1_trace _ _ _ _)
  rw [hy]
  simp only [Pi.zero_apply, M1_00]
  by_cases hs : (a', a₁', a₂') = (a, a₁, a₂)
  · rw [if_pos hs]
    simp only [Prod.mk.injEq] at hs
    obtain ⟨h1, h2, h3⟩ := hs
    subst a' a₁' a₂'
    simp only [M1_self, prod_delta, and_self, if_true, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h1 : (∏ x : Fin ℓ, if b x = 1 ∧ a x = 1 then Complex.I else 1) = cph a b := rfl
    rw [h1]
    have h2 := sc_sq c
    split_ifs
    · linear_combination (cph a b) * h2
    · simp
  · rw [if_neg hs, Matrix.zero_apply]
    have : (∏ x : Fin ℓ, if a' x = a x then (if b x = 1 ∧ a x = 1 then Complex.I else 1) else 0) *
        ∏ j : Fin c, (if a₂' j = a₂ j ∧ a₁' j = a₁ j then (2 : ℂ) else 0) = 0 := by
      by_cases ha : a' = a
      · subst ha
        have : ¬ (a₁' = a₁ ∧ a₂' = a₂) := fun h => hs (by rw [h.1, h.2])
        have : ∃ j, ¬ (a₂' j = a₂ j ∧ a₁' j = a₁ j) := by
          by_contra hcon
          simp only [not_exists, not_not] at hcon
          exact this ⟨funext fun j => (hcon j).2, funext fun j => (hcon j).1⟩
        obtain ⟨j, hj⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, if_false]), mul_zero]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, if_false]), zero_mul]
    linear_combination (star (sc c) * sc c * ∏ i : Fin k, M1 (α (a', a₁', a₂') i)
      (β (a', a₁', a₂') i) (α (a, a₁, a₂) i) (β (a, a₁, a₂) i) (m' i) (m i)) * this


noncomputable def V {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) (s : Syn ℓ c) :
    Matrix (Bits (CanonReg k ℓ c) × Bits (Fin c)) (Bits (Fin k)) ℂ :=
  W k ℓ c (s0Error α β s.1 0 s.2.1 s.2.2)

lemma VW {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) (s : Syn ℓ c) (a b : Fin ℓ → ZMod 2)
    (a₁ a₂ : Fin c → ZMod 2) :
    (V α β s)ᴴ * W k ℓ c (s0Error α β a b a₁ a₂) =
      if s = (a, a₁, a₂) then cph a b • (1 : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) else 0 := by
  unfold V
  rw [key]

lemma VV {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) (s s' : Syn ℓ c) :
    (V α β s')ᴴ * V α β s = if s' = s then 1 else 0 := by
  show (V α β s')ᴴ * W k ℓ c (s0Error α β s.1 0 s.2.1 s.2.2) = _
  rw [VW, cph_zero, one_smul]

lemma card_eq (k ℓ c : ℕ) :
    Fintype.card (Syn ℓ c) * Fintype.card (Bits (Fin k)) =
      Fintype.card (Bits (CanonReg k ℓ c) × Bits (Fin c)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_fin]
  ring

open scoped ComplexOrder in
lemma complete {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) :
    ∑ s : Syn ℓ c, V α β s * (V α β s)ᴴ = 1 := by
  set P := ∑ s : Syn ℓ c, V α β s * (V α β s)ᴴ with hP
  have hPH : Pᴴ = P := by
    rw [hP, conjTranspose_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hPP : P * P = P := by
    rw [hP, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum, Finset.sum_eq_single s]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V α β s)ᴴ, VV, if_pos rfl, Matrix.one_mul]
    · intro s' _ hs'
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V α β s)ᴴ, VV, if_neg (Ne.symm hs'),
        Matrix.zero_mul, Matrix.mul_zero]
    · simp
  have htr : trace P = (Fintype.card (Bits (CanonReg k ℓ c) × Bits (Fin c)) : ℂ) := by
    have ht : ∀ s : Syn ℓ c, trace (V α β s * (V α β s)ᴴ) = (Fintype.card (Bits (Fin k)) : ℂ) := by
      intro s; rw [trace_mul_comm, VV, if_pos rfl, trace_one]
    rw [hP, trace_sum, Finset.sum_congr rfl (fun s _ => ht s)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← card_eq k ℓ c]
    push_cast; ring
  set Q : Matrix (Bits (CanonReg k ℓ c) × Bits (Fin c)) (Bits (CanonReg k ℓ c) × Bits (Fin c)) ℂ :=
    1 - P with hQ
  have hQH : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hPH]
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel
  have htrQ : trace Q = 0 := by rw [hQ, trace_sub, trace_one, htr]; simp
  have hQ0 : Q = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hQH, hQQ, htrQ])
  exact (sub_eq_zero.mp hQ0).symm

noncomputable def Dec {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) :
    Superop (Bits (CanonReg k ℓ c) × Bits (Fin c)) (Bits (Fin k)) :=
  krausMap (fun i : Fin (Fintype.card (Syn ℓ c)) => (V α β ((Fintype.equivFin (Syn ℓ c)).symm i))ᴴ)

lemma Dec_cptp {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) : IsCPTP (Dec α β) := by
  refine ⟨_, _, ?_, rfl⟩
  unfold IsKrausTP
  simp only [conjTranspose_conjTranspose]
  rw [Equiv.sum_comp (Fintype.equivFin (Syn ℓ c)).symm (fun s => V α β s * (V α β s)ᴴ)]
  exact complete α β

lemma Dec_correct {k ℓ c : ℕ} (α β : Syn ℓ c → (Fin k → ZMod 2)) (a b : Fin ℓ → ZMod 2)
    (a₁ a₂ : Fin c → ZMod 2) (ρ : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    Dec α β (conjMap (W k ℓ c (s0Error α β a b a₁ a₂)) ρ) = ρ := by
  unfold Dec krausMap conjMap
  rw [Equiv.sum_comp (Fintype.equivFin (Syn ℓ c)).symm
    (fun s => (V α β s)ᴴ * (W k ℓ c (s0Error α β a b a₁ a₂) * ρ *
      (W k ℓ c (s0Error α β a b a₁ a₂))ᴴ) * (V α β s)ᴴᴴ)]
  have hterm : ∀ s : Syn ℓ c, (V α β s)ᴴ * (W k ℓ c (s0Error α β a b a₁ a₂) * ρ *
      (W k ℓ c (s0Error α β a b a₁ a₂))ᴴ) * (V α β s)ᴴᴴ =
      ((V α β s)ᴴ * W k ℓ c (s0Error α β a b a₁ a₂)) * ρ *
        ((V α β s)ᴴ * W k ℓ c (s0Error α β a b a₁ a₂))ᴴ := by
    intro s
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm, VW]
  rw [Finset.sum_eq_single (a, a₁, a₂)]
  · rw [if_pos rfl, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm, cph_norm, one_smul]
  · intro s _ hs
    rw [if_neg hs, Matrix.zero_mul, Matrix.zero_mul]
  · simp

end P2M_099ccee6

theorem solution (k ℓ c : ℕ)
    (α β : (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2) → (Fin k → ZMod 2)) :
    ∃ D : Superop (Bits (CanonReg k ℓ c) × Bits (Fin c)) (Bits (Fin k)),
      IsCPTP D ∧ ∀ u ∈ S0 α β, CorrectsPauliError (canonEnc k ℓ c) D u := by
  refine ⟨P2M_099ccee6.Dec α β, P2M_099ccee6.Dec_cptp α β, ?_⟩
  rintro u ⟨a, b, a₁, a₂, rfl⟩ ρ
  exact P2M_099ccee6.Dec_correct α β a b a₁ a₂ ρ

-- Prove2me | solution 1 for DHRUniq.nielsen_theorem
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T18:02:49.491407+00:00
-- url     : https://prove2.me/submissions/2a14db0d-9de0-43a7-8161-1fa38b809aaa

import Mathlib
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_7e.hex_ec.Def_DHRUniq_IsSchmidtDecomp
import Definitions.hex_f9.hex_76.Def_DHRUniq_IsLQCC
import Definitions.hex_7e.hex_62.Def_DHRUniq_Majorizes
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState

open Matrix Kronecker
open scoped MatrixOrder ComplexOrder
open DHRUniq
open ObliviousRSP (pureState)

/-! ### Part 1: Basic PSD, unitary, and spectral helpers -/

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hr, by simp⟩

private lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2

private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem

private lemma posSemidef_eq_sqrt_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]

private lemma posSemidef_diagonal_ofReal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have h : Matrix.diagonal (fun i => (d i : ℂ)) =
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd i)]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ =
      (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ)ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ) =
      (CFC.sqrt D * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_diag_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [star_one, one_mul, mul_one] at h
  exact (Complex.le_def.mp h).1

private lemma posSemidef_sum {ι n : Type} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_pureState {n : Type} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    (pureState v).PosSemidef := by
  let R : Matrix (Fin 1) n ℂ := Matrix.of fun _ j => star (v j)
  have h : pureState v = Rᴴ * R := by
    ext i j
    simp [R, pureState, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self R

private lemma posSemidef_transpose {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hA
  let S := (CFC.sqrt A).map star
  have h2 : Aᵀ = Sᴴ * S := by
    conv_lhs => rw [h1]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      S, Matrix.map_apply, star_star, mul_comm]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self S

private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]

private lemma trace_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose, Matrix.one_mul]

/-! ### Part 2: Ky Fan k-norm and its variational characterization -/

private lemma exists_antitone_equiv {n : Type} [Fintype n] (f : n → ℝ) :
    ∃ e : Fin (Fintype.card n) ≃ n, Antitone (f ∘ e) := by
  let e0 := (Fintype.equivFin n).symm
  let g : Fin (Fintype.card n) → ℝ := f ∘ e0
  let σ : Equiv.Perm (Fin (Fintype.card n)) :=
    Tuple.sort (fun i => OrderDual.toDual (g i))
  refine ⟨σ.trans e0, ?_⟩
  intro i j hij
  exact Tuple.monotone_sort (fun k => OrderDual.toDual (g k)) hij

private lemma filter_lt_card_le (m k : ℕ) :
    (Finset.univ.filter (fun j : Fin m => j.val < k)).card ≤ k := by
  have h1 : (Finset.univ.filter (fun j : Fin m => j.val < k)).card =
      ((Finset.univ.filter (fun j : Fin m => j.val < k)).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [h1]
  have hsub : (Finset.univ.filter (fun j : Fin m => j.val < k)).image Fin.val ⊆ Finset.range k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma kyFan_1d_bound {m : ℕ} (d α : Fin m → ℝ) (hd_anti : Antitone d)
    (hd_nonneg : ∀ i, 0 ≤ d i) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∀ i, α i ≤ 1)
    (k : ℕ) (hα_sum : ∑ i, α i ≤ k) :
    ∑ i, α i * d i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), d i := by
  by_cases hkm : m ≤ k
  · have hfilt : Finset.univ.filter (fun i : Fin m => i.val < k) = Finset.univ := by
      ext i; simp [Nat.lt_of_lt_of_le i.isLt hkm]
    rw [hfilt]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hd_nonneg i, hα1 i]
  · push_neg at hkm
    let kFin : Fin m := ⟨k, hkm⟩
    let c : ℝ := d kFin
    have hc : 0 ≤ c := hd_nonneg kFin
    let S := Finset.univ.filter (fun i : Fin m => i.val < k)
    have hScard : (S.card : ℝ) = k := by
      have hcard : S.card = k := by
        have hbij : S.card = (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij (fun (i : Fin m) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
            (fun j _ => ⟨⟨j.val, lt_trans j.isLt hkm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        simpa using hbij
      exact_mod_cast hcard
    have hsplit : ∑ i : Fin m, α i * d i - ∑ i ∈ S, d i =
        ∑ i ∈ S, (α i - 1) * d i + ∑ i ∈ Sᶜ, α i * d i := by
      have h1 : ∑ i : Fin m, α i * d i = ∑ i ∈ S, α i * d i + ∑ i ∈ Sᶜ, α i * d i :=
        (Finset.sum_add_sum_compl S _).symm
      rw [h1, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hpart1 : ∑ i ∈ S, (α i - 1) * d i ≤ ∑ i ∈ S, (α i - 1) * c := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ kFin := le_of_lt (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hi).2)
      have hdc : c ≤ d i := hd_anti hik
      nlinarith [hα1 i]
    have hpart2 : ∑ i ∈ Sᶜ, α i * d i ≤ ∑ i ∈ Sᶜ, α i * c := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hnot : ¬(i.val < k) := by simpa [S] using hi
      have hki : kFin ≤ i := Fin.mk_le_mk.mpr (not_lt.mp hnot)
      have hdc : d i ≤ c := hd_anti hki
      nlinarith [hα0 i]
    have hsum_c : ∑ i ∈ S, (α i - 1) * c + ∑ i ∈ Sᶜ, α i * c = ((∑ i : Fin m, α i) - k) * c := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, hScard, ← add_mul]
      have : (∑ i ∈ S, α i) - (k : ℝ) + ∑ i ∈ Sᶜ, α i = (∑ i : Fin m, α i) - k := by
        rw [← Finset.sum_add_sum_compl S α]; ring
      rw [this]
    have hle0 : ((∑ i : Fin m, α i) - k) * c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα_sum) hc
    linarith

private noncomputable def kyFan {n : Type} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
    (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re }

private lemma kyFan_eq_sum_top_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ)
    (e : Fin (Fintype.card n) ≃ n) (he : Antitone (hρ.isHermitian.eigenvalues ∘ e)) :
    kyFan ρ k = ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k),
      hρ.isHermitian.eigenvalues (e j) := by
  let U := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.isHermitian
  have htr_P : ∀ P : Matrix n n ℂ,
      (Matrix.trace (P * ρ)).re =
      ∑ j : Fin (Fintype.card n),
        (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re * lam (e j) := by
    intro P
    have h1 : Matrix.trace (P * ρ) =
        Matrix.trace (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (lam i : ℂ))) := by
      conv_lhs => rw [hspec]
      calc Matrix.trace (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ))
          = Matrix.trace ((P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)))) * (U : Matrix n n ℂ)ᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (Equiv.sum_comp e _).symm
  let d₁ : n → ℝ := fun i => if (e.symm i).val < k then 1 else 0
  let d₀ : n → ℝ := fun i => if (e.symm i).val < k then 0 else 1
  let P₀ : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (d₁ i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hP₀_psd : P₀.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal d₁ fun i => by dsimp [d₁]; split_ifs <;> norm_num)
  have h1P₀_psd : (1 - P₀).PosSemidef := by
    have heq : 1 - P₀ = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (d₀ i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have h1 : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (1 : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_conjTranspose]
      conv_lhs => rw [h1]
      dsimp only [P₀]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, d₁, d₀]
        split_ifs <;> simp
      · simp [hij]
    rw [heq]
    exact posSemidef_conj_unitary U (posSemidef_diagonal_ofReal d₀ fun i => by dsimp [d₀]; split_ifs <;> norm_num)
  have hP₀_tr : (P₀.trace).re ≤ k := by
    dsimp only [P₀]
    rw [trace_conj_unitary, Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.ofReal_re, d₁]
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Finset.sum_boole]
    exact_mod_cast filter_lt_card_le (Fintype.card n) k
  have hP₀_val : (Matrix.trace (P₀ * ρ)).re =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k), lam (e j) := by
    rw [htr_P P₀]
    have hdiag : (U : Matrix n n ℂ)ᴴ * P₀ * (U : Matrix n n ℂ) =
        Matrix.diagonal (fun i => (d₁ i : ℂ)) := by
      dsimp only [P₀]
      calc _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (d₁ i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag]
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re, d₁, Equiv.symm_apply_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hub : ∀ r ∈ { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re },
      r ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) => j.val < k), lam (e j) := by
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    rw [htr_P P]
    let α : Fin (Fintype.card n) → ℝ := fun j =>
      (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re
    have hα0 : ∀ j, 0 ≤ α j := fun j =>
      posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U hP) (e j)
    have hα1 : ∀ j, α j ≤ 1 := by
      intro j
      have h := posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U h1P) (e j)
      have heq : (U : Matrix n n ℂ)ᴴ * (1 - P) * (U : Matrix n n ℂ) =
          1 - (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_conjTranspose_mul]
      rw [heq, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
      linarith
    have hαsum : ∑ j, α j ≤ k := by
      have heq : ∑ j, α j = (P.trace).re := by
        dsimp only [α]
        rw [Equiv.sum_comp e (fun i => (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i i).re),
          ← Complex.re_sum]
        change (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)).trace).re = (P.trace).re
        rw [trace_conjTranspose_unitary]
      linarith
    exact kyFan_1d_bound (lam ∘ e) α he (fun j => hρ.eigenvalues_nonneg (e j)) hα0 hα1 k hαsum
  unfold kyFan
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩ hub
  · rw [← hP₀_val]
    exact le_csSup ⟨_, hub⟩ ⟨P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩

private lemma kyFan_bddAbove {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    BddAbove { r : ℝ | ∃ P : Matrix n n ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P.trace).re ≤ k ∧ r = (Matrix.trace (P * ρ)).re } := by
  obtain ⟨e, he⟩ := exists_antitone_equiv hρ.isHermitian.eigenvalues
  refine ⟨kyFan ρ k, ?_⟩
  rw [kyFan_eq_sum_top_eigenvalues hρ k e he]
  rintro r ⟨P, hP, h1P, hPtr, rfl⟩
  let U := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.isHermitian
  have htr : (Matrix.trace (P * ρ)).re =
      ∑ j : Fin (Fintype.card n),
        (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re * lam (e j) := by
    have h1 : Matrix.trace (P * ρ) =
        Matrix.trace (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (lam i : ℂ))) := by
      conv_lhs => rw [hspec]
      calc Matrix.trace (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix n n ℂ)ᴴ))
          = Matrix.trace ((P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)))) * (U : Matrix n n ℂ)ᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (P * ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (Equiv.sum_comp e _).symm
  rw [htr]
  let α : Fin (Fintype.card n) → ℝ := fun j =>
    (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) (e j) (e j)).re
  have hα0 : ∀ j, 0 ≤ α j := fun j =>
    posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U hP) (e j)
  have hα1 : ∀ j, α j ≤ 1 := by
    intro j
    have h := posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U h1P) (e j)
    have heq : (U : Matrix n n ℂ)ᴴ * (1 - P) * (U : Matrix n n ℂ) =
        1 - (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_conjTranspose_mul]
    rw [heq, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
    linarith
  have hαsum : ∑ j, α j ≤ k := by
    have heq : ∑ j, α j = (P.trace).re := by
      dsimp only [α]
      rw [Equiv.sum_comp e (fun i => (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i i).re),
        ← Complex.re_sum]
      change (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)).trace).re = (P.trace).re
      rw [trace_conjTranspose_unitary]
    linarith
  exact kyFan_1d_bound (lam ∘ e) α he (fun j => hρ.eigenvalues_nonneg (e j)) hα0 hα1 k hαsum

private lemma trace_mul_le_kyFan {n : Type} [Fintype n] [DecidableEq n]
    {ρ P : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ)
    (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) (hPtr : (P.trace).re ≤ k) :
    (Matrix.trace (P * ρ)).re ≤ kyFan ρ k :=
  le_csSup (kyFan_bddAbove hρ k) ⟨P, hP, h1P, hPtr, rfl⟩

private lemma kyFan_subadditive {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (ρ : ι → Matrix n n ℂ) (hρ : ∀ i, (ρ i).PosSemidef) (k : ℕ) :
    kyFan (∑ i, ρ i) k ≤ ∑ i, kyFan (ρ i) k := by
  have hsum_psd : (∑ i, ρ i).PosSemidef := posSemidef_sum Finset.univ ρ (fun i _ => hρ i)
  unfold kyFan
  refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
    by simp, by simp⟩ ?_
  rintro r ⟨P, hP, h1P, hPtr, rfl⟩
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_le_sum fun i _ => trace_mul_le_kyFan (hρ i) k hP h1P hPtr

private lemma kyFan_smul_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    kyFan ((c : ℂ) • ρ) k = c * kyFan ρ k := by
  have hcρ : ((c : ℂ) • ρ).PosSemidef := hρ.smul (ofReal_nonneg_complex hc)
  refine le_antisymm ?_ ?_
  · unfold kyFan
    refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
      by simp, by simp⟩ ?_
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (trace_mul_le_kyFan hρ k hP h1P hPtr) hc
  · by_cases hc0 : c = 0
    · subst hc0
      rw [zero_mul]
      simpa using trace_mul_le_kyFan hcρ k Matrix.PosSemidef.zero
        (by simpa using Matrix.PosSemidef.one) (by simp)
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hcpos]
      unfold kyFan
      refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
        by simp, by simp⟩ ?_
      rintro r ⟨P, hP, h1P, hPtr, rfl⟩
      rw [le_div_iff₀' hcpos]
      have hle := trace_mul_le_kyFan hcρ k hP h1P hPtr
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
      exact hle

private lemma kyFan_transpose {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (k : ℕ) :
    kyFan ρᵀ k = kyFan ρ k := by
  have hle : ∀ (A : Matrix n n ℂ), A.PosSemidef → kyFan Aᵀ k ≤ kyFan A k := by
    intro A hA
    unfold kyFan
    refine csSup_le ⟨0, 0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
      by simp, by simp⟩ ?_
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    have hPt : Pᵀ.PosSemidef := posSemidef_transpose hP
    have h1Pt : (1 - Pᵀ).PosSemidef := by
      have : 1 - Pᵀ = (1 - P)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
      rw [this]; exact posSemidef_transpose h1P
    have hPt_tr : (Pᵀ.trace).re ≤ k := by rwa [Matrix.trace_transpose]
    have htr : (Matrix.trace (P * Aᵀ)).re = (Matrix.trace (Pᵀ * A)).re := by
      rw [← Matrix.trace_transpose (P * Aᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    rw [htr]
    exact trace_mul_le_kyFan hA k hPt h1Pt hPt_tr
  exact le_antisymm (hle ρ hρ) (by simpa using hle ρᵀ (posSemidef_transpose hρ))

private lemma kyFan_mul_conjTranspose_le {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (M : Matrix a b ℂ) (k : ℕ) :
    kyFan (M * Mᴴ) k ≤ kyFan (Mᴴ * M) k := by
  have hA : (M * Mᴴ).PosSemidef := by
    have : M * Mᴴ = (Mᴴ)ᴴ * Mᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self Mᴴ
  have hB : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  obtain ⟨e, he⟩ := exists_antitone_equiv hA.isHermitian.eigenvalues
  rw [kyFan_eq_sum_top_eigenvalues hA k e he]
  let U := hA.isHermitian.eigenvectorUnitary
  let lam := hA.isHermitian.eigenvalues
  have hspec : M * Mᴴ = (U : Matrix a a ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * (U : Matrix a a ℂ)ᴴ :=
    spectral_decomp hA.isHermitian
  let S := (Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < k)).filter (fun j => 0 < lam (e j))
  have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card a) => j.val < k), lam (e j) =
      ∑ j ∈ S, lam (e j) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjS => ?_
    have hnot : ¬(0 < lam (e j)) := by simpa [S, hj] using hjS
    exact le_antisymm (not_lt.mp hnot) (hA.eigenvalues_nonneg (e j))
  rw [hsum_eq]
  let u : Fin (Fintype.card a) → a → ℂ := fun j x => (U : Matrix a a ℂ) x (e j)
  have hu_ortho : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    have h := congr_fun (congr_fun (unitary_conjTranspose_mul U) (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      e.injective.eq_iff] at h
    exact h
  have hu_eig : ∀ j, (M * Mᴴ) *ᵥ u j = (lam (e j) : ℂ) • u j := by
    intro j
    ext x
    have h1 : (M * Mᴴ) * (U : Matrix a a ℂ) = (U : Matrix a a ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, unitary_conjTranspose_mul, Matrix.mul_one]
    have h2 := congr_fun (congr_fun h1 x) (e j)
    rw [Matrix.mul_diagonal] at h2
    simpa [u, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using h2
  let v : Fin (Fintype.card a) → b → ℂ := fun j =>
    (((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) • (Mᴴ *ᵥ u j)
  have hv_ortho : ∀ i ∈ S, ∀ j ∈ S, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i hi j hj
    have hi_pos : 0 < lam (e i) := (Finset.mem_filter.mp hi).2
    have hj_pos : 0 < lam (e j) := (Finset.mem_filter.mp hj).2
    have hdot : star (Mᴴ *ᵥ u i) ⬝ᵥ (Mᴴ *ᵥ u j) = star (u i) ⬝ᵥ ((M * Mᴴ) *ᵥ u j) := by
      rw [← Matrix.mulVec_mulVec]
      let w := Mᴴ *ᵥ u j
      change star (Mᴴ *ᵥ u i) ⬝ᵥ w = star (u i) ⬝ᵥ (M *ᵥ w)
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    dsimp only [v]
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hpull : ∑ y : b, (((Real.sqrt (lam (e i)))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ ((Mᴴ *ᵥ u i) y) *
        ((((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) * (Mᴴ *ᵥ u j) y) =
        (((Real.sqrt (lam (e i)))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam (e j)))⁻¹ : ℝ) : ℂ) *
          (star (Mᴴ *ᵥ u i) ⬝ᵥ (Mᴴ *ᵥ u j)) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, hdot, hu_eig j, dotProduct_smul, hu_ortho i j]
    split_ifs with hij
    · subst hij
      simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul]
      have hsq : (Real.sqrt (lam (e i)))⁻¹ * (Real.sqrt (lam (e i)))⁻¹ * lam (e i) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hi_pos.le, inv_mul_cancel₀ hi_pos.ne']
      rw [hsq, Complex.ofReal_one]
    · simp
  let Q : Matrix b b ℂ := ∑ j ∈ S, pureState (v j)
  have hQ_psd : Q.PosSemidef := posSemidef_sum S (fun j => pureState (v j)) (fun j _ => posSemidef_pureState _)
  have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · ext x y
      simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply]
      have hpull : ∑ z : b, v i x * star (v i z) * (v i z * star (v i y)) =
          v i x * (star (v i) ⬝ᵥ v i) * star (v i y) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hv_ortho i hi i hi, if_pos rfl, mul_one]
    · intro j hj hji
      ext x y
      simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      have hpull : ∑ z : b, v i x * star (v i z) * (v j z * star (v j y)) =
          v i x * (star (v i) ⬝ᵥ v j) * star (v j y) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hpull, hv_ortho i hi j hj, if_neg (Ne.symm hji), mul_zero, zero_mul]
    · intro hnot; exact absurd hi hnot
  have h1Q_psd : (1 - Q).PosSemidef := by
    have heq : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_herm, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQ_idem]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hQ_tr : (Q.trace).re ≤ k := by
    dsimp only [Q]
    rw [Matrix.trace_sum, Complex.re_sum]
    have hterm : ∀ j ∈ S, ((pureState (v j)).trace).re = 1 := by
      intro j hj
      have h1 : (pureState (v j)).trace = star (v j) ⬝ᵥ v j := by
        simp [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, dotProduct, mul_comm]
      rw [h1, hv_ortho j hj j hj, if_pos rfl, Complex.one_re]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hScard : S.card ≤ k :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (filter_lt_card_le (Fintype.card a) k)
    exact_mod_cast hScard
  have hQ_val : (Matrix.trace (Q * (Mᴴ * M))).re = ∑ j ∈ S, lam (e j) := by
    dsimp only [Q]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_pos : 0 < lam (e j) := (Finset.mem_filter.mp hj).2
    have htr1 : Matrix.trace (pureState (v j) * (Mᴴ * M)) = star (v j) ⬝ᵥ ((Mᴴ * M) *ᵥ v j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [htr1]
    have hMv : (Mᴴ * M) *ᵥ v j = (lam (e j) : ℂ) • v j := by
      dsimp only [v]
      rw [Matrix.mulVec_smul]
      have h1 : (Mᴴ * M) *ᵥ (Mᴴ *ᵥ u j) = Mᴴ *ᵥ ((M * Mᴴ) *ᵥ u j) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hu_eig j, Matrix.mulVec_smul, smul_comm]
    rw [hMv, dotProduct_smul, hv_ortho j hj j hj, if_pos rfl, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [← hQ_val]
  exact trace_mul_le_kyFan hB k hQ_psd h1Q_psd hQ_tr

private lemma kyFan_mul_conjTranspose_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (M : Matrix a b ℂ) (k : ℕ) :
    kyFan (M * Mᴴ) k = kyFan (Mᴴ * M) k :=
  le_antisymm (kyFan_mul_conjTranspose_le M k)
    (by simpa [Matrix.conjTranspose_conjTranspose] using kyFan_mul_conjTranspose_le Mᴴ k)

/-! ### Part 3: Reduced states and LQCC monotonicity of Ky Fan k-norms -/

private def redA {a b : Type} [Fintype b] (ψ : a × b → ℂ) : Matrix a a ℂ :=
  Matrix.of fun i j => ∑ k, ψ (i, k) * star (ψ (j, k))

private def redB {a b : Type} [Fintype a] (ψ : a × b → ℂ) : Matrix b b ℂ :=
  Matrix.of fun k l => ∑ i, ψ (i, k) * star (ψ (i, l))

private lemma redA_eq_mul_conjTranspose {a b : Type} [Fintype b] (ψ : a × b → ℂ) :
    redA ψ = (Matrix.of fun i k => ψ (i, k)) * (Matrix.of fun i k => ψ (i, k))ᴴ := by
  ext i j; simp [redA, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma redB_eq_conjTranspose_mul_transpose {a b : Type} [Fintype a] (ψ : a × b → ℂ) :
    redB ψ = ((Matrix.of fun i k => ψ (i, k))ᴴ * (Matrix.of fun i k => ψ (i, k)))ᵀ := by
  ext k l; simp [redB, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

private lemma redA_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    (ψ : a × b → ℂ) : (redA ψ).PosSemidef := by
  rw [redA_eq_mul_conjTranspose]
  have h : (Matrix.of fun i k => ψ (i, k)) * (Matrix.of fun i k => ψ (i, k))ᴴ =
      ((Matrix.of fun i k => ψ (i, k))ᴴ)ᴴ * (Matrix.of fun i k => ψ (i, k))ᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma redB_posSemidef {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (ψ : a × b → ℂ) : (redB ψ).PosSemidef := by
  rw [redB_eq_conjTranspose_mul_transpose]
  exact posSemidef_transpose (Matrix.posSemidef_conjTranspose_mul_self _)

private lemma kyFan_redA_eq_redB {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : a × b → ℂ) (k : ℕ) :
    kyFan (redA ψ) k = kyFan (redB ψ) k := by
  rw [redA_eq_mul_conjTranspose, redB_eq_conjTranspose_mul_transpose,
    kyFan_transpose (Matrix.posSemidef_conjTranspose_mul_self _),
    kyFan_mul_conjTranspose_eq]

private lemma sum_redB_alice_meas {x y x' : Type} [Fintype x] [DecidableEq x]
    [Fintype y] [DecidableEq y] [Fintype x'] [DecidableEq x']
    (KA : ℕ) (V : Fin KA → Matrix x' x ℂ) (hV : ∑ i, (V i)ᴴ * V i = 1) (ψ : x × y → ℂ) :
    ∑ i, redB ((V i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ ψ) = redB ψ := by
  ext y₁ y₂
  simp only [Matrix.sum_apply, redB, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsimp : ∀ (i : Fin KA) (x'₀ : x') (y₀ : y),
      (∑ z : x × y, (V i x'₀ z.1 * if y₀ = z.2 then (1 : ℂ) else 0) * ψ z) =
      ∑ x₀ : x, V i x'₀ x₀ * ψ (x₀, y₀) := by
    intro i x'₀ y₀
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    simp [mul_ite, ite_mul]
  simp_rw [hsimp]
  calc ∑ i : Fin KA, ∑ x'₀ : x',
        (∑ x₁ : x, V i x'₀ x₁ * ψ (x₁, y₁)) * star (∑ x₂ : x, V i x'₀ x₂ * ψ (x₂, y₂))
      = ∑ i : Fin KA, ∑ x'₀ : x', ∑ x₁ : x, ∑ x₂ : x,
          (star (V i x'₀ x₂) * V i x'₀ x₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x'₀ _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [star_mul]; ring
    _ = ∑ x₁ : x, ∑ x₂ : x,
          (∑ i : Fin KA, ((V i)ᴴ * V i) x₂ x₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ x'₀ : x', ∑ x₁ : x, ∑ x₂ : x, ∑ i : Fin KA,
            star (V i x'₀ x₂) * V i x'₀ x₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂)))
        · refine Finset.sum_congr rfl fun x'₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
    _ = ∑ x₁ : x, ∑ x₂ : x, (1 : Matrix x x ℂ) x₂ x₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        have h := congr_fun (congr_fun hV x₂) x₁
        simp only [Matrix.sum_apply] at h
        rw [h]
    _ = ∑ x₁ : x, ψ (x₁, y₁) * star (ψ (x₁, y₂)) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        simp [Matrix.one_apply]

private lemma sum_redA_bob_meas {x y y' : Type} [Fintype x] [DecidableEq x]
    [Fintype y] [DecidableEq y] [Fintype y'] [DecidableEq y']
    (KB : ℕ) (W : Fin KB → Matrix y' y ℂ) (hW : ∑ j, (W j)ᴴ * W j = 1) (ψ : x × y → ℂ) :
    ∑ j, redA (((1 : Matrix x x ℂ) ⊗ₖ W j) *ᵥ ψ) = redA ψ := by
  ext x₁ x₂
  simp only [Matrix.sum_apply, redA, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hsimp : ∀ (j : Fin KB) (x₀ : x) (y'₀ : y'),
      (∑ z : x × y, ((if x₀ = z.1 then (1 : ℂ) else 0) * W j y'₀ z.2) * ψ z) =
      ∑ y₀ : y, W j y'₀ y₀ * ψ (x₀, y₀) := by
    intro j x₀ y'₀
    rw [Fintype.sum_prod_type]
    simp [ite_mul, Finset.sum_ite_eq']
  simp_rw [hsimp]
  calc ∑ j : Fin KB, ∑ y'₀ : y',
        (∑ y₁ : y, W j y'₀ y₁ * ψ (x₁, y₁)) * star (∑ y₂ : y, W j y'₀ y₂ * ψ (x₂, y₂))
      = ∑ j : Fin KB, ∑ y'₀ : y', ∑ y₁ : y, ∑ y₂ : y,
          (star (W j y'₀ y₂) * W j y'₀ y₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y'₀ _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [star_mul]; ring
    _ = ∑ y₁ : y, ∑ y₂ : y,
          (∑ j : Fin KB, ((W j)ᴴ * W j) y₂ y₁) * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ y'₀ : y', ∑ y₁ : y, ∑ y₂ : y, ∑ j : Fin KB,
            star (W j y'₀ y₂) * W j y'₀ y₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂)))
        · refine Finset.sum_congr rfl fun y'₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm
    _ = ∑ y₁ : y, ∑ y₂ : y, (1 : Matrix y y ℂ) y₂ y₁ * (ψ (x₁, y₁) * star (ψ (x₂, y₂))) := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        have h := congr_fun (congr_fun hW y₂) y₁
        simp only [Matrix.sum_apply] at h
        rw [h]
    _ = ∑ y₁ : y, ψ (x₁, y₁) * star (ψ (x₂, y₁)) := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        simp [Matrix.one_apply]

/-! ### Part 4: Hardy–Littlewood–Pólya T-transform decomposition -/

private lemma exists_convex_perm_of_majorizes {M : ℕ} (p q : Fin M → ℝ)
    (hpa : Antitone p) (hqa : Antitone q)
    (hsum : ∑ i, p i = ∑ i, q i)
    (hmaj : ∀ k : ℕ, k ≤ M →
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), p i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), q i) :
    ∃ (R : ℕ) (t : Fin R → ℝ) (π : Fin R → Equiv.Perm (Fin M)),
      (∀ r, 0 ≤ t r) ∧ (∑ r, t r = 1) ∧ ∀ m, p m = ∑ r, t r * q (π r m) := by
  suffices h : ∀ N : ℕ, ∀ (q : Fin M → ℝ),
      Antitone q → (∑ i, p i = ∑ i, q i) →
      (∀ k : ℕ, k ≤ M →
        (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), p i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), q i) →
      (Finset.univ.filter (fun i : Fin M => p i ≠ q i)).card ≤ N →
      ∃ (R : ℕ) (t : Fin R → ℝ) (π : Fin R → Equiv.Perm (Fin M)),
        (∀ r, 0 ≤ t r) ∧ (∑ r, t r = 1) ∧ ∀ m, p m = ∑ r, t r * q (π r m) by
    exact h M q hqa hsum hmaj (Finset.card_le_univ _ |>.trans (by simp))
  intro N
  induction N with
  | zero =>
    intro q _ _ _ hcard
    have hempty : Finset.univ.filter (fun i : Fin M => p i ≠ q i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hpq : ∀ m, p m = q m := by
      intro m
      by_contra hne
      have : m ∈ Finset.univ.filter (fun i : Fin M => p i ≠ q i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty m this
    exact ⟨1, fun _ => 1, fun _ => Equiv.refl _, fun _ => by norm_num, by simp, fun m => by simp [hpq m]⟩
  | succ N ih =>
    intro q hqa hsum hmaj hcard
    by_cases hpq : p = q
    · subst hpq
      exact ⟨1, fun _ => 1, fun _ => Equiv.refl _, fun _ => by norm_num, by simp, fun m => by simp⟩
    · -- There exists k with q k < p k
      have hgt_ne : (Finset.univ.filter (fun m : Fin M => q m < p m)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hle : ∀ m, p m ≤ q m := by
          intro m
          by_contra hlt
          have : m ∈ Finset.univ.filter (fun m : Fin M => q m < p m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, not_le.mp hlt⟩
          rw [hempty] at this
          exact Finset.notMem_empty m this
        have heq := (Finset.sum_eq_sum_iff_of_le (fun m _ => hle m)).mp hsum
        exact hpq (funext fun m => heq m (Finset.mem_univ m))
      let k := (Finset.univ.filter (fun m : Fin M => q m < p m)).min' hgt_ne
      have hk_gt : q k < p k := (Finset.mem_filter.mp (Finset.min'_mem _ hgt_ne)).2
      have hk_min : ∀ m : Fin M, m < k → p m ≤ q m := by
        intro m hm
        by_contra hlt
        have hmem : m ∈ Finset.univ.filter (fun m : Fin M => q m < p m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, not_le.mp hlt⟩
        exact absurd (Finset.min'_le _ m hmem) (not_le.mpr hm)
      -- There exists j < k with p j < q j
      have hlt_ne : (Finset.univ.filter (fun m : Fin M => m < k ∧ p m < q m)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have heq_lt : ∀ m : Fin M, m.val < k.val → p m = q m := by
          intro m hm
          have hmk : m < k := hm
          have hle := hk_min m hmk
          by_contra hne
          have hmem : m ∈ Finset.univ.filter (fun m : Fin M => m < k ∧ p m < q m) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk, lt_of_le_of_ne hle hne⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty m hmem
        have hsplit : ∀ f : Fin M → ℝ,
            ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k.val + 1), f i =
            (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k.val), f i) + f k := by
          intro f
          have hins : Finset.univ.filter (fun i : Fin M => i.val < k.val + 1) =
              insert k (Finset.univ.filter (fun i : Fin M => i.val < k.val)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hins, Finset.sum_insert (by simp), add_comm]
        have hmaj_k := hmaj (k.val + 1) k.isLt
        rw [hsplit p, hsplit q] at hmaj_k
        have hsum_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k.val), p i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k.val), q i :=
          Finset.sum_congr rfl fun i hi => heq_lt i (Finset.mem_filter.mp hi).2
        linarith
      let j := (Finset.univ.filter (fun m : Fin M => m < k ∧ p m < q m)).max' hlt_ne
      have hj_mem := Finset.mem_filter.mp (Finset.max'_mem _ hlt_ne)
      have hjk : j < k := hj_mem.2.1
      have hj_lt : p j < q j := hj_mem.2.2
      have hmid : ∀ m : Fin M, j < m → m < k → p m = q m := by
        intro m hjm hmk
        have hle := hk_min m hmk
        by_contra hne
        have hmem : m ∈ Finset.univ.filter (fun m : Fin M => m < k ∧ p m < q m) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk, lt_of_le_of_ne hle hne⟩
        exact absurd (Finset.le_max' _ m hmem) (not_le.mpr hjm)
      let δ := min (q j - p j) (p k - q k)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hj_lt) (sub_pos.mpr hk_gt)
      have hδ_j : δ ≤ q j - p j := min_le_left _ _
      have hδ_k : δ ≤ p k - q k := min_le_right _ _
      have hpjk : p k ≤ p j := hpa hjk.le
      have hqjk : 0 < q j - q k := by linarith
      let lam := δ / (q j - q k)
      have hlam0 : 0 ≤ lam := div_nonneg hδ_pos.le hqjk.le
      have hlam1 : lam ≤ 1 := by
        dsimp only [lam]
        rw [div_le_one hqjk]
        linarith
      let q' : Fin M → ℝ := fun m => (1 - lam) * q m + lam * q (Equiv.swap j k m)
      have hq'_j : q' j = q j - δ := by
        dsimp only [q', lam]
        rw [Equiv.swap_apply_left]
        field_simp [hqjk.ne']
        ring
      have hq'_k : q' k = q k + δ := by
        dsimp only [q', lam]
        rw [Equiv.swap_apply_right]
        field_simp [hqjk.ne']
        ring
      have hq'_other : ∀ m : Fin M, m ≠ j → m ≠ k → q' m = q m := by
        intro m hmj hmk
        dsimp only [q']
        rw [Equiv.swap_apply_of_ne_of_ne hmj hmk]
        ring
      have hq'_anti : Antitone q' := by
        intro x y hxy
        by_cases heq : x = y
        · subst heq; exact le_rfl
        have hlt : x < y := lt_of_le_of_ne hxy heq
        by_cases hxj : x = j
        · subst hxj
          by_cases hyk : y = k
          · subst hyk; linarith
          · rw [hq'_other y (ne_of_gt hlt) hyk]
            rcases lt_or_gt_of_ne hyk with hlt_yk | hgt_yk
            · have := hmid y hlt hlt_yk
              have := hpa hlt.le
              linarith
            · have := hqa hgt_yk.le
              linarith
        · by_cases hxk : x = k
          · subst hxk
            have hyj : y ≠ j := ne_of_gt (lt_trans hjk hlt)
            rw [hq'_other y hyj (ne_of_gt hlt)]
            have := hqa hlt.le
            linarith
          · rw [hq'_other x hxj hxk]
            by_cases hyj : y = j
            · subst hyj
              have := hqa hlt.le
              linarith
            · by_cases hyk : y = k
              · subst hyk
                rcases lt_or_gt_of_ne hxj with hlt_xj | hgt_xj
                · have := hqa hlt_xj.le
                  linarith
                · have := hmid x hgt_xj hlt
                  have := hpa hlt.le
                  linarith
              · rw [hq'_other y hyj hyk]
                exact hqa hlt.le
      have hq'_sum : ∑ i, p i = ∑ i, q' i := by
        rw [hsum]
        dsimp only [q']
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Equiv.sum_comp (Equiv.swap j k) q]
        ring
      have hq'_maj : ∀ r : ℕ, r ≤ M →
          (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), p i) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q' i := by
        intro r hr
        by_cases hrj : r ≤ j.val
        · have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q' i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q i := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmr : m.val < r := (Finset.mem_filter.mp hm).2
            have hmj : m ≠ j := fun h => by subst h; omega
            have hmk : m ≠ k := fun h => by subst h; have : j.val < k.val := hjk; omega
            exact hq'_other m hmj hmk
          rw [heq]; exact hmaj r hr
        · push_neg at hrj
          by_cases hrk : k.val < r
          · have hj_in : j ∈ Finset.univ.filter (fun i : Fin M => i.val < r) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩
            have hk_in : k ∈ Finset.univ.filter (fun i : Fin M => i.val < r) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hrk⟩
            have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q' i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q i := by
              have hdiff : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), (q' i - q i) = 0 := by
                have hsupp : ∀ m ∈ Finset.univ.filter (fun i : Fin M => i.val < r),
                    m ∉ ({j, k} : Finset (Fin M)) → q' m - q m = 0 := by
                  intro m _ hm
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
                  rw [hq'_other m hm.1 hm.2, sub_self]
                rw [← Finset.sum_subset (by
                  intro m hm
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with rfl | rfl <;> assumption) hsupp,
                  Finset.sum_pair (ne_of_lt hjk), hq'_j, hq'_k]
                ring
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
            rw [heq]; exact hmaj r hr
          · push_neg at hrk
            -- j.val < r ≤ k.val
            have hj_in : j ∈ Finset.univ.filter (fun i : Fin M => i.val < r) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩
            have hq'_diff : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q' i =
                (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), q i) - δ := by
              have hdiff : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), (q' i - q i) = -δ := by
                rw [Finset.sum_eq_single j]
                · rw [hq'_j]; ring
                · intro m hm hmj
                  have hmk : m ≠ k := fun h => by
                    subst h
                    have := (Finset.mem_filter.mp hm).2
                    omega
                  rw [hq'_other m hmj hmk, sub_self]
                · intro hnot; exact absurd hj_in hnot
              rw [Finset.sum_sub_distrib] at hdiff
              linarith
            rw [hq'_diff]
            -- Show ∑_{i < r} (q i - p i) ≥ δ using ∑_{i < j} (q i - p i) ≥ 0, q j - p j ≥ δ, and q m = p m for j < m < r ≤ k
            have hmaj_j := hmaj j.val (le_of_lt j.isLt)
            have hdecomp : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < r), (q i - p i) =
                (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < j.val), (q i - p i)) + (q j - p j) := by
              have hsub : insert j (Finset.univ.filter (fun i : Fin M => i.val < j.val)) ⊆
                  Finset.univ.filter (fun i : Fin M => i.val < r) := by
                intro m hm
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
                rcases hm with rfl | hmj
                · exact hrj
                · omega
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_insert (by simp), add_comm]
              · intro m hm hnot
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_or, not_lt] at hnot
                have hjm : j < m := lt_of_le_of_ne (Fin.mk_le_mk.mpr hnot.2) (Ne.symm hnot.1)
                have hmk : m < k := Fin.mk_lt_mk.mpr (lt_of_lt_of_le hm hrk)
                rw [hmid m hjm hmk, sub_self]
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hdecomp
            linarith
      have hcard' : (Finset.univ.filter (fun i : Fin M => p i ≠ q' i)).card ≤ N := by
        have hss : Finset.univ.filter (fun i : Fin M => p i ≠ q' i) ⊂
            Finset.univ.filter (fun i : Fin M => p i ≠ q i) := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            intro hpqm
            apply hm
            by_cases hmj : m = j
            · subst hmj; linarith
            · by_cases hmk : m = k
              · subst hmk; linarith
              · rw [hq'_other m hmj hmk, hpqm]
          · intro heq
            rcases le_total (q j - p j) (p k - q k) with hjk_min | hkj_min
            · have hδeq : δ = q j - p j := min_eq_left hjk_min
              have hq'j_eq : p j = q' j := by linarith
              have hj_in_q : j ∈ Finset.univ.filter (fun i : Fin M => p i ≠ q i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, ne_of_lt hj_lt⟩
              rw [← heq] at hj_in_q
              exact (Finset.mem_filter.mp hj_in_q).2 hq'j_eq
            · have hδeq : δ = p k - q k := min_eq_right hkj_min
              have hq'k_eq : p k = q' k := by linarith
              have hk_in_q : k ∈ Finset.univ.filter (fun i : Fin M => p i ≠ q i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ k, ne_of_gt hk_gt⟩
              rw [← heq] at hk_in_q
              exact (Finset.mem_filter.mp hk_in_q).2 hq'k_eq
        have hlt_card := Finset.card_lt_card hss
        omega
      obtain ⟨R, t, π, ht0, htsum, hp_eq⟩ := ih q' hq'_anti hq'_sum hq'_maj hcard'
      let e := (finSumFinEquiv (m := R) (n := R)).symm
      let t' : Fin (R + R) → ℝ := fun idx =>
        match e idx with
        | Sum.inl r => (1 - lam) * t r
        | Sum.inr r => lam * t r
      let π' : Fin (R + R) → Equiv.Perm (Fin M) := fun idx =>
        match e idx with
        | Sum.inl r => π r
        | Sum.inr r => (π r).trans (Equiv.swap j k)
      refine ⟨R + R, t', π', ?_, ?_, ?_⟩
      · intro idx
        dsimp only [t']
        cases e idx with
        | inl r => exact mul_nonneg (sub_nonneg.mpr hlam1) (ht0 r)
        | inr r => exact mul_nonneg hlam0 (ht0 r)
      · rw [← Equiv.sum_comp finSumFinEquiv t', Fintype.sum_sum_type]
        simp only [t', e, Equiv.symm_apply_apply, ← Finset.mul_sum, htsum]
        ring
      · intro m
        rw [hp_eq m, ← Equiv.sum_comp finSumFinEquiv (fun idx => t' idx * q (π' idx m)),
          Fintype.sum_sum_type]
        simp only [t', π', e, Equiv.symm_apply_apply, Equiv.trans_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [q']
        ring

/-! ### Part 5: 1-round Nielsen LQCC protocol and main theorem -/

private lemma schmidt_sum_eq_one {a b : Type} [Fintype a] [Fintype b] {M : ℕ}
    {ψ : a × b → ℂ} {p : Fin M → ℝ} {χ : Fin M → a → ℂ} {κ : Fin M → b → ℂ}
    (hψ : IsUnitVec ψ) (hp : IsSchmidtDecomp ψ p χ κ) :
    ∑ m, p m = 1 := by
  obtain ⟨hp0, hχ, hκ, hdecomp⟩ := hp
  have hnorm : ((∑ z : a × b, ‖ψ z‖ ^ 2 : ℝ) : ℂ) = ∑ m, (p m : ℂ) := by
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    have h1 : ∀ x y, ((‖ψ (x, y)‖ ^ 2 : ℝ) : ℂ) = star (ψ (x, y)) * ψ (x, y) := fun x y => by
      rw [Complex.star_def, conj_mul_self_eq_norm_sq]
    simp_rw [h1, hdecomp, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc ∑ x : a, ∑ y : b,
          (∑ i : Fin M, (Real.sqrt (p i) : ℂ) * starRingEnd ℂ (χ i x) * starRingEnd ℂ (κ i y)) *
          (∑ j : Fin M, (Real.sqrt (p j) : ℂ) * χ j x * κ j y)
        = ∑ x : a, ∑ y : b, ∑ i : Fin M, ∑ j : Fin M,
            ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (star (χ i x) * χ j x) * (star (κ i y) * κ j y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp only [Complex.star_def]; ring
      _ = ∑ i : Fin M, ∑ j : Fin M,
            ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (∑ x : a, star (χ i x) * χ j x) * (∑ y : b, star (κ i y) * κ j y) := by
          trans ∑ y : b, ∑ x : a, ∑ i : Fin M, ∑ j : Fin M,
              ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
              (star (χ i x) * χ j x) * (star (κ i y) * κ j y)
          · exact Finset.sum_comm
          trans ∑ y : b, ∑ i : Fin M, ∑ j : Fin M, ∑ x : a,
              ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
              (star (χ i x) * χ j x) * (star (κ i y) * κ j y)
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin M, ∑ j : Fin M,
            ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ)) *
            (if i = j then (1 : ℂ) else 0) * (if i = j then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hχ i j, hκ i j]
      _ = ∑ m : Fin M, (p m : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 i)]
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
  rw [hψ, Complex.ofReal_one, ← Complex.ofReal_sum] at hnorm
  exact (Complex.ofReal_injective hnorm).symm

private lemma orthonormal_basis_completeness {a : Type} [Fintype a] [DecidableEq a] {M : ℕ}
    (hcard : Fintype.card a = M) (u : Fin M → a → ℂ) (hu : IsOrthonormalFamily u) :
    (Matrix.of fun x m => u m x) * (Matrix.of fun x m => u m x)ᴴ = 1 := by
  let U : Matrix a (Fin M) ℂ := Matrix.of fun x m => u m x
  have hUhU : Uᴴ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    exact hu i j
  let e : a ≃ Fin M := (Fintype.equivFin a).trans (finCongr hcard)
  let V : Matrix (Fin M) (Fin M) ℂ := U.submatrix e.symm id
  have hVhV : Vᴴ * V = 1 := by
    ext i j
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp e.symm (fun x => star (U x i) * U x j)]
    have h := congr_fun (congr_fun hUhU i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hVVh : V * Vᴴ = 1 := by
    have hdet : IsUnit V.det := by
      have h1 : Vᴴ.det * V.det = 1 := by rw [← Matrix.det_mul, hVhV, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨Vᴴ.det, by rw [mul_comm]; exact h1⟩
    have hinv : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv hVhV
    rw [← hinv, Matrix.mul_nonsing_inv V hdet]
  ext x y
  have h := congr_fun (congr_fun hVVh (e x)) (e y)
  simpa [U, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, e.injective.eq_iff] using h

private lemma list_ofFn_take_sum {M : ℕ} (f : Fin M → ℝ) (k : ℕ) :
    ((List.ofFn f).take k).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), f i := by
  induction M generalizing k with
  | zero => simp
  | succ M ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.ofFn_succ, List.take_succ_cons, List.sum_cons, ih (fun i => f i.succ) k]
      have hins : Finset.univ.filter (fun i : Fin (M + 1) => i.val < k + 1) =
          insert 0 ((Finset.univ.filter (fun i : Fin M => i.val < k)).map
            ⟨Fin.succ, Fin.succ_injective M⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.succ_ne_zero, false_or, Fin.val_succ, Nat.add_lt_add_iff_right]
          exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨j', hj', h⟩ => by cases Fin.succ_injective M h; exact hj'⟩
      rw [hins, Finset.sum_insert (by simp), Finset.sum_map]
      rfl

private lemma kyFan_schmidt {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {M : ℕ} (hcardA : Fintype.card a = M) (χ : Fin M → a → ℂ) (κ : Fin M → b → ℂ)
    (p : Fin M → ℝ) (Ψ : a × b → ℂ) (hp : IsSchmidtDecomp Ψ p χ κ) (hpa : Antitone p) (k : ℕ) :
    kyFan (redA Ψ) k = ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), p i := by
  obtain ⟨hp0, hχ, hκ, hdecomp⟩ := hp
  let U : Matrix a (Fin M) ℂ := Matrix.of fun x m => χ m x
  have hUhU : Uᴴ * U = 1 := by
    ext i j; simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]; exact hχ i j
  have hUUh : U * Uᴴ = 1 := orthonormal_basis_completeness hcardA χ hχ
  have hredA : redA Ψ = U * Matrix.diagonal (fun m => (p m : ℂ)) * Uᴴ := by
    ext x y
    simp only [redA, Matrix.of_apply, hdecomp, star_sum, star_mul', Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_apply, Matrix.conjTranspose_apply, U]
    have hstep1 : ∑ z : b, (∑ i : Fin M, (Real.sqrt (p i) : ℂ) * χ i x * κ i z) *
          (∑ j : Fin M, (Real.sqrt (p j) : ℂ) * starRingEnd ℂ (χ j y) * starRingEnd ℂ (κ j z)) =
        ∑ i : Fin M, ∑ j : Fin M,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ) * χ i x * starRingEnd ℂ (χ j y)) *
          (∑ z : b, star (κ j z) * κ i z) := by
      trans ∑ z : b, ∑ i : Fin M, ∑ j : Fin M,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ) * χ i x * starRingEnd ℂ (χ j y)) *
          (star (κ j z) * κ i z)
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Complex.star_def]; ring
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hstep1]
    have hstep2 : ∑ i : Fin M, ∑ j : Fin M,
          ((Real.sqrt (p i) : ℂ) * (Real.sqrt (p j) : ℂ) * χ i x * starRingEnd ℂ (χ j y)) *
          (∑ z : b, star (κ j z) * κ i z) =
        ∑ m : Fin M, χ m x * (p m : ℂ) * starRingEnd ℂ (χ m y) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : ∀ j : Fin M, ∑ z : b, star (κ j z) * κ i z = if j = i then 1 else 0 := fun j => hκ j i
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, mul_one]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 i)]; ring
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hstep2]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Matrix.diagonal_apply]
  -- Compute kyFan directly using the diagonalization U * diag(p) * Uᴴ
  have htr_P : ∀ P : Matrix a a ℂ,
      (Matrix.trace (P * redA Ψ)).re = ∑ m : Fin M, ((Uᴴ * P * U) m m).re * p m := by
    intro P
    rw [hredA]
    have h1 : Matrix.trace (P * (U * Matrix.diagonal (fun m => (p m : ℂ)) * Uᴴ)) =
        Matrix.trace ((Uᴴ * P * U) * Matrix.diagonal (fun m => (p m : ℂ))) := by
      calc Matrix.trace (P * (U * Matrix.diagonal (fun m => (p m : ℂ)) * Uᴴ))
          = Matrix.trace ((P * (U * Matrix.diagonal (fun m => (p m : ℂ)))) * Uᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace (Uᴴ * (P * (U * Matrix.diagonal (fun m => (p m : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  let P₀ : Matrix a a ℂ := U * Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0) * Uᴴ
  have hP₀_psd : P₀.PosSemidef := by
    let D := Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0)
    have hD : Dᴴ * D = D := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; ext m; by_cases hmk : m.val < k <;> simp [hmk]
    have heq : P₀ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc P₀ = U * (Dᴴ * D) * Uᴴ := by rw [hD]
        _ = (U * Dᴴ) * (D * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have h1P₀_psd : (1 - P₀).PosSemidef := by
    let D := Matrix.diagonal (fun m : Fin M => if m.val < k then (0 : ℂ) else 1)
    have hD : Dᴴ * D = D := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; ext m; by_cases hmk : m.val < k <;> simp [hmk]
    have h1 : 1 - P₀ = U * D * Uᴴ := by
      conv_lhs => rw [← hUUh]
      have h1U : U * Uᴴ = U * (1 : Matrix (Fin M) (Fin M) ℂ) * Uᴴ := by rw [Matrix.mul_one]
      rw [h1U]
      dsimp only [P₀, D]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        by_cases hmk : i.val < k <;> simp [hmk]
      · simp [hij]
    have heq : 1 - P₀ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by
      rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc U * D * Uᴴ = U * (Dᴴ * D) * Uᴴ := by rw [hD]
        _ = (U * Dᴴ) * (D * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hP₀_tr : (P₀.trace).re ≤ k := by
    have htr : P₀.trace = (Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0)).trace := by
      dsimp only [P₀]; rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal]
    simp only [Complex.re_sum, apply_ite Complex.re, Complex.one_re, Complex.zero_re, Finset.sum_boole]
    exact_mod_cast filter_lt_card_le M k
  have hP₀_val : (Matrix.trace (P₀ * redA Ψ)).re =
      ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < k), p m := by
    rw [htr_P P₀]
    have hdiag : Uᴴ * P₀ * U = Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0) := by
      dsimp only [P₀]
      calc _ = (Uᴴ * U) * Matrix.diagonal (fun m : Fin M => if m.val < k then (1 : ℂ) else 0) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag]
    simp only [Matrix.diagonal_apply_eq, apply_ite Complex.re, Complex.one_re, Complex.zero_re,
      ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hub : ∀ r ∈ { r : ℝ | ∃ P : Matrix a a ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      (P.trace).re ≤ k ∧ r = (Matrix.trace (P * redA Ψ)).re },
      r ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < k), p m := by
    rintro r ⟨P, hP, h1P, hPtr, rfl⟩
    rw [htr_P P]
    let α : Fin M → ℝ := fun m => ((Uᴴ * P * U) m m).re
    have hconj_psd : ∀ (X : Matrix a a ℂ), X.PosSemidef → (Uᴴ * X * U).PosSemidef := by
      intro X hX
      have h1 := posSemidef_eq_sqrt_conjTranspose_mul hX
      have h2 : Uᴴ * X * U = (CFC.sqrt X * U)ᴴ * (CFC.sqrt X * U) := by
        symm
        rw [Matrix.conjTranspose_mul]
        calc Uᴴ * (CFC.sqrt X)ᴴ * (CFC.sqrt X * U)
            = Uᴴ * ((CFC.sqrt X)ᴴ * CFC.sqrt X) * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * X * U := by rw [← h1]
      rw [h2]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hα0 : ∀ m, 0 ≤ α m := fun m => posSemidef_diag_re_nonneg (hconj_psd P hP) m
    have hα1 : ∀ m, α m ≤ 1 := by
      intro m
      have h := posSemidef_diag_re_nonneg (hconj_psd (1 - P) h1P) m
      have heq : Uᴴ * (1 - P) * U = 1 - Uᴴ * P * U := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUhU]
      rw [heq, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h
      linarith
    have hαsum : ∑ m, α m ≤ k := by
      have heq : ∑ m, α m = (P.trace).re := by
        have htr : (Uᴴ * P * U).trace = P.trace := by
          rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul]
        rw [← htr]
        simp [Matrix.trace, Matrix.diag_apply, α]
      linarith
    exact kyFan_1d_bound p α hpa hp0 hα0 hα1 k hαsum
  unfold kyFan
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩ hub
  · rw [← hP₀_val]
    exact le_csSup ⟨_, hub⟩ ⟨P₀, hP₀_psd, h1P₀_psd, hP₀_tr, rfl⟩

private lemma pureState_mul_eq_pureState_mulVec {m n : Type} [Fintype n]
    (K : Matrix m n ℂ) (ψ : n → ℂ) :
    K * pureState ψ * Kᴴ = pureState (K *ᵥ ψ) := by
  ext x y
  simp only [Matrix.mul_apply, pureState, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma sum_pureState_eq_pureState {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (u : ι → n → ℂ) (φ : n → ℂ) (hφ : IsUnitVec φ)
    (hsum : ∑ t, pureState (u t) = pureState φ) :
    ∃ α : ι → ℂ, (∑ t, ‖α t‖ ^ 2 = 1) ∧ ∀ t, u t = α t • φ := by
  let α : ι → ℂ := fun t => star φ ⬝ᵥ u t
  have hφ_dot : star φ ⬝ᵥ φ = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def]
    have h1 : ∀ z, starRingEnd ℂ (φ z) * φ z = ((‖φ z‖ ^ 2 : ℝ) : ℂ) := fun z => conj_mul_self_eq_norm_sq (φ z)
    simp_rw [h1, ← Complex.ofReal_sum]
    rw [hφ, Complex.ofReal_one]
  have hu_eq : ∀ t, u t = α t • φ := by
    intro t
    let v : n → ℂ := u t - α t • φ
    have hφv : star φ ⬝ᵥ v = 0 := by
      simp only [v, dotProduct_sub, dotProduct_smul, hφ_dot, smul_eq_mul, mul_one, α, sub_self]
    have hquad_zero : star v ⬝ᵥ (pureState φ *ᵥ v) = 0 := by
      have h1 : pureState φ *ᵥ v = (star φ ⬝ᵥ v) • φ := by
        ext x; simp [pureState, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, mul_comm, mul_assoc]
      rw [h1, hφv, zero_smul, dotProduct_zero]
    have hquad_sum : star v ⬝ᵥ ((∑ s, pureState (u s)) *ᵥ v) =
        ∑ s, ((‖star (u s) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : pureState (u s) *ᵥ v = (star (u s) ⬝ᵥ v) • u s := by
        ext x; simp [pureState, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, mul_comm, mul_assoc]
      rw [h1, dotProduct_smul, smul_eq_mul]
      have hconj : star v ⬝ᵥ u s = starRingEnd ℂ (star (u s) ⬝ᵥ v) := by
        simp [dotProduct, Pi.star_apply, star_sum, star_mul', mul_comm]
      rw [hconj, mul_comm, conj_mul_self_eq_norm_sq]
    rw [hsum] at hquad_sum
    rw [hquad_zero, ← Complex.ofReal_sum] at hquad_sum
    have hreal : ∑ s, ‖star (u s) ⬝ᵥ v‖ ^ 2 = 0 := (Complex.ofReal_injective hquad_sum).symm
    have ht0 : ‖star (u t) ⬝ᵥ v‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg _)).mp hreal t (Finset.mem_univ t)
    have hdot0 : star (u t) ⬝ᵥ v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ht0)
    have hv_norm : star v ⬝ᵥ v = 0 := by
      calc star v ⬝ᵥ v = (star (u t) - star (α t • φ)) ⬝ᵥ v := by simp [v]
        _ = star (u t) ⬝ᵥ v - star (α t) * (star φ ⬝ᵥ v) := by
            rw [sub_dotProduct, Pi.star_def]
            congr 1
            simp [dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hdot0, hφv, mul_zero, sub_zero]
    have hv_sum : ∑ z, ‖v z‖ ^ 2 = 0 := by
      have h1 : star v ⬝ᵥ v = ((∑ z, ‖v z‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun z _ => conj_mul_self_eq_norm_sq (v z)
      rw [h1] at hv_norm
      exact Complex.ofReal_injective (by simpa using hv_norm)
    have hv0 : v = 0 := by
      ext z
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)).mp hv_sum z (Finset.mem_univ z)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact sub_eq_zero.mp hv0
  refine ⟨α, ?_, hu_eq⟩
  have htr := congr_arg Matrix.trace hsum
  have htr_φ : (pureState φ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def]
    have h1 : ∀ z, φ z * starRingEnd ℂ (φ z) = ((‖φ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum]
    rw [hφ, Complex.ofReal_one]
  rw [Matrix.trace_sum, htr_φ] at htr
  have htr_t : ∀ t, (pureState (u t)).trace = ((‖α t‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    rw [hu_eq t]
    have hps : pureState (α t • φ) = ((‖α t‖ ^ 2 : ℝ) : ℂ) • pureState φ := by
      ext x y
      simp only [pureState, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
        star_mul', Matrix.smul_apply]
      have h1 : α t * φ x * (star (α t) * star (φ y)) = (starRingEnd ℂ (α t) * α t) * (φ x * star (φ y)) := by
        simp only [Complex.star_def]; ring
      rw [h1, conj_mul_self_eq_norm_sq]
    rw [hps, Matrix.trace_smul, htr_φ, smul_eq_mul, mul_one]
  simp_rw [htr_t, ← Complex.ofReal_sum] at htr
  exact Complex.ofReal_injective (by simpa using htr)

private lemma kyFan_LQCCFamily_le' {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {n : ℕ} {x y ι : Type}
    [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    {K : ι → Matrix (x × y) (a × b) ℂ} (hK : LQCCFamily a b n x y ι K) :
    ∃ _ : Fintype ι, ∀ (ψ : a × b → ℂ) (k : ℕ),
      kyFan (redA ψ) k ≤ ∑ t : ι, kyFan (redA (K t *ᵥ ψ)) k := by
  induction hK with
  | start =>
    exact ⟨inferInstance, fun ψ k => by simp [Matrix.one_mulVec]⟩
  | @round n x y ι x' y' _ _ _ _ _ _ _ _ K hK KA KB V W hV hW ih =>
    obtain ⟨hF, hih⟩ := ih
    letI : Fintype ι := hF
    refine ⟨inferInstance, fun ψ k => ?_⟩
    have hstep1 : ∀ h : ι,
        kyFan (redA (K h *ᵥ ψ)) k ≤
          ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k := by
      intro h
      rw [kyFan_redA_eq_redB, ← sum_redB_alice_meas KA (V h) (hV h) (K h *ᵥ ψ)]
      calc kyFan (∑ i : Fin KA, redB ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k
          ≤ ∑ i : Fin KA, kyFan (redB ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
            kyFan_subadditive _ (fun i => redB_posSemidef _) k
        _ = ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
            Finset.sum_congr rfl fun i _ => (kyFan_redA_eq_redB _ k).symm
    have hstep2 : ∀ (h : ι) (i : Fin KA),
        kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k ≤
          ∑ j : Fin KB, kyFan (redA (((1 : Matrix x' x' ℂ) ⊗ₖ W (h, i) j) *ᵥ
            ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ)))) k := by
      intro h i
      rw [← sum_redA_bob_meas KB (W (h, i)) (hW (h, i))]
      exact kyFan_subadditive _ (fun j => redA_posSemidef _) k
    calc kyFan (redA ψ) k
        ≤ ∑ h : ι, kyFan (redA (K h *ᵥ ψ)) k := hih ψ k
      _ ≤ ∑ h : ι, ∑ i : Fin KA, kyFan (redA ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ))) k :=
          Finset.sum_le_sum fun h _ => hstep1 h
      _ ≤ ∑ h : ι, ∑ i : Fin KA, ∑ j : Fin KB,
            kyFan (redA (((1 : Matrix x' x' ℂ) ⊗ₖ W (h, i) j) *ᵥ
              ((V h i ⊗ₖ (1 : Matrix y y ℂ)) *ᵥ (K h *ᵥ ψ)))) k :=
          Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i _ => hstep2 h i
      _ = ∑ t : (ι × Fin KA) × Fin KB,
            kyFan (redA ((((1 : Matrix x' x' ℂ) ⊗ₖ W t.1 t.2) *
              ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix y y ℂ)) * K t.1.1)) *ᵥ ψ)) k := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec_mulVec]

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : ℕ) (hcardA : Fintype.card a = M) (hcardB : Fintype.card b = M)
    (χ : Fin M → a → ℂ) (κ : Fin M → b → ℂ) (p q : Fin M → ℝ) (Ψ Φ : a × b → ℂ)
    (hΨ : IsUnitVec Ψ) (hΦ : IsUnitVec Φ)
    (hp : IsSchmidtDecomp Ψ p χ κ) (hq : IsSchmidtDecomp Φ q χ κ)
    (hpa : Antitone p) (hqa : Antitone q) :
    (∃ Λ : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ,
        IsLQCC Λ ∧ Λ (pureState Ψ) = pureState Φ) ↔
      Majorizes (List.ofFn q) (List.ofFn p) := by
  constructor
  · -- Direction (→): LQCC convertibility implies majorization
    rintro ⟨Λ, ⟨n, ι, hF, K, _, hK_fam, hΛ_eq⟩, hconv⟩
    intro k hk
    rw [list_ofFn_take_sum, list_ofFn_take_sum, ← kyFan_schmidt hcardA χ κ p Ψ hp hpa k,
      ← kyFan_schmidt hcardA χ κ q Φ hq hqa k]
    obtain ⟨hF', hmono⟩ := kyFan_LQCCFamily_le' hK_fam
    have hF_eq : hF' = hF := Subsingleton.elim hF' hF
    subst hF_eq
    have hsum_pure : ∑ t : ι, pureState (K t *ᵥ Ψ) = pureState Φ := by
      have h1 := hΛ_eq (pureState Ψ)
      rw [hconv] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun t _ => (pureState_mul_eq_pureState_mulVec (K t) Ψ).symm
    obtain ⟨α, hα_sum, hα_eq⟩ := sum_pureState_eq_pureState (fun t => K t *ᵥ Ψ) Φ hΦ hsum_pure
    have hredA_smul : ∀ t : ι, redA (K t *ᵥ Ψ) = ((‖α t‖ ^ 2 : ℝ) : ℂ) • redA Φ := by
      intro t
      rw [hα_eq t]
      ext x y
      simp only [redA, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : α t * Φ (x, z) * (star (α t) * star (Φ (y, z))) =
          (starRingEnd ℂ (α t) * α t) * (Φ (x, z) * star (Φ (y, z))) := by
        simp only [Complex.star_def]; ring
      rw [h1, conj_mul_self_eq_norm_sq]
    calc kyFan (redA Ψ) k
        ≤ ∑ t : ι, kyFan (redA (K t *ᵥ Ψ)) k := hmono Ψ k
      _ = ∑ t : ι, ‖α t‖ ^ 2 * kyFan (redA Φ) k := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hredA_smul t, kyFan_smul_nonneg (redA_posSemidef Φ) (sq_nonneg _) k]
      _ = kyFan (redA Φ) k := by rw [← Finset.sum_mul, hα_sum, one_mul]
  · -- Direction (←): Majorization implies 1-round LQCC convertibility
    intro hmaj
    have hp_sum : ∑ m, p m = 1 := schmidt_sum_eq_one hΨ hp
    have hq_sum : ∑ m, q m = 1 := schmidt_sum_eq_one hΦ hq
    have hmaj_fin : ∀ k : ℕ, k ≤ M →
        (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), p i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), q i := by
      intro k hk
      rw [← list_ofFn_take_sum, ← list_ofFn_take_sum]
      exact hmaj k (by simp [hk])
    obtain ⟨R, t, π, ht0, htsum, hp_conv⟩ :=
      exists_convex_perm_of_majorizes p q hpa hqa (hp_sum.trans hq_sum.symm) hmaj_fin
    obtain ⟨hp0, hχ, hκ, hΨ_decomp⟩ := hp
    obtain ⟨hq0, _, _, hΦ_decomp⟩ := hq
    let Uχ : Matrix a (Fin M) ℂ := Matrix.of fun x m => χ m x
    let Uκ : Matrix b (Fin M) ℂ := Matrix.of fun y m => κ m y
    have hUχ_l : Uχᴴ * Uχ = 1 := by
      ext i j; simp only [Uχ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]; exact hχ i j
    have hUχ_r : Uχ * Uχᴴ = 1 := orthonormal_basis_completeness hcardA χ hχ
    have hUκ_l : Uκᴴ * Uκ = 1 := by
      ext i j; simp only [Uκ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]; exact hκ i j
    have hUκ_r : Uκ * Uκᴴ = 1 := orthonormal_basis_completeness hcardB κ hκ
    let c : Fin R → Fin M → ℝ := fun r m =>
      if p m = 0 then Real.sqrt (t r) else Real.sqrt (t r * q (π r m) / p m)
    have hc_sq : ∀ m : Fin M, ∑ r : Fin R, c r m ^ 2 = 1 := by
      intro m
      by_cases hpm : p m = 0
      · simp only [c, if_pos hpm]
        have : ∀ r, Real.sqrt (t r) ^ 2 = t r := fun r => Real.sq_sqrt (ht0 r)
        simp_rw [this]; exact htsum
      · have hpm_pos : 0 < p m := lt_of_le_of_ne (hp0 m) (Ne.symm hpm)
        simp only [c, if_neg hpm]
        have : ∀ r, Real.sqrt (t r * q (π r m) / p m) ^ 2 = t r * q (π r m) / p m := fun r =>
          Real.sq_sqrt (div_nonneg (mul_nonneg (ht0 r) (hq0 (π r m))) hpm_pos.le)
        simp_rw [this, ← Finset.sum_div, ← hp_conv m, div_self hpm]
    have hc_mul : ∀ (r : Fin R) (m : Fin M),
        Real.sqrt (p m) * c r m = Real.sqrt (t r) * Real.sqrt (q (π r m)) := by
      intro r m
      by_cases hpm : p m = 0
      · rw [hpm, Real.sqrt_zero, zero_mul]
        have hzero : t r * q (π r m) = 0 := by
          have hsum0 : ∑ r' : Fin R, t r' * q (π r' m) = 0 := (hp_conv m).symm.trans hpm
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => mul_nonneg (ht0 r') (hq0 (π r' m)))).mp
            hsum0 r (Finset.mem_univ r)
        rw [← Real.sqrt_mul (ht0 r), hzero, Real.sqrt_zero]
      · have hpm_pos : 0 < p m := lt_of_le_of_ne (hp0 m) (Ne.symm hpm)
        simp only [c, if_neg hpm]
        rw [← Real.sqrt_mul hpm_pos.le, mul_div_cancel₀ _ hpm, Real.sqrt_mul (ht0 r)]
    let Pmat : Fin R → Matrix (Fin M) (Fin M) ℂ := fun r =>
      Matrix.of fun i j => if i = π r j then 1 else 0
    have hPmat_unit : ∀ r, (Pmat r)ᴴ * Pmat r = 1 := by
      intro r; ext i j
      simp only [Pmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, (π r).injective.eq_iff]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    let V : Unit → Fin R → Matrix a a ℂ := fun _ r =>
      Uχ * Pmat r * Matrix.diagonal (fun m => (c r m : ℂ)) * Uχᴴ
    let W : Unit × Fin R → Fin 1 → Matrix b b ℂ := fun hr _ =>
      Uκ * Pmat hr.2 * Uκᴴ
    have hV : ∀ h : Unit, ∑ r : Fin R, (V h r)ᴴ * V h r = 1 := by
      intro _
      have hterm : ∀ r : Fin R, (V () r)ᴴ * V () r =
          Uχ * Matrix.diagonal (fun m => ((c r m ^ 2 : ℝ) : ℂ)) * Uχᴴ := by
        intro r
        dsimp only [V]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
        calc _ = Uχ * (Matrix.diagonal (star fun m => (c r m : ℂ)) *
                ((Pmat r)ᴴ * (Uχᴴ * Uχ) * Pmat r) * Matrix.diagonal (fun m => (c r m : ℂ))) * Uχᴴ := by
              simp only [Matrix.mul_assoc]
          _ = Uχ * Matrix.diagonal (fun m => ((c r m ^ 2 : ℝ) : ℂ)) * Uχᴴ := by
              rw [hUχ_l, Matrix.mul_one, hPmat_unit r, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [sq, Complex.ofReal_mul]
              · simp [hij]
      simp_rw [hterm]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      have hdiag1 : (∑ r : Fin R, Matrix.diagonal (fun m => ((c r m ^ 2 : ℝ) : ℂ))) = 1 := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true, ← Complex.ofReal_sum, hc_sq i, Complex.ofReal_one]
        · simp [hij]
      rw [hdiag1, Matrix.mul_one, hUχ_r]
    have hW : ∀ hr : Unit × Fin R, ∑ j : Fin 1, (W hr j)ᴴ * W hr j = 1 := by
      intro hr
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc _ = Uκ * ((Pmat hr.2)ᴴ * (Uκᴴ * Uκ) * Pmat hr.2) * Uκᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUκ_l, Matrix.mul_one, hPmat_unit hr.2, Matrix.mul_one, hUκ_r]
    have hfam : LQCCFamily a b 1 a b ((Unit × Fin R) × Fin 1)
        (fun s => ((1 : Matrix a a ℂ) ⊗ₖ W s.1 s.2) *
          ((V s.1.1 s.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))) :=
      LQCCFamily.round LQCCFamily.start R 1 V W hV hW
    let K : (Unit × Fin R) × Fin 1 → Matrix (a × b) (a × b) ℂ :=
      fun s => ((1 : Matrix a a ℂ) ⊗ₖ W s.1 s.2) *
        ((V s.1.1 s.1.2 ⊗ₖ (1 : Matrix b b ℂ)) * (1 : Matrix (a × b) (a × b) ℂ))
    refine ⟨fun σ => ∑ s, K s * σ * (K s)ᴴ, ⟨1, _, inferInstance, K, Nat.one_pos, hfam, fun _ => rfl⟩, ?_⟩
    -- Evaluate K s *ᵥ Ψ = √(t r) • Φ
    have hK_vec : ∀ s : (Unit × Fin R) × Fin 1, K s *ᵥ Ψ = (Real.sqrt (t s.1.2) : ℂ) • Φ := by
      intro ⟨⟨⟨⟩, r⟩, j⟩
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have hK_kron : K (((), r), 0) = V () r ⊗ₖ W ((), r) 0 := by
        dsimp only [K]
        rw [Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hK_kron]
      have hV_χ : ∀ m : Fin M, V () r *ᵥ χ m = (c r m : ℂ) • χ (π r m) := by
        intro m; ext x
        dsimp only [V]
        have h1 : Uχᴴ *ᵥ χ m = Pi.single m 1 := by
          ext i
          have := hχ i m
          simpa [Uχ, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, eq_comm] using this
        have h2 : Matrix.diagonal (fun k => (c r k : ℂ)) *ᵥ Pi.single m 1 = Pi.single m (c r m : ℂ) := by
          ext i; by_cases him : i = m <;> simp [him]
        have h3 : Pmat r *ᵥ Pi.single m (c r m : ℂ) = Pi.single (π r m) (c r m : ℂ) := by
          ext i; simp [Pmat, Matrix.mulVec, dotProduct, Pi.single_apply]
        have h4 : (Uχ * Pmat r * Matrix.diagonal (fun k => (c r k : ℂ)) * Uχᴴ) *ᵥ χ m =
            Uχ *ᵥ (Pmat r *ᵥ (Matrix.diagonal (fun k => (c r k : ℂ)) *ᵥ (Uχᴴ *ᵥ χ m))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h4, h1, h2, h3]
        simp [Uχ, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
      have hW_κ : ∀ m : Fin M, W ((), r) 0 *ᵥ κ m = κ (π r m) := by
        intro m; ext y
        dsimp only [W]
        have h1 : Uκᴴ *ᵥ κ m = Pi.single m 1 := by
          ext i
          have := hκ i m
          simpa [Uκ, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply, eq_comm] using this
        have h2 : Pmat r *ᵥ Pi.single m 1 = Pi.single (π r m) 1 := by
          ext i; simp [Pmat, Matrix.mulVec, dotProduct, Pi.single_apply]
        have h3 : (Uκ * Pmat r * Uκᴴ) *ᵥ κ m = Uκ *ᵥ (Pmat r *ᵥ (Uκᴴ *ᵥ κ m)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h3, h1, h2]
        simp [Uκ, Matrix.mulVec, dotProduct, Pi.single_apply]
      ext ⟨x, y⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      simp_rw [hΨ_decomp]
      calc ∑ x' : a, ∑ y' : b,
            V () r x x' * W ((), r) 0 y y' * ∑ m : Fin M, (Real.sqrt (p m) : ℂ) * χ m x' * κ m y'
          = ∑ x' : a, ∑ y' : b, ∑ m : Fin M,
              (Real.sqrt (p m) : ℂ) * (V () r x x' * χ m x') * (W ((), r) 0 y y' * κ m y') := by
            refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Fin M, (Real.sqrt (p m) : ℂ) *
              (∑ x' : a, V () r x x' * χ m x') * (∑ y' : b, W ((), r) 0 y y' * κ m y') := by
            trans ∑ y' : b, ∑ x' : a, ∑ m : Fin M,
                (Real.sqrt (p m) : ℂ) * (V () r x x' * χ m x') * (W ((), r) 0 y y' * κ m y')
            · exact Finset.sum_comm
            trans ∑ y' : b, ∑ m : Fin M, ∑ x' : a,
                (Real.sqrt (p m) : ℂ) * (V () r x x' * χ m x') * (W ((), r) 0 y y' * κ m y')
            · refine Finset.sum_congr rfl fun y' _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ m : Fin M, (Real.sqrt (p m) : ℂ) * ((c r m : ℂ) * χ (π r m) x) * κ (π r m) y := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have h1 := congr_fun (hV_χ m) x
            have h2 := congr_fun (hW_κ m) y
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 h2
            rw [h1, h2]
        _ = (Real.sqrt (t r) : ℂ) * ∑ m : Fin M, (Real.sqrt (q (π r m)) : ℂ) * χ (π r m) x * κ (π r m) y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hm := congr_arg (fun z : ℝ => (z : ℂ)) (hc_mul r m)
            simp only [Complex.ofReal_mul] at hm
            calc (Real.sqrt (p m) : ℂ) * ((c r m : ℂ) * χ (π r m) x) * κ (π r m) y
                = ((Real.sqrt (p m) : ℂ) * (c r m : ℂ)) * χ (π r m) x * κ (π r m) y := by ring
              _ = ((Real.sqrt (t r) : ℂ) * (Real.sqrt (q (π r m)) : ℂ)) * χ (π r m) x * κ (π r m) y := by rw [hm]
              _ = (Real.sqrt (t r) : ℂ) * ((Real.sqrt (q (π r m)) : ℂ) * χ (π r m) x * κ (π r m) y) := by ring
        _ = (Real.sqrt (t r) : ℂ) * Φ (x, y) := by
            rw [Equiv.sum_comp (π r) (fun m => (Real.sqrt (q m) : ℂ) * χ m x * κ m y), hΦ_decomp x y]
    calc ∑ s, K s * pureState Ψ * (K s)ᴴ
        = ∑ s, pureState (K s *ᵥ Ψ) :=
          Finset.sum_congr rfl fun s _ => pureState_mul_eq_pureState_mulVec (K s) Ψ
      _ = ∑ s : (Unit × Fin R) × Fin 1, ((t s.1.2 : ℝ) : ℂ) • pureState Φ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hK_vec s]
          ext x y
          simp only [pureState, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
            star_mul', Matrix.smul_apply, Complex.star_def, Complex.conj_ofReal]
          calc (Real.sqrt (t s.1.2) : ℂ) * Φ x * ((Real.sqrt (t s.1.2) : ℂ) * starRingEnd ℂ (Φ y))
              = ((Real.sqrt (t s.1.2) : ℂ) * (Real.sqrt (t s.1.2) : ℂ)) * (Φ x * starRingEnd ℂ (Φ y)) := by ring
            _ = (t s.1.2 : ℂ) * (Φ x * starRingEnd ℂ (Φ y)) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ht0 s.1.2)]
      _ = (∑ r : Fin R, (t r : ℂ)) • pureState Φ := by
          rw [← Finset.sum_smul]
          congr 1
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp
      _ = pureState Φ := by
          rw [← Complex.ofReal_sum, htsum, Complex.ofReal_one, one_smul]

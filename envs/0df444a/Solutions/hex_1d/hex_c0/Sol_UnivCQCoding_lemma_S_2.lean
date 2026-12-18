-- Prove2me | solution 1 for UnivCQCoding.lemma_S_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:01:35.591332+00:00
-- url     : https://prove2.me/submissions/3e5f2649-81fa-475e-8a7e-a60622e4d7fe

import Mathlib
import Definitions.hex_ee.hex_cc.Def_UnivCQCoding_HypothesisTesting
open Matrix
open scoped ComplexOrder

open UnivCQCoding

set_option linter.unusedSectionVars false

namespace UnivCQAux39

variable {H : Type*} [Fintype H] [DecidableEq H]


lemma prodOp_apply {n : ℕ} (A : Fin n → Matrix H H ℂ) (j k : Fin n → H) :
    prodOp A j k = ∏ i, A i (j i) (k i) := rfl

lemma prodOp_mul {n : ℕ} (A B : Fin n → Matrix H H ℂ) :
    prodOp (fun i => A i * B i) = prodOp A * prodOp B := by
  ext j k
  simp only [prodOp_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]

lemma prodOp_conjTranspose {n : ℕ} (A : Fin n → Matrix H H ℂ) :
    (prodOp A)ᴴ = prodOp (fun i => (A i)ᴴ) := by
  ext j k
  simp only [conjTranspose_apply, prodOp_apply, star_prod]

lemma prodOp_diagonal {n : ℕ} (a : Fin n → H → ℂ) :
    prodOp (fun i => diagonal (a i)) = diagonal (fun j => ∏ i, a i (j i)) := by
  ext j k
  simp only [prodOp_apply, diagonal_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg hjk]
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := Function.ne_iff.mp hjk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma prodOp_one {n : ℕ} : prodOp (fun _ : Fin n => (1 : Matrix H H ℂ)) = 1 := by
  have := prodOp_diagonal (n := n) (fun _ (_ : H) => (1 : ℂ))
  simp only [diagonal_one, Finset.prod_const_one] at this
  rw [this]

lemma trace_prodOp {n : ℕ} (A : Fin n → Matrix H H ℂ) :
    (prodOp A).trace = ∏ i, (A i).trace := by
  simp only [trace, diag, prodOp_apply]
  rw [Fintype.prod_sum]

lemma prodOp_posSemidef {n : ℕ} (A : Fin n → Matrix H H ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (prodOp A).PosSemidef := by
  open scoped MatrixOrder in
  have key : ∀ i, ∃ B : Matrix H H ℂ, A i = star B * B := fun i =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  choose B hB using key
  have : prodOp A = (prodOp B)ᴴ * prodOp B := by
    rw [prodOp_conjTranspose, ← prodOp_mul]
    congr 1; funext i; rw [hB i]; rfl
  rw [this]; exact posSemidef_conjTranspose_mul_self _




/-- If two strings give the same phase for every choice of single-letter phases, every
letter occurs equally often in both, so all multiplicative functions agree. -/
lemma prod_eq_of_phases {n : ℕ} (j k : Fin n → H)
    (h : ∀ φ : H → ℝ, ∏ i, Complex.exp ((φ (j i) : ℂ) * Complex.I) =
      ∏ i, Complex.exp ((φ (k i) : ℂ) * Complex.I)) (g : H → ℂ) :
    ∏ i, g (j i) = ∏ i, g (k i) := by
  have hcount : ∀ c, (Finset.univ.filter (fun i => j i = c)).card =
      (Finset.univ.filter (fun i => k i = c)).card := by
    intro c
    set t : ℝ := 2 * Real.pi / ((n : ℝ) + 1) with ht
    have hsum : ∀ s : Fin n → H, ∏ i, Complex.exp (((fun c' => if c' = c then t else 0) (s i) : ℝ) * Complex.I) =
        Complex.exp ((((Finset.univ.filter (fun i => s i = c)).card : ℝ) * t : ℝ) * Complex.I) := by
      intro s
      rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul]
      congr 1
      rw [← Complex.ofReal_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
    have h1 := h (fun c' => if c' = c then t else 0)
    rw [hsum j, hsum k, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨m, hm⟩ := h1
    have hre : ((Finset.univ.filter (fun i => j i = c)).card : ℝ) * t =
        ((Finset.univ.filter (fun i => k i = c)).card : ℝ) * t + m * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    set a := (Finset.univ.filter (fun i => j i = c)).card with ha
    set b := (Finset.univ.filter (fun i => k i = c)).card with hb
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hab : ((a : ℤ) - b : ℝ) = (m : ℝ) * ((n : ℝ) + 1) := by
      rw [ht] at hre
      field_simp at hre
      push_cast
      nlinarith [hre]
    have hab' : (a : ℤ) - b = m * ((n : ℤ) + 1) := by exact_mod_cast hab
    have ha' : a ≤ n := by
      calc a ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    have hb' : b ≤ n := by
      calc b ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have : m * ((n : ℤ) + 1) ≤ -((n : ℤ) + 1) := by nlinarith
      omega
    · subst hm0; omega
    · have : m * ((n : ℤ) + 1) ≥ ((n : ℤ) + 1) := by nlinarith
      omega
  have hfib : ∀ s : Fin n → H, ∏ i, g (s i) = ∏ c, g c ^ (Finset.univ.filter (fun i => s i = c)).card := by
    intro s
    rw [← Finset.prod_fiberwise Finset.univ s (fun i => g (s i))]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const]
  rw [hfib j, hfib k]
  exact Finset.prod_congr rfl fun c _ => by rw [hcount c]


lemma tensorPow_mul {n : ℕ} (A B : Matrix H H ℂ) :
    tensorPow (A * B) n = tensorPow A n * tensorPow B n := prodOp_mul _ _

lemma tensorPow_conjTranspose {n : ℕ} (A : Matrix H H ℂ) :
    (tensorPow A n)ᴴ = tensorPow Aᴴ n := prodOp_conjTranspose _

lemma tensorPow_one {n : ℕ} : tensorPow (1 : Matrix H H ℂ) n = 1 := prodOp_one

lemma tensorPow_diagonal {n : ℕ} (a : H → ℂ) :
    tensorPow (diagonal a) n = diagonal (fun j : Fin n → H => ∏ i, a (j i)) :=
  prodOp_diagonal _

lemma star_exp_mul_self (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

/-- **Core lemma.** A matrix commuting with every `U^{⊗n}` (`U` unitary) commutes with
`σ^{⊗n}` for every Hermitian `σ`. -/
lemma commute_tensorPow_hermitian {n : ℕ} (σ : Matrix H H ℂ) (hσ : σ.IsHermitian)
    (Λ : Matrix (Fin n → H) (Fin n → H) ℂ)
    (hΛ : ∀ U ∈ unitary (Matrix H H ℂ), Λ * tensorPow U n = tensorPow U n * Λ) :
    Λ * tensorPow σ n = tensorPow σ n * Λ := by
  set V : Matrix H H ℂ := (hσ.eigenvectorUnitary : Matrix H H ℂ) with hVdef
  have hVmem : V ∈ unitary (Matrix H H ℂ) := hσ.eigenvectorUnitary.2
  have hV1 : star V * V = 1 := Unitary.star_mul_self_of_mem hVmem
  have hV2 : V * star V = 1 := Unitary.mul_star_self_of_mem hVmem
  have hσV : σ = V * diagonal (RCLike.ofReal ∘ hσ.eigenvalues) * star V := by
    conv_lhs => rw [hσ.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  set W : Matrix (Fin n → H) (Fin n → H) ℂ := tensorPow V n with hWdef
  have hWs : Wᴴ = tensorPow (star V) n := by
    rw [hWdef, tensorPow_conjTranspose, star_eq_conjTranspose]
  have hW1 : Wᴴ * W = 1 := by
    rw [hWs, hWdef, ← tensorPow_mul, hV1, tensorPow_one]
  have hW2 : W * Wᴴ = 1 := by
    rw [hWs, hWdef, ← tensorPow_mul, hV2, tensorPow_one]
  -- conjugated operator
  set Λ' := Wᴴ * Λ * W with hΛ'
  -- tensor power of a matrix diagonal in the eigenbasis
  have hconj : ∀ a : H → ℂ, tensorPow (V * diagonal a * star V) n =
      W * diagonal (fun j : Fin n → H => ∏ i, a (j i)) * Wᴴ := by
    intro a
    rw [tensorPow_mul, tensorPow_mul, tensorPow_diagonal, hWs]
  -- commutation transfers to the conjugated operator
  have htrans : ∀ D : Matrix (Fin n → H) (Fin n → H) ℂ,
      Λ * (W * D * Wᴴ) = (W * D * Wᴴ) * Λ → Λ' * D = D * Λ' := by
    intro D hD
    have := congrArg (fun X => Wᴴ * X * W) hD
    calc Λ' * D = Wᴴ * (Λ * (W * D * Wᴴ)) * W := by
          rw [hΛ']
          simp only [Matrix.mul_assoc]
          rw [hW1, Matrix.mul_one]
      _ = Wᴴ * ((W * D * Wᴴ) * Λ) * W := this
      _ = D * Λ' := by
          rw [hΛ']
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul]
  have hback : ∀ D : Matrix (Fin n → H) (Fin n → H) ℂ,
      Λ' * D = D * Λ' → Λ * (W * D * Wᴴ) = (W * D * Wᴴ) * Λ := by
    intro D hD
    have hΛeq : Λ = W * Λ' * Wᴴ := by
      rw [hΛ']
      simp only [Matrix.mul_assoc]
      rw [hW2, Matrix.mul_one, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
    rw [hΛeq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, hW1,
      Matrix.one_mul, ← Matrix.mul_assoc Λ' D, hD, Matrix.mul_assoc D Λ']
  -- phase unitaries
  have hphase : ∀ φ : H → ℝ, Λ' * diagonal (fun j : Fin n → H =>
      ∏ i, Complex.exp ((φ (j i) : ℂ) * Complex.I)) =
      diagonal (fun j : Fin n → H => ∏ i, Complex.exp ((φ (j i) : ℂ) * Complex.I)) * Λ' := by
    intro φ
    apply htrans
    have hc := hconj (fun c => Complex.exp ((φ c : ℂ) * Complex.I))
    rw [← hc]
    apply hΛ
    rw [Unitary.mem_iff]
    have hd : star (diagonal (fun c => Complex.exp ((φ c : ℂ) * Complex.I))) *
        diagonal (fun c => Complex.exp ((φ c : ℂ) * Complex.I)) = 1 := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext c
      simp only [Pi.star_apply]
      exact star_exp_mul_self _
    have hd' : diagonal (fun c => Complex.exp ((φ c : ℂ) * Complex.I)) *
        star (diagonal (fun c => Complex.exp ((φ c : ℂ) * Complex.I))) = 1 := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext c
      simp only [Pi.star_apply]
      rw [mul_comm]; exact star_exp_mul_self _
    constructor
    · rw [star_mul, star_mul, star_star]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, hV1, Matrix.one_mul, ← Matrix.mul_assoc _ _ (star V),
        hd, Matrix.one_mul, hV2]
    · rw [star_mul, star_mul, star_star]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, hV1, Matrix.one_mul, ← Matrix.mul_assoc _ _ (star V),
        hd', Matrix.one_mul, hV2]
  rw [hσV, hconj]
  apply hback
  ext j k
  rw [mul_diagonal, diagonal_mul]
  by_cases hjk : Λ' j k = 0
  · simp [hjk]
  · have hph : ∀ φ : H → ℝ, ∏ i, Complex.exp ((φ (j i) : ℂ) * Complex.I) =
        ∏ i, Complex.exp ((φ (k i) : ℂ) * Complex.I) := by
      intro φ
      have := congrFun (congrFun (hphase φ) j) k
      rw [mul_diagonal, diagonal_mul] at this
      exact (mul_left_cancel₀ hjk (this.trans (mul_comm _ _))).symm
    rw [prod_eq_of_phases j k hph (RCLike.ofReal ∘ hσ.eigenvalues), mul_comm]

lemma retr_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ retr (A * B) := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have h1 : (A * (star C * C)).trace = (C * A * Cᴴ).trace := by
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  unfold retr
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

lemma specProj_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (ev : ℝ) :
    specProj A ev * specProj A ev = specProj A ev := by
  unfold specProj
  rw [← cfc_mul _ _ A (Matrix.finite_real_spectrum.continuousOn _)
    (Matrix.finite_real_spectrum.continuousOn _)]
  congr 1
  funext x
  split_ifs <;> simp

lemma sum_specProj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    ∑ ev ∈ Finset.univ.image hA.eigenvalues, specProj A ev = 1 := by
  unfold specProj
  rw [← cfc_sum (fun ev (x : ℝ) => if x = ev then (1 : ℝ) else 0) A _
    (fun i _ => Matrix.finite_real_spectrum.continuousOn _)]
  rw [← cfc_one ℝ A hA.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  simp only [Finset.sum_apply, Pi.one_apply]
  rw [Finset.sum_ite_eq]
  simp

lemma specProj_commute {ι : Type*} [Fintype ι] [DecidableEq ι] (A Λ : Matrix ι ι ℂ)
    (hc : A * Λ = Λ * A) (ev : ℝ) : specProj A ev * Λ = Λ * specProj A ev :=
  (Commute.cfc_real (show Commute A Λ from hc) _ : Commute (specProj A ev) Λ)

lemma trace_pinch_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A ρ Λ : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hc : A * Λ = Λ * A) :
    (pinch A ρ * Λ).trace = (ρ * Λ).trace := by
  unfold pinch
  rw [dif_pos hA, Finset.sum_mul, Matrix.trace_sum]
  calc ∑ ev ∈ Finset.univ.image hA.eigenvalues, (specProj A ev * ρ * specProj A ev * Λ).trace
      = ∑ ev ∈ Finset.univ.image hA.eigenvalues, (ρ * Λ * specProj A ev).trace := by
        refine Finset.sum_congr rfl fun ev _ => ?_
        rw [Matrix.mul_assoc (specProj A ev * ρ), specProj_commute A Λ hc ev,
          Matrix.mul_assoc (specProj A ev), Matrix.trace_mul_comm, Matrix.mul_assoc ρ,
          Matrix.mul_assoc Λ, specProj_mul_self, ← Matrix.mul_assoc]
    _ = (ρ * Λ).trace := by
        rw [← Matrix.trace_sum, ← Matrix.mul_sum, sum_specProj A hA, Matrix.mul_one]

lemma pinch_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (A ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) : (pinch A ρ).PosSemidef := by
  unfold pinch
  split_ifs with hA
  · refine Matrix.posSemidef_sum _ fun ev _ => ?_
    have hE : (specProj A ev)ᴴ = specProj A ev := by
      have : IsSelfAdjoint (specProj A ev) := by
        unfold specProj; exact cfc_predicate _ _
      exact this
    have := hρ.mul_mul_conjTranspose_same (specProj A ev)
    rwa [hE] at this
  · exact hρ

end UnivCQAux39

open UnivCQAux39

theorem solution (d n : ℕ) (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsDensity ρ)
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : IsDensity σ) :
    (∀ Λ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ, IsTest Λ →
        (∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Λ * tensorPow U n = tensorPow U n * Λ) →
        (ρ * Λ).trace = (pinch (tensorPow σ n) ρ * Λ).trace) ∧
      ∀ μ : ℝ, 0 < μ → μ < 1 →
        alphaMuU μ ρ (tensorPow σ n) = alphaMuU μ (pinch (tensorPow σ n) ρ) (tensorPow σ n) ∧
          alphaMu μ (pinch (tensorPow σ n) ρ) (tensorPow σ n) ≤
            alphaMuU μ (pinch (tensorPow σ n) ρ) (tensorPow σ n) := by
  have hσH : σ.IsHermitian := hσ.1.isHermitian
  have hσnH : (tensorPow σ n).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [tensorPow_conjTranspose, hσH.eq]
  have key : ∀ Λ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ,
      (∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), Λ * tensorPow U n = tensorPow U n * Λ) →
      (ρ * Λ).trace = (pinch (tensorPow σ n) ρ * Λ).trace := by
    intro Λ hΛ
    rw [trace_pinch_mul _ _ _ hσnH (commute_tensorPow_hermitian σ hσH Λ hΛ).symm]
  refine ⟨fun Λ _ hΛ => key Λ hΛ, fun μ hμ _ => ⟨?_, ?_⟩⟩
  · unfold alphaMuU
    refine iInf_congr fun M => ?_
    have hM : ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ),
        (1 - M.1) * tensorPow U n = tensorPow U n * (1 - M.1) := by
      intro U hU
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, M.2.2.2 U hU]
    simp only [retr]
    rw [key (1 - M.1) hM]
  · unfold alphaMu alphaMuU
    have hPpsd : (pinch (tensorPow σ n) ρ).PosSemidef := pinch_posSemidef _ _ hρ.1
    have hbdd : BddBelow (Set.range fun M : {M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ //
        IsTest M ∧ retr (tensorPow σ n * M) ≤ μ} =>
          retr (pinch (tensorPow σ n) ρ * (1 - M.1))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨M, rfl⟩
      exact retr_mul_nonneg hPpsd M.2.1.2
    haveI : Nonempty {M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ //
        IsTest M ∧ retr (tensorPow σ n * M) ≤ μ ∧
          ∀ U ∈ unitary (Matrix (Fin d) (Fin d) ℂ), M * tensorPow U n = tensorPow U n * M} :=
      ⟨⟨0, ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩,
        by simp only [Matrix.mul_zero, retr, Matrix.trace_zero, Complex.zero_re]; exact hμ.le,
        by simp⟩⟩
    refine le_ciInf fun M => ?_
    exact ciInf_le hbdd ⟨M.1, M.2.1, M.2.2.1⟩

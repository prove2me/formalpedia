-- Prove2me | solution 1 for RightEntanglement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:51:37.158578+00:00
-- url     : https://prove2.me/submissions/57ed807b-5adf-4876-bdf5-17e12b6a77cb

import Mathlib
import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError
import Theorems.hex_7f.hex_ca.Thm_RightEntanglement_lemma_5

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

open RightEntanglement

namespace RE6

variable {d : ℕ}

lemma coeff_psiD (lam : Fin d → ℝ) : coeffMat (psiD lam) = diagonal (fun r => ((lam r : ℝ) : ℂ)) := by
  ext i j
  simp only [coeffMat, psiD, Matrix.of_apply, diagonal_apply]

noncomputable def cr (lam : Fin d → ℝ) (r : Fin d) : ℝ := Real.sqrt (lam r) / Real.sqrt (∑ s, lam s)

lemma coeff_chiD (lam : Fin d → ℝ) : coeffMat (chiD lam) = diagonal (fun r => ((cr lam r : ℝ) : ℂ)) := by
  ext i j
  simp only [coeffMat, chiD, Matrix.of_apply, diagonal_apply, cr]

lemma rank_diag_pos (w : Fin d → ℝ) (hw : ∀ r, w r ≠ 0) :
    (diagonal (fun r => ((w r : ℝ) : ℂ))).rank = d := by
  rw [Matrix.rank_diagonal]
  have : Fintype.card {i // ((w i : ℝ) : ℂ) ≠ 0} = Fintype.card (Fin d) := by
    apply Fintype.card_congr
    exact Equiv.subtypeUnivEquiv (fun i => by exact_mod_cast hw i)
  rw [this, Fintype.card_fin]

lemma maxEnt_diag (a : Fin d → ℝ) (ha : ∀ r, 0 < a r) :
    (diagonal (fun r => ((a r : ℝ) : ℂ)) * diagonal (fun r => ((a r : ℝ) : ℂ)) =
      (diagonal (fun r => ((a r : ℝ) : ℂ)) * diagonal (fun r => ((a r : ℝ) : ℂ))).trace •
        diagonal (fun r => ((a r : ℝ) : ℂ))) ↔ ∀ r, a r = ∑ s, a s ^ 2 := by
  rw [diagonal_mul_diagonal, trace_diagonal, ← diagonal_smul]
  have hsum : (∑ s, ((a s : ℝ) : ℂ) * ((a s : ℝ) : ℂ)) = (((∑ s, a s ^ 2) : ℝ) : ℂ) := by
    push_cast; exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [hsum]
  constructor
  · intro h r
    have h1 := congrFun (diagonal_injective h) r
    have h2 : ((a r * a r : ℝ) : ℂ) = (((∑ s, a s ^ 2) * a r : ℝ) : ℂ) := by
      push_cast
      simpa [Pi.smul_apply, smul_eq_mul] using h1
    have h3 := Complex.ofReal_injective h2
    have := ha r
    nlinarith [h3]
  · intro h
    congr 1
    funext r
    rw [Pi.smul_apply, smul_eq_mul, ← h r]


lemma reducedA_diag (w : Fin d → ℝ) (ψ : Fin d × Fin d → ℂ)
    (h : coeffMat ψ = diagonal (fun r => ((w r : ℝ) : ℂ))) :
    reducedA ψ = diagonal (fun r => ((w r ^ 2 : ℝ) : ℂ)) := by
  unfold reducedA
  rw [h, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; funext r
  simp [pow_two]

lemma maxEnt_iff (lam : Fin d → ℝ) (hlam : ∀ r, 0 < lam r) (hnorm : ∑ r, lam r ^ 2 = 1) :
    (IsMaxEntangled (psiD lam) ↔ IsMaxEntangled (chiD lam)) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hnorm
    · exact h
  set Λ := ∑ s, lam s with hΛ
  have hΛ0 : 0 < Λ := Finset.sum_pos (fun r _ => hlam r) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hcr2 : ∀ r, cr lam r ^ 2 = lam r / Λ := by
    intro r; unfold cr
    rw [div_pow, Real.sq_sqrt (hlam r).le, Real.sq_sqrt hΛ0.le]
  unfold IsMaxEntangled
  rw [reducedA_diag lam (psiD lam) (coeff_psiD lam), reducedA_diag (cr lam) (chiD lam) (coeff_chiD lam)]
  rw [maxEnt_diag _ (fun r => by have := hlam r; positivity),
    maxEnt_diag _ (fun r => by rw [hcr2 r]; exact div_pos (hlam r) hΛ0)]
  simp_rw [hcr2]
  have hsum2 : ∑ s, (lam s / Λ) ^ 2 = 1 / Λ ^ 2 := by
    simp_rw [div_pow]; rw [← Finset.sum_div, hnorm]
  simp only [hsum2]
  constructor
  · intro h r
    -- all `lam` are equal
    set c := ∑ s, (lam s ^ 2) ^ 2
    have heq : ∀ s, lam s = Real.sqrt c := by
      intro s
      have := h s
      rw [← this, Real.sqrt_sq (hlam s).le]
    set μ := Real.sqrt c
    have hμ : 0 < μ := by rw [← heq r]; exact hlam r
    have hΛμ : Λ = d * μ := by rw [hΛ]; simp [heq]
    have hn : (d : ℝ) * μ ^ 2 = 1 := by rw [← hnorm]; simp [heq]
    rw [heq r, hΛμ]
    field_simp
    nlinarith [hn]
  · intro h r
    have heq : ∀ s, lam s = 1 / Λ := by
      intro s
      calc lam s = lam s / Λ * Λ := by field_simp
        _ = 1 / Λ ^ 2 * Λ := by rw [h s]
        _ = 1 / Λ := by field_simp
    have hn : (d : ℝ) * (1 / Λ) ^ 2 = 1 := by
      have : ∑ s, lam s ^ 2 = (d : ℝ) * (1 / Λ) ^ 2 := by
        rw [Finset.sum_congr rfl (fun s _ => by rw [heq s])]
        simp [Finset.sum_const]
      linarith
    have hsum4 : ∑ s, (lam s ^ 2) ^ 2 = (d : ℝ) * ((1 / Λ) ^ 2) ^ 2 := by
      rw [Finset.sum_congr rfl (fun s _ => by rw [heq s])]
      simp [Finset.sum_const]
    rw [hsum4, heq r]
    nlinarith [hn]


noncomputable def Dm (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ := diagonal (fun r => ((lam r : ℝ) : ℂ))

lemma corr_psiD (lam : Fin d → ℝ) (E F : Matrix (Fin d) (Fin d) ℂ) :
    corr (psiD lam) E F = (E * Dm lam * Fᵀ * Dm lam).trace.re := by
  unfold corr
  congr 1
  have hR : (E * Dm lam * Fᵀ * Dm lam).trace =
      ∑ i, ∑ k, ((lam i : ℝ) : ℂ) * ((lam k : ℝ) : ℂ) * E i k * F i k := by
    unfold Dm
    simp only [trace, diag, Matrix.mul_diagonal]
    simp only [mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  have hL : star (psiD lam) ⬝ᵥ ((E ⊗ₖ F) *ᵥ psiD lam) =
      ∑ i, ∑ k, ((lam i : ℝ) : ℂ) * ((lam k : ℝ) : ℂ) * E i k * F i k := by
    simp only [dotProduct, mulVec, kroneckerMap_apply, psiD, Pi.star_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp only [if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_eq_single k]
      · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
        ring
      · intro l _ hl; simp [Ne.symm hl]
      · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [hL, hR]

lemma reducedB_chiD (lam : Fin d → ℝ) (hlam : ∀ r, 0 < lam r) :
    reducedB (chiD lam) = diagonal (fun r => ((lam r / ∑ s, lam s : ℝ) : ℂ)) := by
  unfold reducedB
  rw [coeff_chiD, diagonal_transpose, diagonal_map (by simp), diagonal_mul_diagonal]
  congr 1; funext r
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  unfold cr
  by_cases hΛ : (∑ s, lam s) = 0
  · simp [hΛ]
  · rw [div_mul_div_comm, Real.mul_self_sqrt (hlam r).le,
      Real.mul_self_sqrt (by
        rcases (lt_or_eq_of_le (Finset.sum_nonneg (fun s _ => (hlam s).le) :
          (0 : ℝ) ≤ ∑ s, lam s)) with h | h
        · exact h.le
        · exact absurd h.symm hΛ)]


section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tr_psd_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  set s := CFC.sqrt B with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hss : s * s = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (A * B).trace = (s * A * sᴴ).trace := by
    rw [← hss, hs.1.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr]
  exact (hA.mul_mul_conjTranspose_same s).trace_nonneg


open scoped MatrixOrder in
/-- `Bᴴ A B = 0` with `A ⪰ 0` forces `A B = 0`. -/
lemma mul_eq_zero_of_conj {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (h : Bᴴ * A * B = 0) :
    A * B = 0 := by
  set s := CFC.sqrt A with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hss : s * s = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have h1 : (s * B)ᴴ * (s * B) = 0 := by
    rw [conjTranspose_mul, hs.1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc s s B, hss,
      ← Matrix.mul_assoc]
    exact h
  have h2 : s * B = 0 := conjTranspose_mul_self_eq_zero.mp h1
  rw [← hss, Matrix.mul_assoc, h2, Matrix.mul_zero]

open scoped MatrixOrder in
/-- For `A, B ⪰ 0`, `tr (A B) = 0` forces `A B = 0`. -/
lemma mul_eq_zero_of_trace {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  set s := CFC.sqrt A with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hss : s * s = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  -- `tr (A B) = tr (sᴴ B s)`
  have htr : (sᴴ * B * s).trace = 0 := by
    rw [hs.1.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hss]
    exact h
  have hpsd : (sᴴ * B * s).PosSemidef := hB.conjTranspose_mul_mul_same s
  have h0 : sᴴ * B * s = 0 := hpsd.trace_eq_zero_iff.mp htr
  have h1 : B * s = 0 := mul_eq_zero_of_conj hB h0
  -- `A B = s s B = s (B s)ᴴ = 0`
  have h2 : s * B = 0 := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hs.1.eq, hB.1.eq, conjTranspose_zero] at this
  rw [← hss, Matrix.mul_assoc, h2, Matrix.mul_zero]

open scoped MatrixOrder in
lemma trace_mul_psd_nonneg' {E ρ : Matrix ι ι ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (E * ρ).trace.re := by
  set s := CFC.sqrt ρ with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have htr : (E * ρ).trace = (s * E * sᴴ).trace := by
    rw [← hss, hs.1.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hE.mul_mul_conjTranspose_same s).trace_nonneg
  rw [htr]
  exact (Complex.nonneg_iff.mp h2).1


/-- Existence of the support projection of a positive semidefinite matrix. -/
lemma exists_suppProj {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) : ∃ P, IsSuppProj σ P := by
  set U : Matrix ι ι ℂ := (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set d : ι → ℝ := hσ.1.eigenvalues with hd
  have hspec : σ = U * diagonal (fun k => (d k : ℂ)) * Uᴴ := by
    conv_lhs => rw [hσ.1.spectral_theorem]
    rfl
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  set e : ι → ℂ := fun k => if d k = 0 then 0 else 1 with he
  refine ⟨U * diagonal e * Uᴴ, ?_, ?_, ?_, ?_⟩
  · -- Hermitian
    unfold Matrix.IsHermitian
    have hse : star e = e := by
      funext k
      simp only [he, Pi.star_apply]
      split_ifs <;> simp
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      hse, Matrix.mul_assoc]
  · -- idempotent
    have : U * diagonal e * Uᴴ * (U * diagonal e * Uᴴ) =
        U * (diagonal e * (Uᴴ * U) * diagonal e) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    have hee : (fun i => e i * e i) = e := by
      funext k
      simp only [he]
      split_ifs <;> simp
    rw [this, hUU, Matrix.mul_one, diagonal_mul_diagonal, hee]
  · -- `P σ = σ`
    rw [hspec]
    have : U * diagonal e * Uᴴ * (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) =
        U * (diagonal e * (Uᴴ * U) * diagonal (fun k => (d k : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    have hed : (fun i => e i * (d i : ℂ)) = (fun i => (d i : ℂ)) := by
      funext k
      simp only [he]
      split_ifs with h
      · simp [h]
      · simp
    rw [this, hUU, Matrix.mul_one, diagonal_mul_diagonal, hed]
  · -- kernel
    intro v hv
    rw [hspec] at hv
    have h1 : diagonal (fun k => (d k : ℂ)) *ᵥ (Uᴴ *ᵥ v) = 0 := by
      have := congrArg (fun w => Uᴴ *ᵥ w) hv
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul] at this
      rw [Matrix.mulVec_mulVec]
      exact this
    have h2 : diagonal e *ᵥ (Uᴴ *ᵥ v) = 0 := by
      funext k
      have := congrFun h1 k
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this ⊢
      simp only [he]
      split_ifs with h
      · simp
      · have hk : (d k : ℂ) ≠ 0 := by exact_mod_cast h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' hk
        · rw [h', mul_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]


lemma eq_zero_of_mulVec {A : Matrix ι ι ℂ} (h : ∀ v, A *ᵥ v = 0) : A = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

lemma IsSuppProj.mul_self_right {σ P : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (h : IsSuppProj σ P) :
    σ * P = σ := by
  have := congrArg conjTranspose h.2.2.1
  rwa [conjTranspose_mul, h.1.eq, hσ.eq] at this


/-- A summand of `σ` is absorbed by the support projection of `σ`. -/
lemma supp_absorb {β σ P : Matrix ι ι ℂ} (hβ : β.PosSemidef) (hσβ : (σ - β).PosSemidef)
    (hσ : σ.IsHermitian) (hP : IsSuppProj σ P) : β * P = β ∧ P * β = β := by
  have hσP : σ * P = σ := IsSuppProj.mul_self_right hσ hP
  set Q := 1 - P with hQ
  have hQh : Qᴴ = Q := by rw [hQ, conjTranspose_sub, conjTranspose_one, hP.1.eq]
  have hσQ : σ * Q = 0 := by rw [hQ, Matrix.mul_sub, Matrix.mul_one, hσP, sub_self]
  have h0 : Qᴴ * σ * Q = 0 := by rw [Matrix.mul_assoc, hσQ, Matrix.mul_zero]
  have h1 := hβ.conjTranspose_mul_mul_same Q
  have h2 := hσβ.conjTranspose_mul_mul_same Q
  have hsum : Qᴴ * β * Q + Qᴴ * (σ - β) * Q = 0 := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, h0]
  have ht1 := h1.trace_nonneg
  have ht2 := h2.trace_nonneg
  have htr : (Qᴴ * β * Q).trace = 0 := by
    have := congrArg Matrix.trace hsum
    rw [trace_add, trace_zero] at this
    have hle : (Qᴴ * β * Q).trace ≤ 0 := by
      rw [show (Qᴴ * β * Q).trace = -(Qᴴ * (σ - β) * Q).trace by
        rw [eq_neg_iff_add_eq_zero]; exact this]
      exact neg_nonpos.mpr ht2
    exact le_antisymm hle ht1
  have hz : Qᴴ * β * Q = 0 := h1.trace_eq_zero_iff.mp htr
  have hβQ : β * Q = 0 := mul_eq_zero_of_conj hβ hz
  have hβP : β * P = β := by
    rw [hQ, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hβQ
    exact hβQ.symm
  refine ⟨hβP, ?_⟩
  have := congrArg conjTranspose hβP
  rwa [conjTranspose_mul, hP.1.eq, hβ.1.eq] at this

end Gen

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

lemma corr_sum_one (lam : Fin d → ℝ) (hnorm : ∑ r, lam r ^ 2 = 1)
    (E : A → Matrix (Fin d) (Fin d) ℂ) (F : B → Matrix (Fin d) (Fin d) ℂ)
    (hE : IsPOVM E) (hF : IsPOVM F) :
    ∑ a, ∑ b, corr (psiD lam) (E a) (F b) = 1 := by
  simp only [corr_psiD, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    ← transpose_sum, hE.2, hF.2, transpose_one, Matrix.one_mul, Matrix.mul_one]
  unfold Dm
  rw [diagonal_mul_diagonal, trace_diagonal, ← hnorm, Complex.re_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp [pow_two]

lemma losing_zero (G : Game X Y A B) (hG : G.Valid) (lam : Fin d → ℝ) (hnorm : ∑ r, lam r ^ 2 = 1)
    (E : X → A → Matrix (Fin d) (Fin d) ℂ) (F : Y → B → Matrix (Fin d) (Fin d) ℂ)
    (hE : ∀ x, IsPOVM (E x)) (hF : ∀ y, IsPOVM (F y)) (hwin : winProbOf G (psiD lam) E F = 1)
    (x : X) (y : Y) (a : A) (b : B) (hl : G.V x y a b = false) :
    (E x a * Dm lam * (F y b)ᵀ * Dm lam).trace = 0 := by
  have hDh : (Dm lam).IsHermitian := by
    unfold Dm; rw [IsHermitian, diagonal_conjTranspose]; congr 1; funext r; simp
  have hpsd : ∀ x y a b, 0 ≤ (E x a * Dm lam * (F y b)ᵀ * Dm lam).trace := by
    intro x y a b
    have h1 : (Dm lam * (F y b)ᵀ * Dm lam).PosSemidef := by
      have := ((hF y).1 b).transpose.conjTranspose_mul_mul_same (Dm lam)
      rwa [hDh.eq] at this
    have := tr_psd_nonneg ((hE x).1 a) h1
    simpa [Matrix.mul_assoc] using this
  have hc0 : ∀ x y a b, 0 ≤ corr (psiD lam) (E x a) (F y b) := by
    intro x y a b; rw [corr_psiD]; exact (Complex.nonneg_iff.mp (hpsd x y a b)).1
  have hsum : ∀ x y, ∑ a, ∑ b, corr (psiD lam) (E x a) (F y b) = 1 := by
    intro x y
    simp only [corr_psiD, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      ← transpose_sum, (hE x).2, (hF y).2, transpose_one, Matrix.one_mul, Matrix.mul_one]
    unfold Dm
    rw [diagonal_mul_diagonal, trace_diagonal, ← hnorm, Complex.re_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [pow_two]
  -- every question pair is won with probability one
  have hwinxy : ∀ x y, ∑ a, ∑ b, (if G.V x y a b then corr (psiD lam) (E x a) (F y b) else 0) = 1 := by
    have hle : ∀ x y, ∑ a, ∑ b, (if G.V x y a b then corr (psiD lam) (E x a) (F y b) else 0) ≤ 1 := by
      intro x y
      rw [← hsum x y]
      refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
      split_ifs
      · exact le_refl _
      · exact hc0 x y a b
    have htot : ∑ x, ∑ y, G.π x y *
        (1 - ∑ a, ∑ b, (if G.V x y a b then corr (psiD lam) (E x a) (F y b) else 0)) = 0 := by
      have : ∑ x, ∑ y, G.π x y * (1 - ∑ a, ∑ b, (if G.V x y a b then
          corr (psiD lam) (E x a) (F y b) else 0)) = (∑ x, ∑ y, G.π x y) - winProbOf G (psiD lam) E F := by
        unfold winProbOf
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [this, hG.2, hwin, sub_self]
    have hnn : ∀ x y, 0 ≤ G.π x y *
        (1 - ∑ a, ∑ b, (if G.V x y a b then corr (psiD lam) (E x a) (F y b) else 0)) :=
      fun x y => mul_nonneg (hG.1 x y).le (by linarith [hle x y])
    intro x y
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => hnn x y))).mp
      htot x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn x y)).mp h1 y (Finset.mem_univ _)
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (hG.1 x y).ne'
    · linarith
  -- hence losing tuples have zero correlation
  have hcorr : corr (psiD lam) (E x a) (F y b) = 0 := by
    have h1 : ∑ a, ∑ b, (if G.V x y a b then 0 else corr (psiD lam) (E x a) (F y b)) = 0 := by
      have : ∑ a, ∑ b, (if G.V x y a b then 0 else corr (psiD lam) (E x a) (F y b)) =
          ∑ a, ∑ b, corr (psiD lam) (E x a) (F y b) -
            ∑ a, ∑ b, (if G.V x y a b then corr (psiD lam) (E x a) (F y b) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        split_ifs <;> ring
      rw [this, hsum, hwinxy, sub_self]
    have hnn : ∀ a b, 0 ≤ (if G.V x y a b then 0 else corr (psiD lam) (E x a) (F y b)) := by
      intro a b; split_ifs
      · exact le_refl _
      · exact hc0 x y a b
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hnn a b))).mp
      h1 a (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn a b)).mp h2 b (Finset.mem_univ _)
    rwa [hl] at h3
  rw [corr_psiD] at hcorr
  have := Complex.nonneg_iff.mp (hpsd x y a b)
  apply Complex.ext
  · rw [hcorr]; simp
  · rw [← this.2]; simp


/-- The message labels `Fin q ≃ X ⊕ Y`. -/
noncomputable def msgEquiv : Fin (Fintype.card X + Fintype.card Y) ≃ X ⊕ Y :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Fintype.equivFin X).symm (Fintype.equivFin Y).symm)

open Classical in
/-- The code operators of the forward direction. -/
noncomputable def betaF (S : Matrix (Fin d) (Fin d) ℂ) (E : X → A → Matrix (Fin d) (Fin d) ℂ)
    (F : Y → B → Matrix (Fin d) (Fin d) ℂ) : X ⊕ Y → (X × A ⊕ Y × B) → Matrix (Fin d) (Fin d) ℂ
  | Sum.inl x, Sum.inl (x', a) => if x' = x then S * E x' a * S else 0
  | Sum.inr y, Sum.inr (y', b) => if y' = y then S * (F y' b)ᵀ * S else 0
  | _, _ => 0

lemma gameAdj_inl_inl (G : Game X Y A B) {x x' : X} {a a' : A} (h : x ≠ x') :
    ¬ Simeq (gameGraph G) (Sum.inl (x, a)) (Sum.inl (x', a')) := by
  unfold Simeq gameGraph
  rintro (h1 | h1)
  · exact h (congrArg Prod.fst (Sum.inl_injective h1))
  · rw [SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · exact h h2.1
    · exact h h2.1.symm

lemma gameAdj_inr_inr (G : Game X Y A B) {y y' : Y} {b b' : B} (h : y ≠ y') :
    ¬ Simeq (gameGraph G) (Sum.inr (y, b)) (Sum.inr (y', b')) := by
  unfold Simeq gameGraph
  rintro (h1 | h1)
  · exact h (congrArg Prod.fst (Sum.inr_injective h1))
  · rw [SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · exact h h2.1
    · exact h h2.1.symm

lemma gameAdj_inl_inr (G : Game X Y A B) {x : X} {a : A} {y : Y} {b : B}
    (h : Simeq (gameGraph G) (Sum.inl (x, a)) (Sum.inr (y, b))) : G.V x y a b = false := by
  unfold Simeq gameGraph at h
  rcases h with h1 | h1
  · exact absurd h1 (by simp)
  · rw [SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · exact h2
    · exact h2.elim

lemma gameAdj_inr_inl (G : Game X Y A B) {x : X} {a : A} {y : Y} {b : B}
    (h : Simeq (gameGraph G) (Sum.inr (y, b)) (Sum.inl (x, a))) : G.V x y a b = false := by
  unfold Simeq gameGraph at h
  rcases h with h1 | h1
  · exact absurd h1 (by simp)
  · rw [SimpleGraph.fromRel_adj] at h1
    rcases h1.2 with h2 | h2
    · exact h2.elim
    · exact h2


lemma forward (G : Game X Y A B) (hG : G.Valid) (lam : Fin d → ℝ) (hlam : ∀ r, 0 < lam r)
    (hnorm : ∑ r, lam r ^ 2 = 1)
    (E : X → A → Matrix (Fin d) (Fin d) ℂ) (F : Y → B → Matrix (Fin d) (Fin d) ℂ)
    (hE : ∀ x, IsPOVM (E x)) (hF : ∀ y, IsPOVM (F y)) (hwin : winProbOf G (psiD lam) E F = 1) :
    CodeUsing (gameGraph G) (Fintype.card X + Fintype.card Y) (chiD lam) := by
  classical
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hnorm
    · exact h
  set Λ := ∑ s, lam s with hΛ
  have hΛ0 : 0 < Λ := Finset.sum_pos (fun r _ => hlam r) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set S : Matrix (Fin d) (Fin d) ℂ := diagonal (fun r => ((Real.sqrt (lam r / Λ) : ℝ) : ℂ)) with hSdef
  have hSh : S.IsHermitian := by
    rw [hSdef, IsHermitian, diagonal_conjTranspose]; congr 1; funext r; simp
  have hρ : reducedB (chiD lam) = S * S := by
    rw [reducedB_chiD lam hlam, hSdef, diagonal_mul_diagonal]
    congr 1; funext r
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hlam r).le hΛ0.le)]
  -- `Tr(S E S S Fᵀ S) = Tr(E D Fᵀ D)/Λ²`
  have hSS : S * S = (1 / Λ : ℂ) • Dm lam := by
    rw [← hρ, reducedB_chiD lam hlam, Dm, ← diagonal_smul]
    congr 1; funext r
    simp only [Pi.smul_apply, smul_eq_mul, hΛ]; push_cast; ring
  refine ⟨fun i v => betaF S E F (msgEquiv i) v, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ρ > 0`
    rw [reducedB_chiD lam hlam]
    refine Matrix.posDef_diagonal_iff.mpr (fun r => ?_)
    exact_mod_cast div_pos (hlam r) hΛ0
  · rw [reducedB_chiD lam hlam, trace_diagonal]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self hΛ0.ne', Complex.ofReal_one]
  · intro i v
    show (betaF S E F (msgEquiv i) v).PosSemidef
    generalize msgEquiv i = m
    rcases m with x | y <;> rcases v with ⟨x', a⟩ | ⟨y', b⟩ <;>
      simp only [betaF]
    · split_ifs
      · have := ((hE x').1 a).conjTranspose_mul_mul_same S
        rwa [hSh.eq] at this
      · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.zero
    · split_ifs
      · have := ((hF y').1 b).transpose.conjTranspose_mul_mul_same S
        rwa [hSh.eq] at this
      · exact Matrix.PosSemidef.zero
  · intro i
    show ∑ v, betaF S E F (msgEquiv i) v = reducedB (chiD lam)
    rw [hρ, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    generalize msgEquiv i = m
    rcases m with x | y
    · simp only [betaF, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single x]
      · simp only [if_true]
        rw [← Finset.sum_mul, ← Finset.mul_sum, (hE x).2, Matrix.mul_one]
      · intro x' _ hx'; simp [hx']
      · simp
    · simp only [betaF, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single y]
      · simp only [if_true]
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← transpose_sum, (hF y).2, transpose_one,
          Matrix.mul_one]
      · intro y' _ hy'; simp [hy']
      · simp
  · intro i j v w hij hvw
    have hkey : ∀ x y a b, G.V x y a b = false →
        (S * E x a * S * (S * (F y b)ᵀ * S)).trace = 0 := by
      intro x y a b hl
      have h0 := losing_zero G hG lam hnorm E F hE hF hwin x y a b hl
      calc (S * E x a * S * (S * (F y b)ᵀ * S)).trace
          = (S * (E x a * (S * S) * (F y b)ᵀ * S)).trace := by simp only [Matrix.mul_assoc]
        _ = (E x a * (S * S) * (F y b)ᵀ * S * S).trace := by rw [Matrix.trace_mul_comm]
        _ = (E x a * (S * S) * (F y b)ᵀ * (S * S)).trace := by simp only [Matrix.mul_assoc]
        _ = (1 / Λ : ℂ) * (1 / Λ : ℂ) * (E x a * Dm lam * (F y b)ᵀ * Dm lam).trace := by
            rw [hSS]
            simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
            ring
        _ = 0 := by rw [h0, mul_zero]
    have hne : msgEquiv i ≠ msgEquiv j := fun h => hij (msgEquiv.injective h)
    show (betaF S E F (msgEquiv i) v * betaF S E F (msgEquiv j) w).trace = 0
    generalize msgEquiv i = m1 at hne ⊢
    generalize msgEquiv j = m2 at hne ⊢
    rcases m1 with x | y <;> rcases m2 with x2 | y2 <;>
      rcases v with ⟨x', a⟩ | ⟨y', b⟩ <;> rcases w with ⟨x'', a'⟩ | ⟨y'', b'⟩ <;>
      simp only [betaF, Matrix.zero_mul, Matrix.mul_zero, trace_zero]
    · split_ifs with h1 h2
      · subst h1; subst h2
        exact absurd hvw (gameAdj_inl_inl G (fun h => hne (by rw [h])))
      all_goals simp
    · split_ifs with h1 h2
      · exact hkey x' y'' a b' (gameAdj_inl_inr G hvw)
      all_goals simp
    · split_ifs with h1 h2
      · rw [Matrix.trace_mul_comm]
        exact hkey x'' y' a' b (gameAdj_inr_inl G hvw)
      all_goals simp
    · split_ifs with h1 h2
      · subst h1; subst h2
        exact absurd hvw (gameAdj_inr_inr G (fun h => hne (by rw [h])))
      all_goals simp


/-- The question block of a vertex. -/
def blk : (X × A ⊕ Y × B) → X ⊕ Y := Sum.map Prod.fst Prod.fst

lemma clique_part (G : Game X Y A B) (v w : X × A ⊕ Y × B)
    (h : (msgEquiv.symm (blk v) : Fin (Fintype.card X + Fintype.card Y)) = msgEquiv.symm (blk w))
    (hvw : v ≠ w) : (gameGraph G).Adj v w := by
  have hb : blk v = blk w := msgEquiv.symm.injective h
  unfold gameGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hvw, ?_⟩
  rcases v with ⟨x, a⟩ | ⟨y, b⟩ <;> rcases w with ⟨x', a'⟩ | ⟨y', b'⟩ <;> simp [blk] at hb
  · subst hb
    left
    refine ⟨rfl, fun ha => hvw (by rw [ha])⟩
  · subst hb
    left
    refine ⟨rfl, fun hb' => hvw (by rw [hb'])⟩

lemma sum_block_inl {M : Type} [AddCommMonoid M] (f : X × A ⊕ Y × B → M) (x : X) :
    ∑ v ∈ Finset.univ.filter (fun v => (msgEquiv.symm (blk v) : Fin (Fintype.card X + Fintype.card Y))
        = msgEquiv.symm (Sum.inl x)), f v = ∑ a, f (Sum.inl (x, a)) := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h2 : ∑ p : Y × B, (if (msgEquiv.symm (blk (Sum.inr p : X × A ⊕ Y × B)) :
      Fin (Fintype.card X + Fintype.card Y)) = msgEquiv.symm (Sum.inl x)
      then f (Sum.inr p) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [if_neg]
    intro h
    have := msgEquiv.symm.injective h
    simp [blk] at this
  rw [h2, add_zero, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [if_pos]; rfl
  · intro x' _ hx'
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [if_neg]
    intro h
    have := msgEquiv.symm.injective h
    simp [blk] at this
    exact hx' this
  · simp

lemma sum_block_inr {M : Type} [AddCommMonoid M] (f : X × A ⊕ Y × B → M) (y : Y) :
    ∑ v ∈ Finset.univ.filter (fun v => (msgEquiv.symm (blk v) : Fin (Fintype.card X + Fintype.card Y))
        = msgEquiv.symm (Sum.inr y)), f v = ∑ b, f (Sum.inr (y, b)) := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type (f := fun p : Y × B => _)]
  have h1 : ∑ p : X × A, (if (msgEquiv.symm (blk (Sum.inl p : X × A ⊕ Y × B)) :
      Fin (Fintype.card X + Fintype.card Y)) = msgEquiv.symm (Sum.inr y)
      then f (Sum.inl p) else 0) = 0 := by
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [if_neg]
    intro h
    have := msgEquiv.symm.injective h
    simp [blk] at this
  rw [h1, zero_add, Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [if_pos]; rfl
  · intro y' _ hy'
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [if_neg]
    intro h
    have := msgEquiv.symm.injective h
    simp [blk] at this
    exact hy' this
  · simp


lemma backward (G : Game X Y A B) (hG : G.Valid) (lam : Fin d → ℝ) (hlam : ∀ r, 0 < lam r)
    (hnorm : ∑ r, lam r ^ 2 = 1)
    (hcode : CodeUsing (gameGraph G) (Fintype.card X + Fintype.card Y) (chiD lam)) :
    ∃ (E : X → A → Matrix (Fin d) (Fin d) ℂ) (F : Y → B → Matrix (Fin d) (Fin d) ℂ),
      (∀ x, IsPOVM (E x)) ∧ (∀ y, IsPOVM (F y)) ∧ winProbOf G (psiD lam) E F = 1 := by
  classical
  obtain ⟨β, hβ⟩ := hcode
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hnorm
    · exact h
  set Λ := ∑ s, lam s with hΛ
  have hΛ0 : 0 < Λ := Finset.sum_pos (fun r _ => hlam r) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set ρ := reducedB (chiD lam) with hρdef
  have hρ : ρ = diagonal (fun r => ((lam r / Λ : ℝ) : ℂ)) := reducedB_chiD lam hlam
  set part : (X × A ⊕ Y × B) → Fin (Fintype.card X + Fintype.card Y) :=
    fun v => msgEquiv.symm (blk v) with hpart
  have hclique : ∀ v w, part v = part w → v ≠ w → (gameGraph G).Adj v w :=
    fun v w h hvw => clique_part G v w h hvw
  set σ : Fin (Fintype.card X + Fintype.card Y) → Fin (Fintype.card X + Fintype.card Y) →
      Matrix (Fin d) (Fin d) ℂ := fun i z =>
    ∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v with hσdef
  have hσpsd : ∀ i z, (σ i z).PosSemidef := fun i z =>
    Matrix.posSemidef_sum _ (fun v _ => hβ.2.2.1 i v)
  set P : Fin (Fintype.card X + Fintype.card Y) → Fin (Fintype.card X + Fintype.card Y) →
      Matrix (Fin d) (Fin d) ℂ := fun i z =>
    Classical.choose (exists_suppProj (hσpsd i z)) with hPdef
  have hP : ∀ i z, IsSuppProj (σ i z) (P i z) := fun i z =>
    Classical.choose_spec (exists_suppProj (hσpsd i z))
  obtain ⟨hσρ, hcol, -, -, horth⟩ :=
    (RightEntanglement.lemma_5 (gameGraph G) _ part hclique ρ β hβ).2 rfl P hP
  -- the merged operators `γ_v = Σ_i β^i_v`
  set γ : (X × A ⊕ Y × B) → Matrix (Fin d) (Fin d) ℂ := fun v => ∑ i, β i v with hγdef
  have hγpsd : ∀ v, (γ v).PosSemidef := fun v =>
    Matrix.posSemidef_sum _ (fun i _ => hβ.2.2.1 i v)
  have hblock : ∀ z, ∑ v ∈ Finset.univ.filter (fun v => part v = z), γ v = ρ := by
    intro z
    rw [hγdef]
    simp only
    rw [Finset.sum_comm]
    have : ∀ i, ∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v = ρ * P i z :=
      fun i => (hσρ i z).1
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum, hcol z, Matrix.mul_one]
  have hblockX : ∀ x, ∑ a, γ (Sum.inl (x, a)) = ρ := by
    intro x
    rw [← sum_block_inl γ x]
    exact hblock _
  have hblockY : ∀ y, ∑ b, γ (Sum.inr (y, b)) = ρ := by
    intro y
    rw [← sum_block_inr γ y]
    exact hblock _
  -- losing pairs give orthogonal merged operators
  have horthγ : ∀ x y a b, G.V x y a b = false →
      γ (Sum.inl (x, a)) * γ (Sum.inr (y, b)) = 0 := by
    intro x y a b hl
    have hadj : Simeq (gameGraph G) (Sum.inl (x, a)) (Sum.inr (y, b)) := by
      right
      unfold gameGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inl hl⟩
    rw [hγdef]
    simp only
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hij : i = j
    · subst hij
      -- both factors live under orthogonal support projections
      set v : X × A ⊕ Y × B := Sum.inl (x, a)
      set w : X × A ⊕ Y × B := Sum.inr (y, b)
      have hsub : ∀ u, (σ i (part u) - β i u).PosSemidef := by
        intro u
        have : σ i (part u) - β i u =
            ∑ u' ∈ (Finset.univ.filter (fun u' => part u' = part u)).erase u, β i u' := by
          rw [hσdef]
          simp only
          rw [← Finset.add_sum_erase (Finset.univ.filter (fun u' => part u' = part u))
            (fun u' => β i u') (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)]
          abel
        rw [this]
        exact Matrix.posSemidef_sum _ (fun u' _ => hβ.2.2.1 i u')
      have hv := (supp_absorb (hβ.2.2.1 i v) (hsub v) (hσpsd i (part v)).1 (hP i (part v))).1
      have hw := (supp_absorb (hβ.2.2.1 i w) (hsub w) (hσpsd i (part w)).1 (hP i (part w))).2
      have hpw : part v ≠ part w := by
        intro h
        have := msgEquiv.symm.injective h
        simp [blk, v, w] at this
      rw [← hv, ← hw, Matrix.mul_assoc, ← Matrix.mul_assoc (P i (part v)),
        horth i (part v) (part w) hpw, Matrix.zero_mul, Matrix.mul_zero]
    · exact mul_eq_zero_of_trace (hβ.2.2.1 i _) (hβ.2.2.1 j _)
        (hβ.2.2.2.2 i j _ _ hij hadj)
  -- the measurements
  set Rinv : Matrix (Fin d) (Fin d) ℂ := diagonal (fun r => ((Real.sqrt (Λ / lam r) : ℝ) : ℂ))
    with hRdef
  have hRh : Rinv.IsHermitian := by
    rw [hRdef, IsHermitian, diagonal_conjTranspose]; congr 1; funext r; simp
  have hRρR : Rinv * ρ * Rinv = 1 := by
    rw [hρ, hRdef, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext r
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (Real.sqrt _), mul_assoc,
      Real.mul_self_sqrt (div_nonneg hΛ0.le (hlam r).le)]
    have := hlam r
    rw [show lam r / Λ * (Λ / lam r) = 1 by field_simp]
    simp
  have hRDR : Rinv * Dm lam * Rinv = (Λ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hRdef, Dm, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
    congr 1; funext r
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (Real.sqrt _), mul_assoc,
      Real.mul_self_sqrt (div_nonneg hΛ0.le (hlam r).le)]
    have := hlam r
    rw [show lam r * (Λ / lam r) = Λ by field_simp]
    simp
  set E : X → A → Matrix (Fin d) (Fin d) ℂ := fun x a => Rinv * γ (Sum.inl (x, a)) * Rinv with hEdef
  set F : Y → B → Matrix (Fin d) (Fin d) ℂ := fun y b => (Rinv * γ (Sum.inr (y, b)) * Rinv)ᵀ
    with hFdef
  have hE : ∀ x, IsPOVM (E x) := by
    intro x
    refine ⟨fun a => ?_, ?_⟩
    · have := (hγpsd (Sum.inl (x, a))).conjTranspose_mul_mul_same Rinv
      rwa [hRh.eq] at this
    · simp only [hEdef]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hblockX x, hRρR]
  have hF : ∀ y, IsPOVM (F y) := by
    intro y
    refine ⟨fun b => ?_, ?_⟩
    · have := (hγpsd (Sum.inr (y, b))).conjTranspose_mul_mul_same Rinv
      rw [hRh.eq] at this
      exact this.transpose
    · simp only [hFdef]
      rw [← transpose_sum, ← Finset.sum_mul, ← Finset.mul_sum, hblockY y, hRρR, transpose_one]
  have hlose : ∀ x y a b, G.V x y a b = false → corr (psiD lam) (E x a) (F y b) = 0 := by
    intro x y a b hl
    rw [corr_psiD]
    have h0 := horthγ x y a b hl
    have : E x a * Dm lam * (F y b)ᵀ * Dm lam =
        (Λ : ℂ) • (Rinv * (γ (Sum.inl (x, a)) * γ (Sum.inr (y, b))) * Rinv * Dm lam) := by
      simp only [hEdef, hFdef, transpose_transpose]
      rw [show Rinv * γ (Sum.inl (x, a)) * Rinv * Dm lam * (Rinv * γ (Sum.inr (y, b)) * Rinv) *
          Dm lam = Rinv * γ (Sum.inl (x, a)) * (Rinv * Dm lam * Rinv) * γ (Sum.inr (y, b)) *
          Rinv * Dm lam by simp only [Matrix.mul_assoc], hRDR]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [this, h0]
    simp
  refine ⟨E, F, hE, hF, ?_⟩
  unfold winProbOf
  have hxy : ∀ x y, ∑ a, ∑ b, (if G.V x y a b then corr (psiD lam) (E x a) (F y b) else 0) = 1 := by
    intro x y
    rw [← corr_sum_one lam hnorm (E x) (F y) (hE x) (hF y)]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    split_ifs with h
    · rfl
    · rw [hlose x y a b (by simpa using h)]
  simp only [hxy, mul_one]
  exact hG.2

end RE6

open RE6 in
/-- Theorem 6 (perfect-strategy correspondence), arXiv:2610.06512v1, p. 14. Let `G` be a game
(nonempty finite question sets, nonempty answer sets, full-support distribution), and let
`D = diag(λ_1, …, λ_d) > 0` with `Tr(D²) = 1`; put `|ψ_D⟩ = ∑_r λ_r |r, r⟩` and
`|χ_D⟩ = (Tr D)^{-1/2} ∑_r √λ_r |r, r⟩` (29). Then `G` has a perfect strategy using `|ψ_D⟩` iff
`N_G` admits a `q`-message one-shot zero-error code using `|χ_D⟩`, `q = |X| + |Y|`. Both directions
preserve Schmidt rank and maximal entanglement: `ψ_D` and `χ_D` have the same Schmidt rank, and one
is maximally entangled iff the other is. -/
theorem solution {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) (hG : G.Valid) (d : ℕ) (lam : Fin d → ℝ)
    (hlam : ∀ r, 0 < lam r) (hnorm : ∑ r, lam r ^ 2 = 1) :
    ((∃ (E : X → A → Matrix (Fin d) (Fin d) ℂ) (F : Y → B → Matrix (Fin d) (Fin d) ℂ),
        (∀ x, IsPOVM (E x)) ∧ (∀ y, IsPOVM (F y)) ∧ winProbOf G (psiD lam) E F = 1) ↔
      CodeUsing (gameGraph G) (Fintype.card X + Fintype.card Y) (chiD lam)) ∧
    schmidtRank (psiD lam) = schmidtRank (chiD lam) ∧
    (IsMaxEntangled (psiD lam) ↔ IsMaxEntangled (chiD lam)) := by
  refine ⟨⟨fun ⟨E, F, hE, hF, hw⟩ => forward G hG lam hlam hnorm E F hE hF hw,
    fun h => backward G hG lam hlam hnorm h⟩, ?_, maxEnt_iff lam hlam hnorm⟩
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hnorm
    · exact h
  have hΛ0 : 0 < ∑ s, lam s := Finset.sum_pos (fun r _ => hlam r) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  unfold schmidtRank
  rw [coeff_psiD, coeff_chiD, rank_diag_pos lam (fun r => (hlam r).ne'),
    rank_diag_pos (cr lam) (fun r => by
      unfold cr
      exact (div_pos (Real.sqrt_pos.mpr (hlam r)) (Real.sqrt_pos.mpr hΛ0)).ne')]

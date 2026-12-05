-- Prove2me | solution 1 for Sawin2026.Slopes.log_gramR_submodular
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T16:44:55.62606+00:00
-- url     : https://prove2.me/submissions/19bbecca-5525-4b2a-936d-f32767499b79

import Definitions.hex_9b.hex_e8.Def_Sawin2026_Slopes

/-!
# Slopes: submodularity of the Gram determinant (Fischer's inequality for Gram matrices)

For real matrices `C, P, Q` with rows in `ℝ^d`, write `[C; P]` for stacking rows and
`G(M) = det (M Mᵀ)`. Target (classical; draft until gated):

`G([C; P; Q]) · G(C) ≤ G([C; P]) · G([C; Q])`.

Read with `C` a basis of `Λ₁ ∩ Λ₂`, `[C; P]` of `Λ₁`, `[C; Q]` of `Λ₂` (such adapted bases exist
when `Λ₁ ∩ Λ₂` is primitive in both, e.g. for saturated `Λ₁, Λ₂ ⊆ ℤ^d`; that step is not
formalized here), this is the submodularity
of the log covolume that underlies slopes and Harder-Narasimhan filtrations of lattices.

Draft (2026-12-06). Not published.
-/

open Matrix

namespace Sawin2026.Slopes

variable {d : ℕ}

lemma gramR_nonneg {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m (Fin d) ℝ) :
    0 ≤ gramR M := by
  unfold gramR
  have h := Matrix.posSemidef_self_mul_conjTranspose M
  simpa using h.det_nonneg

/-- Reordering rows does not change the Gram determinant. -/
lemma gramR_submatrix_equiv {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m']
    [DecidableEq m'] (M : Matrix m (Fin d) ℝ) (e : m' ≃ m) :
    gramR (M.submatrix e id) = gramR M := by
  unfold gramR
  have : M.submatrix e id * (M.submatrix e id)ᵀ = (M * Mᵀ).submatrix e e := by
    ext i j; simp [Matrix.mul_apply]
  rw [this, Matrix.det_submatrix_equiv_self]

/-- A vanishing combination of rows forces the Gram determinant to vanish. -/
lemma gramR_eq_zero_of_vecMul {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m (Fin d) ℝ)
    (c : m → ℝ) (hc0 : c ≠ 0) (hc : c ᵥ* M = 0) : gramR M = 0 := by
  unfold gramR
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨c, hc0, ?_⟩
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, hc, Matrix.mulVec_zero]

/-- Conversely, a vanishing Gram determinant gives a vanishing combination of rows. -/
lemma exists_vecMul_of_gramR_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m (Fin d) ℝ) (h : gramR M = 0) : ∃ c : m → ℝ, c ≠ 0 ∧ c ᵥ* M = 0 := by
  unfold gramR at h
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨c, hc0, ?_⟩
  have h1 : c ⬝ᵥ ((M * Mᵀ) *ᵥ c) = 0 := by rw [hc, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose] at h1
  have h2 : (c ᵥ* M) ⬝ᵥ (c ᵥ* M) = 0 := by
    rw [← h1]
  exact dotProduct_self_eq_zero.mp h2

/-- Adding a row orthogonal to all rows of `X` multiplies the Gram determinant by its squared
length. -/
lemma gramR_snoc_orth {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m (Fin d) ℝ)
    (r : Fin d → ℝ) (hr : X *ᵥ r = 0) :
    gramR (fromRows X (Matrix.of fun (_ : Unit) => r)) = gramR X * (r ⬝ᵥ r) := by
  unfold gramR
  have h12 : X * (Matrix.of fun (_ : Unit) => r)ᵀ = 0 := by
    ext i u
    have := congrFun hr i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h21 : (Matrix.of fun (_ : Unit) => r) * Xᵀ = 0 := by
    ext u i
    have := congrFun hr i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  rw [transpose_fromRows, fromRows_mul_fromCols, h12, h21, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_unique ((Matrix.of fun (_ : Unit) => r) * (Matrix.of fun (_ : Unit) => r)ᵀ)]
  simp [Matrix.mul_apply, dotProduct]

/-- Adding a combination of the rows of `X` to the new row does not change the Gram
determinant. -/
lemma gramR_snoc_shift {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m (Fin d) ℝ)
    (r : Fin d → ℝ) (c : m → ℝ) :
    gramR (fromRows X (Matrix.of fun (_ : Unit) => r + c ᵥ* X)) =
      gramR (fromRows X (Matrix.of fun (_ : Unit) => r)) := by
  set E : Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ :=
    fromBlocks 1 0 (Matrix.of fun (_ : Unit) => c) 1 with hE
  have hM : fromRows X (Matrix.of fun (_ : Unit) => r + c ᵥ* X) =
      E * fromRows X (Matrix.of fun (_ : Unit) => r) := by
    rw [hE, fromBlocks_mul_fromRows]
    ext i j
    rcases i with i | u
    · simp
    · simp [Matrix.mul_apply, vecMul, dotProduct, add_comm]
  have hdet : E.det = 1 := by
    rw [hE, Matrix.det_fromBlocks_zero₁₂]; simp
  unfold gramR
  rw [hM, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Eᵀ, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, hdet]
  ring

/-- When the rows of `X` are independent, every vector splits as a residual orthogonal to the
rows plus a combination of the rows. -/
lemma exists_residual {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m (Fin d) ℝ)
    (hX : gramR X ≠ 0) (q : Fin d → ℝ) :
    ∃ (c : m → ℝ) (r : Fin d → ℝ), q = r + c ᵥ* X ∧ X *ᵥ r = 0 := by
  set c := (X * Xᵀ)⁻¹ *ᵥ (X *ᵥ q) with hc
  refine ⟨c, q - c ᵥ* X, by abel, ?_⟩
  have hu : IsUnit (X * Xᵀ).det := isUnit_iff_ne_zero.mpr hX
  rw [Matrix.mulVec_sub, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hc,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, sub_self]

/-- The residual against a larger family of rows is no longer. -/
lemma dot_residual_le {m : Type*} [Fintype m] (X : Matrix m (Fin d) ℝ) (r₁ r₂ : Fin d → ℝ)
    (c : m → ℝ) (hr₂ : X *ᵥ r₂ = 0) (h : r₁ = r₂ + c ᵥ* X) : r₂ ⬝ᵥ r₂ ≤ r₁ ⬝ᵥ r₁ := by
  have h0 : r₂ ⬝ᵥ (c ᵥ* X) = 0 := by
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, hr₂, dotProduct_zero]
  have hw : 0 ≤ (c ᵥ* X) ⬝ᵥ (c ᵥ* X) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [h, add_dotProduct, dotProduct_add, dotProduct_add, h0, dotProduct_comm (c ᵥ* X) r₂, h0]
  linarith

/-- Dependent rows stay dependent after appending a row. -/
lemma gramR_snoc_eq_zero {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m (Fin d) ℝ)
    (hX : gramR X = 0) (q : Fin d → ℝ) :
    gramR (fromRows X (Matrix.of fun (_ : Unit) => q)) = 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_vecMul_of_gramR_eq_zero X hX
  refine gramR_eq_zero_of_vecMul _ (Sum.elim c 0) ?_ ?_
  · intro h; apply hc0; funext i; exact congrFun h (Sum.inl i)
  · rw [sumElim_vecMul_fromRows, hc, zero_add]; ext j; simp [vecMul, dotProduct]

/-- One step of the induction: append one row `q` to `Q`. -/
lemma fischer_step {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (C : Matrix α (Fin d) ℝ) (P : Matrix β (Fin d) ℝ)
    (Q₀ : Matrix γ (Fin d) ℝ) (q : Fin d → ℝ)
    (ih : gramR (fromRows (fromRows C P) Q₀) * gramR C ≤
      gramR (fromRows C P) * gramR (fromRows C Q₀)) :
    gramR (fromRows (fromRows (fromRows C P) Q₀) (Matrix.of fun (_ : Unit) => q)) * gramR C ≤
      gramR (fromRows C P) * gramR (fromRows (fromRows C Q₀) (Matrix.of fun (_ : Unit) => q)) := by
  set X := fromRows (fromRows C P) Q₀ with hXdef
  set X₁ := fromRows C Q₀ with hX₁def
  by_cases hX : gramR X = 0
  · rw [gramR_snoc_eq_zero X hX, zero_mul]
    exact mul_nonneg (gramR_nonneg _) (gramR_nonneg _)
  -- rows of `X₁` are rows of `X`
  have hpad : ∀ c : α ⊕ γ → ℝ,
      c ᵥ* X₁ = (Sum.elim (Sum.elim (c ∘ Sum.inl) 0) (c ∘ Sum.inr)) ᵥ* X := by
    intro c
    rw [hXdef, hX₁def, sumElim_vecMul_fromRows, sumElim_vecMul_fromRows, zero_vecMul, add_zero,
      ← sumElim_vecMul_fromRows, Sum.elim_comp_inl_inr]
  have hX₁ : gramR X₁ ≠ 0 := by
    intro h0
    apply hX
    obtain ⟨c, hc0, hc⟩ := exists_vecMul_of_gramR_eq_zero X₁ h0
    refine gramR_eq_zero_of_vecMul X _ ?_ (by rw [← hpad]; exact hc)
    intro h
    apply hc0
    funext i
    rcases i with i | i
    · exact congrFun h (Sum.inl (Sum.inl i))
    · exact congrFun h (Sum.inr i)
  obtain ⟨c₂, r₂, hq₂, hr₂⟩ := exists_residual X hX q
  obtain ⟨c₁, r₁, hq₁, hr₁⟩ := exists_residual X₁ hX₁ q
  have hρ : r₂ ⬝ᵥ r₂ ≤ r₁ ⬝ᵥ r₁ := by
    refine dot_residual_le X r₁ r₂ (c₂ - Sum.elim (Sum.elim (c₁ ∘ Sum.inl) 0) (c₁ ∘ Sum.inr))
      hr₂ ?_
    rw [sub_vecMul, ← hpad]
    have : r₁ = q - c₁ ᵥ* X₁ := by rw [hq₁]; abel
    rw [this, hq₂]; abel
  have hL : gramR (fromRows X (Matrix.of fun (_ : Unit) => q)) = gramR X * (r₂ ⬝ᵥ r₂) := by
    rw [hq₂, gramR_snoc_shift, gramR_snoc_orth X r₂ hr₂]
  have hR : gramR (fromRows X₁ (Matrix.of fun (_ : Unit) => q)) = gramR X₁ * (r₁ ⬝ᵥ r₁) := by
    rw [hq₁, gramR_snoc_shift, gramR_snoc_orth X₁ r₁ hr₁]
  rw [hL, hR]
  have h2 : 0 ≤ r₂ ⬝ᵥ r₂ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hPX : 0 ≤ gramR (fromRows C P) * gramR X₁ :=
    mul_nonneg (gramR_nonneg _) (gramR_nonneg _)
  calc gramR X * (r₂ ⬝ᵥ r₂) * gramR C = gramR X * gramR C * (r₂ ⬝ᵥ r₂) := by ring
    _ ≤ gramR (fromRows C P) * gramR X₁ * (r₂ ⬝ᵥ r₂) := mul_le_mul_of_nonneg_right ih h2
    _ ≤ gramR (fromRows C P) * gramR X₁ * (r₁ ⬝ᵥ r₁) := mul_le_mul_of_nonneg_left hρ hPX
    _ = gramR (fromRows C P) * (gramR X₁ * (r₁ ⬝ᵥ r₁)) := by ring

/-- Splitting off the last row of a `Fin (n+1)`-indexed block, up to reordering rows. -/
lemma gramR_fromRows_succ {ζ : Type*} [Fintype ζ] [DecidableEq ζ] {n : ℕ}
    (Z : Matrix ζ (Fin d) ℝ) (Q : Matrix (Fin (n + 1)) (Fin d) ℝ) :
    gramR (fromRows Z Q) =
      gramR (fromRows (fromRows Z (Q.submatrix Fin.castSucc id))
        (Matrix.of fun (_ : Unit) => Q (Fin.last n))) := by
  set e : (ζ ⊕ Fin n) ⊕ Unit ≃ ζ ⊕ Fin (n + 1) :=
    (Equiv.sumAssoc ζ (Fin n) Unit).trans
      (Equiv.sumCongr (Equiv.refl ζ)
        ((Equiv.sumCongr (Equiv.refl (Fin n)) finOneEquiv.symm).trans finSumFinEquiv)) with he
  rw [← gramR_submatrix_equiv (fromRows Z Q) e]
  congr 1
  ext i j
  rcases i with (i | i) | u
  · simp [he]
  · simp [he, Fin.castSucc]
  · simp [he, Fin.last, Fin.natAdd]

lemma gramR_fromRows_zero {ζ : Type*} [Fintype ζ] [DecidableEq ζ]
    (Z : Matrix ζ (Fin d) ℝ) (Q : Matrix (Fin 0) (Fin d) ℝ) :
    gramR (fromRows Z Q) = gramR Z := by
  rw [← gramR_submatrix_equiv (fromRows Z Q) (Equiv.sumEmpty ζ (Fin 0)).symm]
  congr 1

/-- **Fischer's inequality for Gram determinants**, `Fin n` rows appended. -/
lemma gramR_fischer_fin {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (C : Matrix α (Fin d) ℝ) (P : Matrix β (Fin d) ℝ) :
    ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin d) ℝ),
      gramR (fromRows (fromRows C P) Q) * gramR C ≤
        gramR (fromRows C P) * gramR (fromRows C Q)
  | 0, Q => by rw [gramR_fromRows_zero, gramR_fromRows_zero, mul_comm]
  | n + 1, Q => by
    rw [gramR_fromRows_succ, gramR_fromRows_succ C Q]
    exact fischer_step C P _ _ (gramR_fischer_fin C P n _)

lemma gramR_fromRows_reindex {ζ γ γ' : Type*} [Fintype ζ] [DecidableEq ζ] [Fintype γ]
    [DecidableEq γ] [Fintype γ'] [DecidableEq γ'] (Z : Matrix ζ (Fin d) ℝ)
    (Q : Matrix γ (Fin d) ℝ) (e : γ ≃ γ') :
    gramR (fromRows Z Q) = gramR (fromRows Z (Q.submatrix e.symm id)) := by
  rw [← gramR_submatrix_equiv (fromRows Z Q) (Equiv.sumCongr (Equiv.refl ζ) e.symm)]
  congr 1
  ext i j
  rcases i with i | i <;> simp

/-- **Fischer's inequality for Gram determinants.** For real matrices `C, P, Q` with rows in
`ℝ^d`: `G([C; P; Q]) · G(C) ≤ G([C; P]) · G([C; Q])`. -/
theorem gramR_fischer {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (C : Matrix α (Fin d) ℝ) (P : Matrix β (Fin d) ℝ)
    (Q : Matrix γ (Fin d) ℝ) :
    gramR (fromRows (fromRows C P) Q) * gramR C ≤ gramR (fromRows C P) * gramR (fromRows C Q) := by
  rw [gramR_fromRows_reindex (fromRows C P) Q (Fintype.equivFin γ),
    gramR_fromRows_reindex C Q (Fintype.equivFin γ)]
  exact gramR_fischer_fin C P _ _

/-- **Submodularity of `log G`** (log form of `gramR_fischer`; equivalently the degree
`-(1/2) log G` is supermodular), for independent rows:
`log G([C; P; Q]) + log G(C) ≤ log G([C; P]) + log G([C; Q])`. -/
theorem log_gramR_submodular {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (C : Matrix α (Fin d) ℝ)
    (P : Matrix β (Fin d) ℝ) (Q : Matrix γ (Fin d) ℝ)
    (h : 0 < gramR (fromRows (fromRows C P) Q)) (hC : 0 < gramR C) :
    Real.log (gramR (fromRows (fromRows C P) Q)) + Real.log (gramR C) ≤
      Real.log (gramR (fromRows C P)) + Real.log (gramR (fromRows C Q)) := by
  have hF := gramR_fischer C P Q
  have hpos : 0 < gramR (fromRows C P) * gramR (fromRows C Q) :=
    lt_of_lt_of_le (mul_pos h hC) hF
  have hCP : 0 < gramR (fromRows C P) := by
    rcases (gramR_nonneg (fromRows C P)).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
  have hCQ : 0 < gramR (fromRows C Q) := by
    rcases (gramR_nonneg (fromRows C Q)).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  rw [← Real.log_mul h.ne' hC.ne', ← Real.log_mul hCP.ne' hCQ.ne']
  exact Real.log_le_log (mul_pos h hC) hF

/-- Sawin's sublattice floor in slope language: for a lattice of rank `k > 0`,
`X ≤ log G` exactly when the slope is at most `-X / (2k)`. -/
lemma le_log_gramR_iff_slope_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (M : Matrix m (Fin d) ℝ) (X : ℝ) :
    X ≤ Real.log (gramR M) ↔ latticeSlope M ≤ -X / (2 * Fintype.card m) := by
  have hk : (0 : ℝ) < 2 * Fintype.card m := by
    have : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
    linarith
  unfold latticeSlope
  rw [div_le_div_iff_of_pos_right hk]
  constructor <;> intro h <;> linarith

end Sawin2026.Slopes


open Sawin2026.Slopes Sawin2026 in
theorem solution {d : ℕ} {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (C : Matrix α (Fin d) ℝ)
    (P : Matrix β (Fin d) ℝ) (Q : Matrix γ (Fin d) ℝ)
    (h : 0 < gramR (fromRows (fromRows C P) Q)) (hC : 0 < gramR C) :
    Real.log (gramR (fromRows (fromRows C P) Q)) + Real.log (gramR C) ≤
      Real.log (gramR (fromRows C P)) + Real.log (gramR (fromRows C Q)) :=
  Sawin2026.Slopes.log_gramR_submodular C P Q h hC

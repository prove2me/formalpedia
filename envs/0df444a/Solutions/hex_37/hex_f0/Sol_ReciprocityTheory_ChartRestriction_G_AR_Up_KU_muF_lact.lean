-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.KU.muF_lact
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:44:06.320495+00:00
-- url     : https://prove2.me/submissions/2f909db5-fb1c-4dcf-a068-e51dfc509582

import Definitions.hex_92.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfC
import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD in
theorem aux_hermC_inv {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) (τ : X.Ψ) (u v : Fin r → ℂ) :
    hermC τ.1 X.Gm (Matrix.mulVec ((γ : Matrix (Fin r) (Fin r) E).map τ.1) u)
        (Matrix.mulVec ((γ : Matrix (Fin r) (Fin r) E).map τ.1) v) = hermC τ.1 X.Gm u v := by
  classical
  set M : Matrix (Fin r) (Fin r) ℂ := (γ : Matrix (Fin r) (Fin r) E).map τ.1 with hM
  set G' : Matrix (Fin r) (Fin r) ℂ := X.Gm.map τ.1 with hG'
  have hE : ∀ i j, ∑ a, ∑ b, (γ : Matrix (Fin r) (Fin r) E) a i * X.Gm a b * cc ((γ : Matrix (Fin r) (Fin r) E) b j) = X.Gm i j := by
    intro i j
    have h := (X.Γ_stab γ hγ).1 (Pi.single i 1) (Pi.single j 1)
    simpa [herm, cc, Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hC : ∀ i j, ∑ a, ∑ b, M a i * G' a b * (starRingEnd ℂ) (M b j) = G' i j := by
    intro i j
    have h := congrArg τ.1 (hE i j)
    simpa [hM, hG', map_sum, map_mul, cc, IsCMField.complexEmbedding_complexConj, Matrix.map_apply] using h
  have hdef : ∀ u v : Fin r → ℂ, hermC τ.1 X.Gm u v = u ⬝ᵥ (G' *ᵥ (fun b => (starRingEnd ℂ) (v b))) := by
    intro u v
    simp only [hermC, dotProduct, Matrix.mulVec, hG', Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  have hconj : (fun b => (starRingEnd ℂ) ((M *ᵥ v) b)) = (M.map (starRingEnd ℂ)) *ᵥ (fun b => (starRingEnd ℂ) (v b)) := by
    funext b
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hG : Mᵀ * (G' * M.map (starRingEnd ℂ)) = G' := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply]
    rw [← hC i j]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  have step : ∀ w : Fin r → ℂ, (M *ᵥ u) ⬝ᵥ ((G' * M.map (starRingEnd ℂ)) *ᵥ w) = u ⬝ᵥ (G' *ᵥ w) := by
    intro w
    have h2 : Mᵀ * (G' * M.map (starRingEnd ℂ)) = G' := hG
    calc (M *ᵥ u) ⬝ᵥ ((G' * M.map (starRingEnd ℂ)) *ᵥ w)
        = (u ᵥ* Mᵀ) ⬝ᵥ ((G' * M.map (starRingEnd ℂ)) *ᵥ w) := by rw [Matrix.vecMul_transpose]
      _ = ((u ᵥ* Mᵀ) ᵥ* (G' * M.map (starRingEnd ℂ))) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
      _ = (u ᵥ* (Mᵀ * (G' * M.map (starRingEnd ℂ)))) ⬝ᵥ w := by rw [Matrix.vecMul_vecMul]
      _ = (u ᵥ* G') ⬝ᵥ w := by rw [h2]
      _ = u ⬝ᵥ (G' *ᵥ w) := (Matrix.dotProduct_mulVec _ _ _).symm
  rw [hdef, hdef, hconj, Matrix.mulVec_mulVec]
  exact step _

open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD in
theorem aux_gram_lact {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) (x : Frame X.Ψ r) (τ : X.Ψ) :
    gram τ.1 X.Gm (mat (lact γ x) τ) = gram τ.1 X.Gm (mat x τ) := by
  ext a b
  have hcol : ∀ c, ReciprocityTheory.ChartRestriction.G.FD.col (mat (lact γ x) τ) c =
      Matrix.mulVec ((γ : Matrix (Fin r) (Fin r) E).map τ.1) (ReciprocityTheory.ChartRestriction.G.FD.col (mat x τ) c) := by
    intro c; funext k
    simp [ReciprocityTheory.ChartRestriction.G.FD.col, mat, lact, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.map_apply]
    rfl
  simp only [ReciprocityTheory.ChartRestriction.G.FD.gram, Matrix.of_apply, hcol]
  exact aux_hermC_inv X hγ τ _ _

open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD in
theorem aux_dom_lact {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    lact γ x ∈ X.dom := by
  intro τ
  have h := hx τ
  refine ⟨?_, fun i => ?_⟩
  · have hm : mat (lact γ x) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ := by
      ext a b; simp [mat, lact, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]; rfl
    rw [hm, Matrix.det_mul]
    refine mul_ne_zero ?_ h.1
    rw [show ((γ : Matrix (Fin r) (Fin r) E).map τ.1).det = τ.1 (γ : Matrix (Fin r) (Fin r) E).det from (RingHom.map_det τ.1 _).symm]
    have : (γ : Matrix (Fin r) (Fin r) E).det ≠ 0 := by
      have := (Matrix.GeneralLinearGroup.det γ).ne_zero
      simpa using this
    exact (map_ne_zero τ.1).mpr this
  · have := h.2 i
    simpa [dmin, aux_gram_lact X hγ x τ] using this

open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates in
theorem aux_cpt_lact {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : Data E r) (γ : GL (Fin r) E) (x0 : Frame X.Ψ r) (z : V (nd X)) :
    cpt X (lact γ x0) z = lact γ (cpt X x0 z) := by
  funext τ
  have h1 : mat (lact γ x0) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x0 τ := by
    ext a b; simp [mat, lact, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]; rfl
  have h2 : mat (cpt X x0 z) τ = mat x0 τ * mat (nmat X z) τ := rfl
  show (mat (lact γ x0) τ * mat (nmat X z) τ : Matrix (Fin r) (Fin r) ℂ) =
    ((γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat (cpt X x0 z) τ : Matrix (Fin r) (Fin r) ℂ)
  rw [h1, h2, Matrix.mul_assoc]

open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates in
theorem aux_lact_inv {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    {Ψ : Finset (E →+* ℂ)} (γ : GL (Fin r) E) (x : Frame Ψ r) :
    lact γ⁻¹ (lact γ x) = x := by
  funext τ
  have hinv : ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 *
      (γ : Matrix (Fin r) (Fin r) E).map τ.1 = 1 := by
    have h := congrArg (fun A : Matrix (Fin r) (Fin r) E => A.map τ.1)
      (show ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) * (γ : Matrix (Fin r) (Fin r) E) = 1 by simp)
    simpa [Matrix.map_mul] using h
  show ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 *
      (mat (lact γ x) τ) = (mat x τ : Matrix (Fin r) (Fin r) ℂ)
  have h1 : mat (lact γ x) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ := by
    ext a b; simp [mat, lact, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]; rfl
  rw [h1, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates in
theorem aux_OmF_lact {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) (x0 : Frame X.Ψ r) :
    OmF X (lact γ x0) = OmF X x0 := by
  ext z
  simp only [OmF, Set.mem_setOf_eq]
  rw [aux_cpt_lact]
  constructor
  · intro h
    have h2 := aux_dom_lact X (inv_mem hγ) h
    rwa [aux_lact_inv] at h2
  · exact aux_dom_lact X hγ
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.KU
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Matrix
open scoped ENNReal ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem _root_.solution (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) (x0 : Frame X.Ψ r) :
    muF X (lact γ x0) = muF X x0  := by
  have hd : ∀ z, densF X (lact γ x0) z = densF X x0 z := by
    intro z
    unfold densF
    rw [aux_cpt_lact]
    simp only [dmin, aux_gram_lact X hγ]
  unfold muF
  rw [aux_OmF_lact X hγ x0]
  simp only [hd]


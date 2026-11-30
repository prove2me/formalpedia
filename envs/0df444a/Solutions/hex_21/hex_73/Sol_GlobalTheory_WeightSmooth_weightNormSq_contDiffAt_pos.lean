-- Prove2me | solution 1 for GlobalTheory.WeightSmooth.weightNormSq_contDiffAt_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:52:02.900557+00:00
-- url     : https://prove2.me/submissions/d179178d-d0fc-46a5-8416-e1339b8d7242

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_df.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPos
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_HermFrame_IsHermFrame_mContDiffAt
import Theorems.hex_44.hex_77.Thm_GlobalTheory_HermFrame_MContDiffAt_conjTranspose
import Theorems.hex_c9.hex_2e.Thm_GlobalTheory_HermFrame_posDef_gradedGram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.WeightSmooth
namespace GlobalTheory.WeightSmooth
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → ∀ y ∈ Y, ∀ lam : Fin n → ℝ,
      ContDiffAt ℝ 2 (weightNormSq H π A lam) y ∧ 0 < weightNormSq H π A lam y := by
  intro E _ _ _ _ _ ι _ n U H Y π A hH hA y hy lam
  have hπy : π y ∈ U := hA.mapsTo hy
  have hYn : Y ∈ nhds y := hA.isOpen.mem_nhds hy

  have hπ : ContDiffAt ℝ ∞ π y := ((hA.hol_proj.contDiffAt hYn).restrict_scalars ℝ)
  have hHπ : MContDiffAt ∞ (fun x => H (π x)) y := fun a b =>
    ((hH.isHermFrame.mContDiffAt hπy) a b).comp y hπ
  have hAm : MContDiffAt ∞ A y := fun a b => ((hA.hol_frame a b).contDiffAt hYn).restrict_scalars ℝ
  have hG : MContDiffAt ∞ (adaptedGram H π A) y :=
    (hAm.transpose.mul hHπ).mul hAm.conjTranspose.transpose

  have hpos : (adaptedGram H π A y).PosDef := by
    have hu : IsUnit (A y)ᵀ := (Matrix.isUnit_iff_isUnit_det _).2 (by
      rw [det_transpose]; exact hA.isUnit y hy)
    have := (hH.posDef (π y) hπy).mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu)
    convert this using 2
    ext a b; rfl
  have hi : ∀ i, ContDiffAt ℝ ∞ (fun x => (lineGram H π A i x () ()).re) y ∧
      0 < (lineGram H π A i y () ()).re := by
    intro i
    have hstep : MContDiffAt ∞ (fun x => stepGram (adaptedGram H π A x) i) y :=
      hG.submatrix _ _
    have hsp : (stepGram (adaptedGram H π A y) i).PosDef := by
      refine hpos.submatrix ?_
      rintro (a | a) (b | b) hab
      · exact congrArg _ (Fin.castLE_injective i.2.le hab)
      · exact absurd (congrArg Fin.val hab) a.2.ne
      · exact absurd (congrArg Fin.val hab) b.2.ne'
      · rfl
    have hsub : IsUnit (subGram (stepGram (adaptedGram H π A y) i)).det := by
      have : (subGram (stepGram (adaptedGram H π A y) i)).PosDef :=
        hsp.submatrix Sum.inl_injective
      exact (Matrix.isUnit_iff_isUnit_det _).1 this.isUnit
    have hq := (hstep.quotGram hsub) () ()
    refine ⟨reCLM.contDiff.contDiffAt.comp y hq, ?_⟩
    have h1 := (posDef_gradedGram hpos i)
    have h2 : 0 < gradedGram (adaptedGram H π A y) i () () := h1.diag_pos
    exact (Complex.pos_iff.1 h2).1
  refine ⟨?_, ?_⟩
  · unfold weightNormSq
    refine contDiffAt_prod fun i _ => ?_
    exact (((hi i).1.of_le (by norm_cast)).rpow_const_of_ne (hi i).2.ne')
  · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hi i).2 _
end GlobalTheory.WeightSmooth

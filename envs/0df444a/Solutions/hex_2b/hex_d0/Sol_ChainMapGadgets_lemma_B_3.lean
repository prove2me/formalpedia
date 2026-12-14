-- Prove2me | solution 1 for ChainMapGadgets.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:26:21.114596+00:00
-- url     : https://prove2.me/submissions/dd8fe057-fe86-404f-834e-eb11b4515542

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

open ChainMapGadgets

theorem solution (A B : CSSCode) (ζ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2))
    (hζ1 : ζ1 ∈ Diag1 B A) :
    ∃ f : A.H1co →ₗ[ZMod 2] B.H1co →ₗ[ZMod 2] ZMod 2,
      ∀ (xA : Fin A.n → ZMod 2) (hA : xA ∈ A.cocycles) (xB : Fin B.n → ZMod 2)
        (hB : xB ∈ B.cocycles),
        f (Submodule.Quotient.mk ⟨xA, hA⟩) (Submodule.Quotient.mk ⟨xB, hB⟩) =
          xA ⬝ᵥ (ζ1 *ᵥ xB) := by
  obtain ⟨ζ2, ζ0, h1', h2'⟩ : ∃ (ζ2 : Matrix (Fin A.rZ) (Fin B.rX) (ZMod 2))
      (ζ0 : Matrix (Fin A.rX) (Fin B.rZ) (ZMod 2)),
      A.HZᵀ * ζ2 = ζ1 * B.HXᵀ ∧ A.HX * ζ1 = ζ0 * B.HZ := by
    obtain ⟨⟨ζ2, ζ1', ζ0⟩, ⟨h1, h2⟩, hproj⟩ := hζ1
    change ζ1' = ζ1 at hproj
    subst ζ1'
    exact ⟨ζ2, ζ0, h1, h2⟩
  let g := (Matrix.toLinearMap₂' (ZMod 2) ζ1).compl₁₂ A.cocycles.subtype B.cocycles.subtype
  refine ⟨g.liftQ₂ _ _ ?_ ?_, ?_⟩
  · intro x hx
    rw [Submodule.mem_comap, Submodule.subtype_apply, CSSCode.coboundaries,
      LinearMap.mem_range] at hx
    obtain ⟨u, hu⟩ := hx
    rw [LinearMap.mem_ker]
    ext y
    have hy : B.HZ *ᵥ (y : Fin B.n → ZMod 2) = 0 := y.2
    rw [Matrix.mulVecLin_apply] at hu
    simp only [g, LinearMap.compl₁₂_apply, Submodule.subtype_apply, Matrix.toLinearMap₂'_apply',
      LinearMap.zero_apply]
    rw [← hu, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h2',
      ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero, dotProduct_zero]
  · intro y hy
    rw [Submodule.mem_comap, Submodule.subtype_apply, CSSCode.coboundaries,
      LinearMap.mem_range] at hy
    obtain ⟨v, hv⟩ := hy
    rw [LinearMap.mem_ker]
    ext x
    have hx : A.HZ *ᵥ (x : Fin A.n → ZMod 2) = 0 := x.2
    rw [Matrix.mulVecLin_apply] at hv
    simp only [g, LinearMap.flip_apply, LinearMap.compl₁₂_apply, Submodule.subtype_apply,
      Matrix.toLinearMap₂'_apply', LinearMap.zero_apply]
    rw [← hv, Matrix.mulVec_mulVec, ← h1', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hx, zero_dotProduct]
  · intro xA hA xB hB
    simp only [g, LinearMap.liftQ₂_mk, LinearMap.compl₁₂_apply, Submodule.subtype_apply,
      Matrix.toLinearMap₂'_apply']

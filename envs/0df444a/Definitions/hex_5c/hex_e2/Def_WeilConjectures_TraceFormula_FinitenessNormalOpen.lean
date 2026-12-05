-- Prove2me | Definitions.hex_5c.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalOpen
-- name    : WeilConjectures_TraceFormula_FinitenessNormalOpen
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:47:05.995736+00:00
-- url     : https://prove2.me/theorems/5ce22c80-e53d-5eaf-af4c-f3fdbfcca24c
-- title:
--   Relative normalization of an integral morphism followed by an open immersion
-- statement:
--   Let $f=p\,j:X\to Y$ with $p:X\to V$ integral and $j:V\to Y$ an open immersion ($f$ quasi-compact and quasi-separated). The relative normalization of $f$ (Mathlib's `Scheme.Hom.normalization`) contains $X$ as an open subscheme: `toNormalization` is an open immersion (instance), with image the preimage of $j(V)$; the base change of $f$ along $j$ is integral (instance). Also: if $f\,g$ is smooth of relative dimension $n$ and $g$ is étale, then $f$ is smooth of relative dimension $n$.
-- source:
--   Auxiliary material of this formalization (algebraic geometry), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative normalization of an integral morphism followed by an open immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

section Normalization

variable {X Y V : Scheme.{u}} (p : X ⟶ V) (j : V ⟶ Y) [IsIntegralHom p] [IsOpenImmersion j]
  [QuasiCompact (p ≫ j)] [QuasiSeparated (p ≫ j)]

omit [IsIntegralHom p] [QuasiCompact (p ≫ j)] [QuasiSeparated (p ≫ j)] in

theorem isPullback_id_comp : IsPullback (𝟙 X) p (p ≫ j) j :=
  (IsOpenImmersion.isPullback p (𝟙 X) j (p ≫ j) (by simp) (by
    ext x
    simp only [Scheme.Hom.comp_preimage, Scheme.Hom.opensRange_of_isIso]
    simp)).flip

omit [IsIntegralHom p] in

theorem toNormalization_eq :
    (p ≫ j).toNormalization = (isPullback_id_comp p j).isoPullback.hom ≫
      (pullback.snd (p ≫ j) j).toNormalization ≫ (p ≫ j).normalizationPullback j ≫
        pullback.fst _ _ := by
  have h := Scheme.Hom.toNormalization_normalizationPullback_fst (p ≫ j) j
  rw [h, ← Category.assoc, IsPullback.isoPullback_hom_fst, Category.id_comp]

/-- The base change of `p ≫ j` along `j` is integral. -/
instance isIntegralHom_pullback_snd : IsIntegralHom (pullback.snd (p ≫ j) j) := by
  have : pullback.snd (p ≫ j) j = (isPullback_id_comp p j).isoPullback.inv ≫ p := by
    rw [Iso.eq_inv_comp, IsPullback.isoPullback_hom_snd]
  rw [this]
  infer_instance

/-- `X` is an open subscheme of the relative normalization of `p ≫ j`. -/
instance isOpenImmersion_toNormalization : IsOpenImmersion (p ≫ j).toNormalization := by
  rw [toNormalization_eq]
  infer_instance

theorem opensRange_toNormalization :
    (p ≫ j).toNormalization.opensRange = (p ≫ j).fromNormalization ⁻¹ᵁ j.opensRange := by
  simp only [toNormalization_eq p j, ← Category.assoc]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]

theorem range_toNormalization :
    Set.range (p ≫ j).toNormalization =
      (p ≫ j).fromNormalization.base ⁻¹' Set.range j := by
  have := congrArg SetLike.coe (opensRange_toNormalization p j)
  simpa using this

end Normalization

section Cancel

theorem smoothOfRelativeDimension_of_comp_etale {X Y Z : Scheme.{u}} (n : ℕ) (f : X ⟶ Y)
    (g : Y ⟶ Z) [SmoothOfRelativeDimension n (f ≫ g)] [Etale g] :
    SmoothOfRelativeDimension n f := by
  have hP := pullback_lift_diagonal_isPullback f g
  have : IsOpenImmersion (pullback.lift (𝟙 X) f (by simp) : X ⟶ pullback (f ≫ g) g) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hP inferInstance
  have : SmoothOfRelativeDimension n (pullback.snd (f ≫ g) g) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback (f ≫ g) g) inferInstance
  have h := smoothOfRelativeDimension_comp (n := 0) (m := n)
    (pullback.lift (𝟙 X) f (by simp) : X ⟶ pullback (f ≫ g) g) (pullback.snd (f ≫ g) g)
  rw [pullback.lift_snd, zero_add] at h
  exact h

end Cancel

end WeilConjectures.TraceFormula.Finiteness



-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Lam.abHomEquiv_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:42.90718+00:00
-- url     : https://prove2.me/submissions/156fb1e9-2072-4927-bafb-5f976e4705ce

import Mathlib
import Definitions.hex_c8.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryLamCx
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Lam.abHomEquiv_naturality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.TraceFormula.Lam

open CategoryTheory CategoryTheory.Limits WeilConjectures.TraceFormula.Model

universe v

section AbCx

variable (K : CochainComplex Ab.{v} ℤ) (n : ℕ) [NeZero n]
  (hK : ∀ (q : ℕ) (x : K.X (q : ℤ)), n • x = 0)

variable {K n hK}

variable (n hK)

end AbCx

section Natural

variable {K K' : CochainComplex Ab.{v} ℤ} (φ : K ⟶ K') (q : ℕ)

variable {n n' : ℕ} [NeZero n] [NeZero n'] {hK : ∀ (q : ℕ) (x : K.X (q : ℤ)), n • x = 0}
  {hK' : ∀ (q : ℕ) (x : K'.X (q : ℤ)), n' • x = 0}

omit [NeZero n] [NeZero n'] in

/-- Naturality of the homology of torsion complexes as concrete complexes -/
theorem _root_.solution (hK0 : IsZero (K.X (-1))) (hK0' : IsZero (K'.X (-1)))
    {σ : ZMod n →+* ZMod n'} (f : ∀ i, (abCx K n hK).X i →ₛₗ[σ] (abCx K' n' hK').X i)
    (hf : Cx.IsChain (abCx K n hK) (abCx K' n' hK') f) (hcoe : ∀ i x, f i x = φ.f (i : ℤ) x)
    (x : K.homology (q : ℤ)) :
    abHomEquiv n' hK' hK0' q (HomologicalComplex.homologyMap φ (q : ℤ) x) =
      Cx.Hmap hf q (abHomEquiv n hK hK0 q x) := by

  have h1 : (K'.homologyIsoSc' ((q : ℤ) - 1) (q : ℤ) ((q + 1 : ℕ) : ℤ) (by simp) (by simp)).hom
      (HomologicalComplex.homologyMap φ (q : ℤ) x) =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' Ab.{v}
        (ComplexShape.up ℤ) ((q : ℤ) - 1) (q : ℤ) ((q + 1 : ℕ) : ℤ)).map φ)
        ((K.homologyIsoSc' ((q : ℤ) - 1) (q : ℤ) ((q + 1 : ℕ) : ℤ) (by simp) (by simp)).hom x) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    congr 1
    simp only [HomologicalComplex.homologyIsoSc', ShortComplex.homologyMapIso_hom,
      HomologicalComplex.homologyMap]
    erw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1

  have h2 : ∀ w, (abSc K' q).abHomologyIso.hom (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' Ab.{v} (ComplexShape.up ℤ) ((q : ℤ) - 1) (q : ℤ)
        ((q + 1 : ℕ) : ℤ)).map φ) w) =
      QuotientAddGroup.map _ _ (kerMap φ q) (range_le_kerMap φ q)
        ((abSc K q).abHomologyIso.hom w) := fun w ↦ by
    rw [(abMapData φ q).homologyMap_eq]
    change ((abSc K q).abLeftHomologyData.homologyIso.hom ≫ (abMapData φ q).φH ≫
      (abSc K' q).abLeftHomologyData.homologyIso.inv ≫
        (abSc K' q).abLeftHomologyData.homologyIso.hom) w = _
    rw [Iso.inv_hom_id, Category.comp_id]
    rfl

  have h3 : ∀ v, abQuotEquiv n' hK' hK0' q (QuotientAddGroup.map _ _ (kerMap φ q)
      (range_le_kerMap φ q) v) = Cx.Hmap hf q (abQuotEquiv n hK hK0 q v) := fun v ↦ by
    induction v using QuotientAddGroup.induction_on with
    | H z =>
      rw [QuotientAddGroup.map_mk, abQuotEquiv_mk, abQuotEquiv_mk, Cx.Hmap_cls]
      congr 1
      exact Subtype.ext (hcoe q z.1).symm
  change abQuotEquiv n' hK' hK0' q ((abSc K' q).abHomologyIso.hom
      ((K'.homologyIsoSc' _ _ _ _ _).hom (HomologicalComplex.homologyMap φ (q : ℤ) x))) =
    Cx.Hmap hf q (abQuotEquiv n hK hK0 q ((abSc K q).abHomologyIso.hom
      ((K.homologyIsoSc' _ _ _ _ _).hom x)))
  rw [h1, h2, h3]

end Natural

end WeilConjectures.TraceFormula.Lam
end

end

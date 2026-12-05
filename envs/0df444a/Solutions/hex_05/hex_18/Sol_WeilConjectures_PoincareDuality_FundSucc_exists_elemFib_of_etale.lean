-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.exists_elemFib_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:25.563245+00:00
-- url     : https://prove2.me/submissions/fd2a574e-6b88-420f-bcae-9c2983649687

import Mathlib
import Definitions.hex_7f.hex_ed.Def_WeilConjectures_PoincareDuality_FundSuccElemFib
import Definitions.hex_4b.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.exists_elemFib_of_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

/-- Elementary fibrations from étale maps to the affine line -/
theorem _root_.solution (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {W : Scheme.{0}} [IsAffine W] [IsReduced W]
    (u : W ⟶ Spec (.of (Polynomial A))) [Etale u] :
    ∃ (D : ElemFibData A) (e : W ⟶ D.X), IsOpenImmersion e ∧
      e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) ∧
      e ≫ D.π = u ≫ P1.ιU A := by
  let φ : W ⟶ P1 A := u ≫ P1.ιU A
  have : IsSeparated u := IsSeparated.of_isAffineHom u
  have : IsSeparated φ := inferInstance
  haveI : QuasiCompact φ := inferInstance
  haveI : LocallyOfFiniteType φ := inferInstance
  haveI : LocallyQuasiFinite φ := inferInstance
  have hfin : IsFinite φ.fromNormalization := TraceFormula.Finiteness.normalizationFiniteHyp k A φ
  let D : ElemFibData A :=
    { X := φ.normalization
      f := φ.fromNormalization ≫ P1.π A
      π := φ.fromNormalization
      isFinite_π := hfin
      fac := rfl }
  have htop : φ.quasiFiniteLocus = ⊤ := φ.quasiFiniteLocus_eq_top
  have hπ : (W.topIso.inv ≫ (W.isoOfEq htop.symm).hom ≫ φ.quasiFiniteLocus.ι ≫ φ.toNormalization) ≫
      D.π = u ≫ P1.ιU A := by
    change _ ≫ φ.fromNormalization = _
    simp only [Category.assoc, Scheme.Hom.toNormalization_fromNormalization,
      Scheme.isoOfEq_hom_ι_assoc, Scheme.toIso_inv_ι_assoc, φ]
  refine ⟨D, W.topIso.inv ≫ (W.isoOfEq htop.symm).hom ≫ φ.quasiFiniteLocus.ι ≫ φ.toNormalization,
    inferInstance, ?_, hπ⟩
  change _ ≫ φ.fromNormalization ≫ P1.π A = _
  rw [← Category.assoc, hπ, Category.assoc, P1.ιU_π]
end FundSucc
end PoincareDuality
end WeilConjectures
end

end

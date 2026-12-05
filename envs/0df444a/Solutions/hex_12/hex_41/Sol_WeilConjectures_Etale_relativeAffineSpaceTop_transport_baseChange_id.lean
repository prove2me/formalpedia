-- Prove2me | solution 1 for WeilConjectures.Etale.relativeAffineSpaceTop_transport_baseChange_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:44.95107+00:00
-- url     : https://prove2.me/submissions/60d80a11-42c1-4ec4-9964-4cc434fe0cf4

import Mathlib
import Theorems.hex_7a.hex_de.Thm_WeilConjectures_Etale_higherShriekConstSourceIso_baseChange
import Theorems.hex_c4.hex_79.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeAffineSpaceTop_transport_baseChange_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (relativeAffineSpaceTop Model higherShriekConstSourceIso)
open WeilConjectures.PoincareDuality (CurveTr.Lseq)

namespace WeilConjectures.Etale

private theorem h_abstract_ii {𝒥 𝒞 : Type*} [Category* 𝒥] [Category* 𝒞] (F : 𝒞 ⥤ 𝒞) {X0 Xe Sx : 𝒥 ⥤ 𝒞}
    (Te : Xe ≅ X0) (T0 : X0 ≅ Sx) (ν : 𝒥)
    (κ : F.obj (Sx.obj ν) ⟶ Sx.obj ν) (b : F.obj (X0.obj ν) ⟶ X0.obj ν) (b' : F.obj (Xe.obj ν) ⟶ Xe.obj ν)
    (h7 : F.map (T0.hom.app ν) ≫ κ = b ≫ T0.hom.app ν)
    (h7s : F.map (Te.hom.app ν) ≫ b = b' ≫ Te.hom.app ν) :
    F.map ((Te ≪≫ T0).hom.app ν) ≫ κ = b' ≫ (Te ≪≫ T0).hom.app ν := by
  rw [Iso.trans_hom, NatTrans.comp_app, F.map_comp, Category.assoc, h7, reassoc_of% h7s]

set_option backward.isDefEq.respectTransparency.types false in

/-- Base change of the transported top trace of affine space along the identity square -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p) {Y'' : Scheme.{0}} (e : Y'' ≅ (Spec (.of (MvPolynomial (Fin d) A))))
    (hK : IsPullback (𝟙 Y'') (e.hom ≫ C.j) (e.hom ≫ C.j) (𝟙 C.P))
    (hQ : IsPullback (𝟙 C.P) C.p C.p (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom))) (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom))).map
        ((higherShriekConstSourceIso ℓ e C.j C.p (2 * d) ≪≫ relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ (e.hom ≫ C.j) C.p (e.hom ≫ C.j) C.p hK hQ (2 * d)).app ν ≫
        (higherShriekConstSourceIso ℓ e C.j C.p (2 * d) ≪≫ relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν := by
  have hv : (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom))) = 𝟙 (Spec (.of (MvPolynomial (Fin d) A))) := by
    have : MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom = RingHom.id _ :=
      RingHom.ext (MvPolynomial.map_id)
    rw [this]
    exact Spec.map_id _
  have hJ7 : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom))) C.j C.j (𝟙 C.P) := by
    rw [hv]; exact IsPullback.id_horiz C.j
  have hE : IsPullback (𝟙 Y'') e.hom e.hom (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (AlgHom.id K A).toRingHom))) := by
    rw [hv]; exact IsPullback.of_vert_isIso ⟨by simp⟩
  have h7 := relativeAffineSpaceTop_baseChange ℓ hℓ (AlgHom.id K A) d C hC C hC hJ7 hQ ν
  have h7s := higherShriekConstSourceIso_baseChange ℓ e e C.j C.j C.p C.p hE hJ7 hQ (2 * d) ν
  exact h_abstract_ii (smallEtalePullback (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom))) (higherShriekConstSourceIso ℓ e C.j C.p (2 * d))
    (relativeAffineSpaceTop ℓ hℓ A d C hC) ν (constIso (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom
    ((higherShriekBaseChangeLevels ℓ C.j C.p C.j C.p hJ7 hQ (2 * d)).app ν)
    ((higherShriekBaseChangeLevels ℓ (e.hom ≫ C.j) C.p (e.hom ≫ C.j) C.p hK hQ (2 * d)).app ν) h7 h7s

end WeilConjectures.Etale
end

end

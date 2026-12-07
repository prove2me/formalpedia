-- Prove2me | solution 1 for WeilConjectures.CurveTrace.mapExtendIso_transport_forward
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:51.276159+00:00
-- url     : https://prove2.me/submissions/4e8ab173-20b2-4fe1-9cc5-19106fdf0f8c

import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.CommSq
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_51.hex_10.Def_WeilConjectures_CurveTrace_PerfectExtendTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.mapExtendIso_transport_forward`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B : Type*} [Category* A] [Category* B]
  [Preadditive A] [Preadditive B] [HasZeroObject A] [HasZeroObject B]
  (V : A ⥤ B) [V.Additive] {K L : CochainComplex A ℕ} {K' L' : CochainComplex B ℕ}
  (eK : K' ≅ (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)
  (eL : L' ≅ (V.mapHomologicalComplex (ComplexShape.up ℕ)).obj L)
  (a : K ⟶ L) (b : K' ⟶ L')
  (h : b ≫ eL.hom = eK.hom ≫ (V.mapHomologicalComplex (ComplexShape.up ℕ)).map a)
  {P Q : CochainComplex B ℤ}
  (iK : P ≅ K'.extend ComplexShape.embeddingUpNat)
  (iL : Q ≅ L'.extend ComplexShape.embeddingUpNat)
  (v : P ⟶ Q)
  (hv : v ≫ iL.hom = iK.hom ≫ extendMap b ComplexShape.embeddingUpNat)
include h hv in
/-- Extension by zero is compatible with transport along isomorphisms -/
theorem _root_.solution :
    v ≫ (iL ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eL ≪≫
      (mapExtendIso V L).symm).hom =
    (iK ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eK ≪≫
      (mapExtendIso V K).symm).hom ≫
        (V.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendMap a ComplexShape.embeddingUpNat) := by
  have s : CommSq b eK.hom eL.hom
      ((V.mapHomologicalComplex (ComplexShape.up ℕ)).map a) := ⟨h⟩
  have hi := mapExtendIso_transport_square V eK.symm eL.symm a b
    (CommSq.vert_inv (g := eK) (h := eL) s).w iK iL v hv
  have sq : CommSq
      ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map (extendMap a ComplexShape.embeddingUpNat))
      (mapExtendIso V K ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eK.symm ≪≫ iK.symm).hom
      (mapExtendIso V L ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eL.symm ≪≫ iL.symm).hom
      v := ⟨hi⟩
  simpa only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] using
      (CommSq.vert_inv
        (g := mapExtendIso V K ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eK.symm ≪≫ iK.symm)
        (h := mapExtendIso V L ≪≫ (ComplexShape.embeddingUpNat.extendFunctor B).mapIso eL.symm ≪≫ iL.symm) sq).w
end WeilConjectures.CurveTrace
end

end

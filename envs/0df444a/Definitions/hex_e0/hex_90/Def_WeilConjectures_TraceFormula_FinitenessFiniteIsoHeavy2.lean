-- Prove2me | Definitions.hex_e0.hex_90.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:08.614936+00:00
-- url     : https://prove2.me/theorems/e09053c1-42db-5bd9-a2a9-3f0c51ea394d
-- title:
--   Pushforward along isomorphisms and base change to a tensor product
-- statement:
--   - `pushforwardIsoPullbackInv`, `pushforwardCompIsoIso`: pushforward along an isomorphism is pullback along its inverse; it preserves finite local constancy.
--   - `pullbackPushforwardSpecTensor`: for $R\to B$ finite, $g^*f_*G\cong f'_*g'^*G$ for the square of spectra of $R\to S$, $R\to B$, $S\otimes_RB$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_64.hex_f2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along isomorphisms and base change to a tensor product -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open scoped TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- Pushforward along `e.hom` is pullback along `e.inv`. -/
def pushforwardIsoPullbackInv {Y Y' : Scheme.{u}} (e : Y ≅ Y') (G : SmallEtaleAbelianSheaf Y) :
    (smallEtalePushforward e.hom).obj G ≅ (smallEtalePullback e.inv).obj G := by
  have h : IsPullback e.inv (𝟙 Y') e.hom (𝟙 Y') :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  exact ((smallEtalePullbackId Y').app _).symm ≪≫ (bcIso h).app G ≪≫
    (smallEtalePushforwardId Y').app _

/-- Pushforward along `e.hom ≫ π'` as pushforward along `π'` of a pullback along `e.inv`. -/
def pushforwardCompIsoIso {Y Y' X : Scheme.{u}} (e : Y ≅ Y') (π' : Y' ⟶ X)
    (G : SmallEtaleAbelianSheaf Y) :
    (smallEtalePushforward (e.hom ≫ π')).obj G ≅
      (smallEtalePushforward π').obj ((smallEtalePullback e.inv).obj G) :=
  ((smallEtalePushforwardComp e.hom π').app G).symm ≪≫
    (smallEtalePushforward π').mapIso (pushforwardIsoPullbackInv e G)

theorem isFiniteLocallyConstant_pushforward_isIso {Y Y' : Scheme.{u}} (f : Y ⟶ Y') [IsIso f]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant ((smallEtalePushforward f).obj G) :=
  (isFiniteLocallyConstant_iso (pushforwardIsoPullbackInv (asIso f) G)).mpr
    (isFiniteLocallyConstant_pullback _ hG)

section Tensor

variable (R S B : Type u) [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]

/-- Base change of a finite pushforward along `Spec S ⟶ Spec R` via `S ⊗[R] B`. -/
def pullbackPushforwardSpecTensor [Module.Finite R B] (G : SmallEtaleAbelianSheaf
    (Spec (.of B))) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
        ((smallEtalePushforward (Spec.map (CommRingCat.ofHom (algebraMap R B)))).obj G) ≅
      (smallEtalePushforward (Spec.map (CommRingCat.ofHom (S := S ⊗[R] B)
          Algebra.TensorProduct.includeLeftRingHom))).obj
        ((smallEtalePullback (Spec.map (CommRingCat.ofHom (S := S ⊗[R] B)
          (Algebra.TensorProduct.includeRight.toRingHom)))).obj G) :=
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  (bcIso (isPullback_SpecTensor R S B)).app G

end Tensor

end WeilConjectures.TraceFormula.Finiteness



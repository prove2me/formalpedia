-- Prove2me | Definitions.hex_5d.hex_f7.Def_WeilConjectures_Etale_P1Vanish
-- name    : WeilConjectures_Etale_P1Vanish
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:51.601009+00:00
-- url     : https://prove2.me/theorems/5df7f253-a6d4-50b4-bdf1-a21644cddf20
-- title:
--   The standard affine cover of the closed fibre of $\mathbb P^1$
-- statement:
--   For a ring $A$ and an ideal $I$: `closedImm A I` $:\mathbb P^1_{A/I}\to\mathbb P^1_A$; `U₀`, `V₀` the two standard affine charts of $\mathbb P^1_{A/I}$ as étale objects (monomorphisms, instances), covering it; `W₀` their intersection, identified with $\operatorname{Spec}(A/I)[T,T^{-1}]$ (`isoW₀`), compatibly with the Laurent map $A[T,T^{-1}]\to(A/I)[T,T^{-1}]$. Vanishing of cohomology transfers along composites of pullbacks.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dd.hex_12.Def_WeilConjectures_Etale_MayerVietorisEtaleComplement
import Definitions.hex_a1.hex_c2.Def_WeilConjectures_Etale_P1VanishChart
import Definitions.hex_f2.hex_7e.Def_WeilConjectures_Etale_P1VanishRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The standard affine cover of the closed fibre of $\mathbb P^1$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.Etale.P1Vanish

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open ProjLine Henselization

lemma vanish_of_vanish_comp {T T' T'' : Scheme.{u}} (a : T ⟶ T') (b : T' ⟶ T'')
    {G : SmallEtaleAbelianSheaf T''} (h : Vanish T ((smallEtalePullback (a ≫ b)).obj G)) :
    Vanish T ((smallEtalePullback a).obj ((smallEtalePullback b).obj G)) :=
  vanish_of_iso ((smallEtalePullbackComp a b).app G) h

variable (A : Type u) [CommRing A] (I : Ideal A)

/-- The closed immersion of the projective line over `A/I` into that over `A`. -/
abbrev closedImm : P1 (A ⧸ I) ⟶ P1 A := P1.bcMap A (A ⧸ I)

/-- The first standard affine chart of the projective line over `A/I`, as an étale object. -/
abbrev U₀ : (P1 (A ⧸ I)).Etale := Scheme.Etale.mk (P1.ιU (A ⧸ I))

/-- The second standard affine chart of the projective line over `A/I`, as an étale object. -/
abbrev V₀ : (P1 (A ⧸ I)).Etale := Scheme.Etale.mk (P1.ιV (A ⧸ I))

/-- The intersection of the two standard charts. -/
abbrev W₀ : (P1 (A ⧸ I)).Etale := etaleInter (U₀ A I) (V₀ A I)

/-- The first chart is a monomorphism. Registered as an instance. -/
instance instMonoSchemeHomDiscretePUnitU0 : Mono (U₀ A I).hom := inferInstanceAs (Mono (P1.ιU (A ⧸ I)))

/-- The second chart is a monomorphism. Registered as an instance. -/
instance instMonoSchemeHomDiscretePUnitV0 : Mono (V₀ A I).hom := inferInstanceAs (Mono (P1.ιV (A ⧸ I)))

lemma range_U₀_union_V₀ : Set.range (U₀ A I).hom ∪ Set.range (V₀ A I).hom = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ P1.mem_range (A ⧸ I) x

lemma isPullback_W₀ :
    IsPullback (pullback.fst (toTermObj (U₀ A I)) (toTermObj (V₀ A I))).left
      (pullback.snd (toTermObj (U₀ A I)) (toTermObj (V₀ A I))).left
      (P1.ιU (A ⧸ I)) (P1.ιV (A ⧸ I)) :=
  (etaleInter_isPullback (U₀ A I) (V₀ A I)).map
    (Scheme.Etale.forget (P1 (A ⧸ I)) ⋙ Over.forget (P1 (A ⧸ I)))

/-- The intersection of the charts is the spectrum of the Laurent polynomial ring. -/
def isoW₀ : (W₀ A I).left ≅ Spec (CommRingCat.of (LaurentRing (A ⧸ I))) :=
  (isPullback_W₀ A I).isoIsPullback _ _ (P1.isPullback_inter (A ⧸ I))

lemma isoW₀_hom_fst :
    (isoW₀ A I).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (A ⧸ I))
      (LaurentRing (A ⧸ I)))) = (pullback.fst (toTermObj (U₀ A I)) (toTermObj (V₀ A I))).left :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

lemma isoW₀_hom_comp :
    (isoW₀ A I).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial (A ⧸ I))
      (LaurentRing (A ⧸ I)))) ≫ P1.ιU (A ⧸ I) = (W₀ A I).hom := by
  rw [← Category.assoc, isoW₀_hom_fst]
  exact MorphismProperty.Over.w (pullback.fst (toTermObj (U₀ A I)) (toTermObj (V₀ A I)))

lemma laurent_square :
    CommRingCat.ofHom (algebraMap (Polynomial A) (LaurentRing A)) ≫
        CommRingCat.ofHom (laurentMap A (A ⧸ I)) =
      CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap A (A ⧸ I))) ≫
        CommRingCat.ofHom (algebraMap (Polynomial (A ⧸ I)) (LaurentRing (A ⧸ I))) := by
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  exact RingHom.ext (laurentMap_algebraMap A (A ⧸ I))

variable {A I} {J : SmallEtaleAbelianSheaf (P1 A)} {n : ℕ} (hn : 0 < n) (hJn : n • 𝟙 J = 0)
  (hJ : Acyclic J)

include hn hJn hJ

omit hn hJn hJ

end WeilConjectures.Etale.P1Vanish



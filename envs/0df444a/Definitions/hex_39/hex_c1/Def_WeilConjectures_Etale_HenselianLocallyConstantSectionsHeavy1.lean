-- Prove2me | Definitions.hex_39.hex_c1.Def_WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy1
-- name    : WeilConjectures_Etale_HenselianLocallyConstantSectionsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:10.791234+00:00
-- url     : https://prove2.me/theorems/39c10599-6c98-534e-80c2-3488f24fe71f
-- title:
--   Locally constant functions on a finite algebra over a henselian pair and on its reduction
-- statement:
--   Let $(A,I)$ be a henselian pair and $B$ a finite $A$-algebra. Pullback of locally constant functions along $\operatorname{Spec}B/IB\to\operatorname{Spec}B$ is bijective (`bijective_lcComap_specQuot`), and so is pullback along $\operatorname{Spec}B\times_{\operatorname{Spec}A}\operatorname{Spec}A/I\to\operatorname{Spec}B$ (`bijective_lcComap_pullback_fst`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9c.hex_fc.Def_WeilConjectures_Etale_HenselianLocConstHeavy
import Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally constant functions on a finite algebra over a henselian pair and on its reduction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section LC

variable (M : Type v)

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A)

theorem bijective_lcComap_specQuot [HenselianRing A I] [Module.Finite A B] :
    Function.Bijective (lcComap M
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A B)))))) :=
  bijective_locallyConstant_comap_of_finite I M

theorem bijective_lcComap_pullback_fst [HenselianRing A I] [Module.Finite A B] :
    Function.Bijective (lcComap M (pullback.fst (specAlg A B) (specMk I))) := by
  have h1 : pullback.fst (specAlg A B) (specMk I) =
      (pullbackSpecIso A B (A ⧸ I)).hom ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
    (pullbackSpecIso_hom_fst A B (A ⧸ I)).symm
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  let φ : B ⧸ (I.map (algebraMap A B)) →+* TensorProduct A B (A ⧸ I) := e.toRingEquiv.toRingHom
  have h2 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B)
      (B := A ⧸ I)) = CommRingCat.ofHom (Ideal.Quotient.mk (I.map (algebraMap A B))) ≫
        CommRingCat.ofHom φ := by
    ext b
    rfl
  rw [h1, h2, Spec.map_comp]
  have : IsIso (CommRingCat.ofHom φ) :=
    show IsIso (RingEquiv.toCommRingCatIso e.toRingEquiv).hom from inferInstance
  exact bijective_lcComap_comp M (bijective_lcComap_of_isIso M _)
    (bijective_lcComap_comp M (bijective_lcComap_of_isIso M _) (bijective_lcComap_specQuot M I))

end LC

end WeilConjectures.Etale.HenselPair



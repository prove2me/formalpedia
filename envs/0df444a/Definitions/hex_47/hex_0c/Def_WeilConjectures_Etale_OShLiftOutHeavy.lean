-- Prove2me | Definitions.hex_47.hex_0c.Def_WeilConjectures_Etale_OShLiftOutHeavy
-- name    : WeilConjectures_Etale_OShLiftOutHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:15.32816+00:00
-- url     : https://prove2.me/theorems/470ca1b2-3866-5360-921a-d9203df563f8
-- title:
--   The strict henselization maps to any henselian pair with the same residue data
-- statement:
--   In the setting of the light bundle, `stageLiftSh s … V` is the unique ring map $\Gamma(V,\mathcal O)\to C$ over $R$ lifting evaluation at $s$ through $\varepsilon$ (henselian lifting along the étale map $R\to\Gamma(V,\mathcal O)$; uniqueness `eq_stageLiftSh`). These maps form a cocone (`liftCoconeSh`) and induce `liftOutSh`: $\mathcal O^{sh}_s\to C$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy
import Definitions.hex_5c.hex_17.Def_WeilConjectures_Etale_OShLiftOut

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The strict henselization maps to any henselian pair with the same residue data -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.Etale

open WeilConjectures.Etale.Henselization

section LiftOutSh

variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R))

variable {C : Type} [CommRing C] [Algebra R C] (J : Ideal C) [HenselianRing C J]
  (ε : C ⧸ J →+* Ω) (hε : Function.Injective ε)
  (hcomp : ∀ r : R, ε (Ideal.Quotient.mk J (algebraMap R C r)) = ptR s r)
  (hrange : ∀ (V : ANbhd s) (b : Γ(V.1.1.left, ⊤)), (evalAt s V.1).hom b ∈ ε.range)

/-- The lift to `C` of evaluation at the point on an affine étale neighbourhood. -/
def stageLiftSh (V : ANbhd s) : Γ(V.1.1.left, ⊤) →+* C :=
  letI := (stageAlg s V.1).toAlgebra
  haveI : IsAffine V.1.1.left := V.2
  haveI : Algebra.Etale R Γ(V.1.1.left, ⊤) :=
    RingHom.etale_algebraMap.mp (stageAlg_etale s V.1)
  ((etaleHomEquivQuot J).symm (stageSecShAlg s J ε hε hcomp hrange V)).toRingHom

lemma stageLiftSh_comp (V : ANbhd s) :
    (stageLiftSh s J ε hε hcomp hrange V).comp (stageAlg s V.1) = algebraMap R C := by
  letI := (stageAlg s V.1).toAlgebra
  haveI : IsAffine V.1.1.left := V.2
  haveI : Algebra.Etale R Γ(V.1.1.left, ⊤) :=
    RingHom.etale_algebraMap.mp (stageAlg_etale s V.1)
  exact RingHom.ext fun r ↦
    AlgHom.commutes ((etaleHomEquivQuot J).symm (stageSecShAlg s J ε hε hcomp hrange V)) r

lemma ε_mk_stageLiftSh (V : ANbhd s) (b : Γ(V.1.1.left, ⊤)) :
    ε (Ideal.Quotient.mk J (stageLiftSh s J ε hε hcomp hrange V b)) = (evalAt s V.1).hom b := by
  letI := (stageAlg s V.1).toAlgebra
  haveI : IsAffine V.1.1.left := V.2
  haveI : Algebra.Etale R Γ(V.1.1.left, ⊤) :=
    RingHom.etale_algebraMap.mp (stageAlg_etale s V.1)
  rw [← ε_stageSecSh s J ε hε hrange V b]
  congr 1
  change Ideal.Quotient.mk J (((etaleHomEquivQuot J).symm _) b) = _
  rw [← etaleHomEquivQuot_apply J, Equiv.apply_symm_apply]
  rfl

lemma eq_stageLiftSh (V : ANbhd s) (f : Γ(V.1.1.left, ⊤) →+* C)
    (hf : f.comp (stageAlg s V.1) = algebraMap R C)
    (hfε : ∀ b, ε (Ideal.Quotient.mk J (f b)) = (evalAt s V.1).hom b) :
    f = stageLiftSh s J ε hε hcomp hrange V := by
  letI := (stageAlg s V.1).toAlgebra
  haveI : IsAffine V.1.1.left := V.2
  haveI : Algebra.Etale R Γ(V.1.1.left, ⊤) :=
    RingHom.etale_algebraMap.mp (stageAlg_etale s V.1)
  let fa : Γ(V.1.1.left, ⊤) →ₐ[R] C := { f with commutes' := fun r ↦ RingHom.congr_fun hf r }
  let ga : Γ(V.1.1.left, ⊤) →ₐ[R] C :=
    { stageLiftSh s J ε hε hcomp hrange V with
      commutes' := fun r ↦ RingHom.congr_fun (stageLiftSh_comp s J ε hε hcomp hrange V) r }
  have : fa = ga := by
    apply (etaleHomEquivQuot J).injective
    ext b
    rw [etaleHomEquivQuot_apply, etaleHomEquivQuot_apply]
    apply hε
    change ε (Ideal.Quotient.mk J (f b)) = ε (Ideal.Quotient.mk J (stageLiftSh s J ε hε hcomp hrange V b))
    rw [hfε, ε_mk_stageLiftSh]
  exact RingHom.ext fun b ↦ DFunLike.congr_fun this b

/-- The cocone of stage lifts over the diagram of affine neighbourhoods. -/
def liftCoconeSh : Cocone ((nbhdDiagram s).op ⋙ Scheme.Γ) where
  pt := CommRingCat.of C
  ι :=
    { app V := CommRingCat.ofHom (stageLiftSh s J ε hε hcomp hrange V.unop)
      naturality V W a := by
        ext b
        change stageLiftSh s J ε hε hcomp hrange W.unop (a.unop.hom.1.left.appTop b) =
          stageLiftSh s J ε hε hcomp hrange V.unop b
        have hw : a.unop.hom.1.left ≫ V.unop.1.1.hom = W.unop.1.1.hom :=
          MorphismProperty.Over.w a.unop.hom.1
        have := eq_stageLiftSh s J ε hε hcomp hrange V.unop
          ((stageLiftSh s J ε hε hcomp hrange W.unop).comp a.unop.hom.1.left.appTop.hom)
          (by
            refine RingHom.ext fun r ↦ ?_
            change stageLiftSh s J ε hε hcomp hrange W.unop
              ((((Scheme.ΓSpecIso (.of R)).inv ≫ V.unop.1.1.hom.appTop) ≫
                a.unop.hom.1.left.appTop).hom r) = _
            rw [Category.assoc, ← Scheme.Hom.comp_appTop, hw]
            exact RingHom.congr_fun (stageLiftSh_comp s J ε hε hcomp hrange W.unop) r)
          (fun b ↦ by
            rw [RingHom.comp_apply, ε_mk_stageLiftSh]
            exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b)
              (evalAt_naturality s a.unop.hom))
        exact (DFunLike.congr_fun this b) }

/-- The ring map from the strict henselization to `C` induced by the stage lifts. -/
def liftOutSh : OSh s →+* C :=
  ((isColimitA s).desc (liftCoconeSh s J ε hε hcomp hrange)).hom

end LiftOutSh

section Uniq

variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R)) {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end Uniq

end WeilConjectures.Etale



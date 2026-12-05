-- Prove2me | Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy
-- name    : WeilConjectures_Etale_PairHenselizationLiftOutHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:19.246773+00:00
-- url     : https://prove2.me/theorems/710ccb5e-fcbf-5181-b762-992c95d2a197
-- title:
--   The universal property of the henselization of a pair
-- statement:
--   For a henselian pair $(C,J)$ over $R$ and étale $R\to B$, $R$-algebra maps $B\to C$ correspond to $R$-algebra maps $B\to C/J$ (`etaleHomEquivQuot`). Hence each stage of the henselization of $(R,I)$ lifts uniquely to $C$ (`stageLift`), these lifts form a cocone (`liftCocone`), and they induce `liftOut`: $R^h\to C$ for $IC\subseteq J$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02): henselization of a pair as a filtered colimit of étale algebras, p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_17.hex_f1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_EquivalenceHeavy2
import Definitions.hex_27.hex_6d.Def_WeilConjectures_Etale_PairHenselizationLiftOut

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The universal property of the henselization of a pair -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

/-- Maps from an étale algebra to a henselian pair correspond to maps to its reduction. -/
def etaleHomEquivQuot {B : Type} [CommRing B] [Algebra R B] [Algebra.Etale R B] :
    (B →ₐ[R] C) ≃ (B →ₐ[R] C ⧸ J) :=
  (AlgHom.liftEquiv R C B C).trans
    ((henselianEtaleHomEquiv J (B := C ⊗[R] B)).trans (AlgHom.liftEquiv R C B (C ⧸ J)).symm)

lemma etaleHomEquivQuot_apply {B : Type} [CommRing B] [Algebra R B] [Algebra.Etale R B]
    (φ : B →ₐ[R] C) (b : B) : etaleHomEquivQuot J φ b = Ideal.Quotient.mk J (φ b) := by
  simp [etaleHomEquivQuot, henselianEtaleHomEquiv]

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

/-- The lift to `C` of the section of a henselization stage. -/
def stageLift (j : PairNbhd I) : (pairAlg I).obj j →ₐ[R] C :=
  (etaleHomEquivQuot J).symm ((quotMapRC I J hIJ).comp (stageSec I j))

lemma mk_stageLift (j : PairNbhd I) (b : (pairAlg I).obj j) :
    Ideal.Quotient.mk J (stageLift I J hIJ j b) = quotMapRC I J hIJ (stageSec I j b) := by
  rw [← etaleHomEquivQuot_apply J, stageLift, Equiv.apply_symm_apply]
  rfl

lemma stageLift_map {j k : PairNbhd I} (a : j ⟶ k) :
    (stageLift I J hIJ k).comp ((pairAlg I).map a).hom = stageLift I J hIJ j := by
  apply (etaleHomEquivQuot J).injective
  ext b
  rw [etaleHomEquivQuot_apply, etaleHomEquivQuot_apply, AlgHom.comp_apply, mk_stageLift,
    mk_stageLift, stageSec_map]

/-- The cocone of stage lifts over the henselization diagram. -/
def liftCocone : Cocone (pairRing I) where
  pt := CommRingCat.of C
  ι :=
    { app j := CommRingCat.ofHom (stageLift I J hIJ j).toRingHom
      naturality j k a := by
        ext b
        change stageLift I J hIJ k (((pairAlg I).map a).hom b) = stageLift I J hIJ j b
        exact DFunLike.congr_fun (stageLift_map I J hIJ a) b }

/-- The ring map from the henselization of `(R, I)` to a henselian pair over it. -/
def liftOut : pairHenselization I →+* C :=
  ((isColimitPairRingCocone I).desc (liftCocone I J hIJ)).hom

end LiftOut

end WeilConjectures.Etale.Henselization



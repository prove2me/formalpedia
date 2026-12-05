-- Prove2me | Definitions.hex_27.hex_6d.Def_WeilConjectures_Etale_PairHenselizationLiftOut
-- name    : WeilConjectures_Etale_PairHenselizationLiftOut
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:37.8526+00:00
-- url     : https://prove2.me/theorems/276d6b7c-d8b7-5113-842e-fe67cb12ba04
-- title:
--   Sections of the henselization stages over $R/I$
-- statement:
--   For a ring $R$, an ideal $I$ and a henselian pair $(C,J)$ over $R$ with $IC\subseteq J$: `quotMapRC I J` is the $R$-algebra map $R/I\to C/J$; `stageSec I j` the $R$-algebra map from a stage of the henselization of $(R,I)$ to $R/I$, equal to the counit after the colimit inclusion and compatible with transition maps. The forgetful functor from rings preserves the filtered colimit of the stages (instance).
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02): henselization of a pair as a filtered colimit of étale algebras, p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_99.hex_20.Def_FiniteFields_Etale_HenselianEtaleEquivalence_Equivalence
import Definitions.hex_1c.hex_20.Def_WeilConjectures_Etale_HenselNoethPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of the henselization stages over $R/I$ -/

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

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

/-- The `R`-algebra map `R/I → C/J`. -/
def quotMapRC : R ⧸ I →ₐ[R] C ⧸ J :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R J).comp (Algebra.ofId R C)) fun a ha ↦ by
    change Ideal.Quotient.mk J (algebraMap R C a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ (Ideal.mem_map_of_mem _ ha))

/-- The map from a stage of the henselization of a pair to `R/I`. -/
def stageSec (j : PairNbhd I) : (pairAlg I).obj j →ₐ[R] R ⧸ I :=
  { algebraicHenselizationDiagramToTarget (henselizationQuotientMap I) j with
    commutes' := fun r ↦
      RingHom.congr_fun (algebraicHenselizationDiagramToTarget_comp_algebraMap
        (henselizationQuotientMap I) j) r }

lemma stageSec_eq_counit (j : PairNbhd I) (b : (pairAlg I).obj j) :
    stageSec I j b = algebraicHenselizationCounit (henselizationQuotientMap I)
      ((colimit.ι (pairAlg I) j).hom b) :=
  (RingHom.congr_fun (algebraicHenselizationCounit_comp_ι (henselizationQuotientMap I) j) b).symm

lemma ι_map_apply {j k : PairNbhd I} (a : j ⟶ k) (b : (pairAlg I).obj j) :
    (colimit.ι (pairAlg I) k).hom (((pairAlg I).map a).hom b) = (colimit.ι (pairAlg I) j).hom b := by
  have h := congrArg (fun q ↦ (CommAlgCat.Hom.hom q) b) (colimit.w (pairAlg I) a)
  simpa using h

lemma stageSec_map {j k : PairNbhd I} (a : j ⟶ k) (b : (pairAlg I).obj j) :
    stageSec I k (((pairAlg I).map a).hom b) = stageSec I j b := by
  rw [stageSec_eq_counit, stageSec_eq_counit, ι_map_apply]

instance (priority := high) preservesColimitsOfShape_forget_pairNbhd :
    PreservesColimitsOfShape (PairNbhd I) (forget CommRingCat.{0}) :=
  PreservesFilteredColimitsOfSize.preserves_filtered_colimits _

end LiftOut

end WeilConjectures.Etale.Henselization



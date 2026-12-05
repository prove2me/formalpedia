-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.finitePoint_bijective_res_fieldExtension
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:56:03.566217+00:00
-- url     : https://prove2.me/submissions/cd043b04-e619-4e41-8eaf-93018c987c39

import Mathlib
import Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.finitePoint_bijective_res_fieldExtension`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Cohomology is invariant under algebraic extension of a separably closed field -/
theorem _root_.solution
    (κ κ' : Type) [Field κ] [Field κ'] [IsSepClosed κ]
    [Algebra κ κ'] [Algebra.IsAlgebraic κ κ']
    {Z Z' : Scheme.{0}} {p : Z ⟶ Spec (.of κ)}
    {p' : Z' ⟶ Spec (.of κ')} {v : Z' ⟶ Z}
    (h : IsPullback v p' p (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))))
    (F : SmallEtaleAbelianSheaf Z) (q : ℕ) :
    Function.Bijective (GabberAffine.res v F q) := by
  have hI : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) :=
    IsIntegralHom.SpecMap_iff.2 fun x ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := κ) (x : κ')).isIntegral
  have hU : UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) := by
    refine ((tfae_universallyInjective _).out 0 1).2 ?_
    intro K _ a b hab
    dsimp only at hab
    rw [← Spec.map_preimage a, ← Spec.map_preimage b, ← Spec.map_comp, ← Spec.map_comp] at hab
    rw [← Spec.map_preimage a, ← Spec.map_preimage b]
    congr 1
    have hf : (Spec.preimage a).hom.comp (algebraMap κ κ') =
        (Spec.preimage b).hom.comp (algebraMap κ κ') :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hab)
    exact CommRingCat.hom_ext (IsPurelyInseparable.injective_comp_algebraMap κ κ' K hf)
  have hS : Surjective (Spec.map (CommRingCat.ofHom (algebraMap κ κ'))) :=
    ⟨fun _ ↦ ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩⟩
  have : IsIntegralHom v := MorphismProperty.of_isPullback (P := @IsIntegralHom) h.flip hI
  have : UniversallyInjective v :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) h.flip hU
  have : Surjective v := MorphismProperty.of_isPullback (P := @Surjective) h.flip hS
  exact HigherDirectImage.Res.bijective_res_of_universalHomeo _ F q

end WeilConjectures.TraceFormula.Glue
end

end

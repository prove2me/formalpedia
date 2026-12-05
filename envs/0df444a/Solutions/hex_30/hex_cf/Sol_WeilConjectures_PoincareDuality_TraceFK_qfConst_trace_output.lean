-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_trace_output
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:16.917979+00:00
-- url     : https://prove2.me/submissions/8d84c63f-266c-42e6-9d2e-fb0086c65d57

import Mathlib
import Theorems.hex_4e.hex_f9.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_raw_postcomp
import Theorems.hex_5b.hex_21.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_transport_output
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_trace_output`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
namespace WeilConjectures.PoincareDuality.TraceFK
local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency false

section
variable {U P Y U' P' Y' : Scheme.{0}}
variable (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
variable [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
variable {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
variable (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
variable [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
variable [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
variable (A : Ab.{1})

set_option backward.isDefEq.respectTransparency.types false in

/-- Base change of the trace of a finite model, with the output coefficient -/
theorem _root_.solution :
    (PB v).map ((qfTrace (openFiniteModel j p)).app (const Y A)) ≫ (constIso v A).hom =
      higherDirectImageBaseChange hP 0 ((PB (j ≫ p) ⋙ shriek j).obj (const Y A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj (const Y A)) ≫
            (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
              (hJ.paste_vert hP).w.symm).hom.app (const Y A))) ≫
        (higherDirectImage p' 0).map
          ((shriek j').map ((PB (j' ≫ p')).map (constIso v A).hom)) ≫
        (qfTrace (openFiniteModel j' p')).app (const Y' A) := by
  have ht := qfConst_transport_output j' p' v A
    (higherDirectImageBaseChange hP 0 ((PB (j ≫ p) ⋙ shriek j).obj (const Y A)) ≫
      (higherDirectImage p' 0).map
        ((shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj (const Y A)) ≫
          (shriek j').map ((sqPullIso (j ≫ p) v (j' ≫ p') u
            (hJ.paste_vert hP).w.symm).hom.app (const Y A))))
  exact (qfConst_raw_postcomp j p j' p' hJ hP A).trans (by
    simpa only [Category.assoc] using ht)

end
end WeilConjectures.PoincareDuality.TraceFK
end

end

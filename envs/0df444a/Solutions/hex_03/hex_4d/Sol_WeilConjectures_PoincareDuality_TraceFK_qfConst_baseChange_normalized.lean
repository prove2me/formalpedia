-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_baseChange_normalized
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:33.497496+00:00
-- url     : https://prove2.me/submissions/bef5521a-2551-44ad-a78b-92e8e3707aa7

import Mathlib
import Theorems.hex_28.hex_ca.Thm_WeilConjectures_PoincareDuality_TraceFK_bcNat_zero_app_eq
import Theorems.hex_6c.hex_12.Thm_WeilConjectures_PoincareDuality_TraceFK_normalized_baseChange_of_eq
import Theorems.hex_f8.hex_d5.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_input_paste
import Theorems.hex_30.hex_cf.Thm_WeilConjectures_PoincareDuality_TraceFK_qfConst_trace_output
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_baseChange_normalized`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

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
/-- Normalized base change of the constant trace of a finite model -/
theorem _root_.solution :
    (PB v).map ((higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv) ≫
      (qfTrace (openFiniteModel j p)).app (const Y A)) ≫ (constIso v A).hom =
      higherDirectImageBaseChange hP 0 ((shriek j).obj (const U A)) ≫
        (higherDirectImage p' 0).map
          ((shriekCartesianIso j i u j' hJ).hom.app (const U A) ≫
            (shriek j').map (constIso u A).hom) ≫
        (higherDirectImage p' 0).map ((shriek j').map (constIso (j' ≫ p') A).inv) ≫
        (qfTrace (openFiniteModel j' p')).app (const Y' A) :=
  normalized_baseChange_of_eq (PB v)
    ((higherDirectImage p 0).map ((shriek j).map (constIso (j ≫ p) A).inv))
    ((qfTrace (openFiniteModel j p)).app (const Y A)) (constIso v A).hom
    _ _ _ _ _ _ _ _ _
    (qfConst_trace_output j p j' p' hJ hP A) (qfConst_input_paste j p j' p' hJ hP A)
    (bcNat_zero_app_eq p p' hP _) (bcNat_zero_app_eq p p' hP _)

end
end WeilConjectures.PoincareDuality.TraceFK
end

end

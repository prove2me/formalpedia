-- Prove2me | solution 1 for WeilConjectures.Etale.stage_aug_natural
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:03.963998+00:00
-- url     : https://prove2.me/submissions/4bfdbe5e-f173-4675-b8ce-a28a82437688

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stage_aug_natural`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ShStalk
open WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.Etale

/-- Naturality of the étale augmentation in the constant coefficient -/
theorem _root_.solution {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
    {A L : Ab.{1}} (u : A ⟶ L) :
    etaleAug j A ≫ (Const X).map u =
      (shriek j).map ((Const U).map u) ≫ etaleAug j L := by
  let I := Functor.isoWhiskerLeft (Const X) (restrIsoPullback j) ≪≫ smallEtalePullbackConstantIso j
  have hI : (Const U).map u ≫ I.inv.app L =
      I.inv.app A ≫ (restr j).map ((Const X).map u) := I.inv.naturality u
  have hC : (shriek j).map ((restr j).map ((Const X).map u)) ≫
      (shriekAdj j).counit.app (const X L) =
    (shriekAdj j).counit.app (const X A) ≫ (Const X).map u :=
    (shriekAdj j).counit.naturality ((Const X).map u)
  change ((shriek j).map (I.inv.app A) ≫ (shriekAdj j).counit.app (const X A)) ≫
      (Const X).map u =
    (shriek j).map ((Const U).map u) ≫
      (shriek j).map (I.inv.app L) ≫ (shriekAdj j).counit.app (const X L)
  rw [Category.assoc, ← hC, ← Functor.map_comp_assoc, ← hI, Functor.map_comp_assoc]

end WeilConjectures.Etale
end

end

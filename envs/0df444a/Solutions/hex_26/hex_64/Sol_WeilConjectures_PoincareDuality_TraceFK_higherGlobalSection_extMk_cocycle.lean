-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_extMk_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:16.771397+00:00
-- url     : https://prove2.me/submissions/18ea55b7-a99f-4c7f-9134-c78c3a59e72c

import Mathlib
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap
import Theorems.hex_0a.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_higherDirectImageIsoHomology_toHigher_fac

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_extMk_cocycle`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Global classes in higher direct images on cocycles -/
theorem _root_.solution
    {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) (n : ℕ)
    (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    let eT := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let e := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
      ((bcTopIsTerminal f).uniqueUpToIso (termIsTerminal P))
    let c' := e.hom ≫ eT.hom ≫ c
    let hc' : c' ≫ R.cocomplex.d (n + 1) (n + 2) = 0 := by
      simp only [c', Category.assoc, hc, comp_zero]
    (higherDirectImageIsoHomology f R n).hom.hom.app (op (topEtale S))
      (higherGlobalSection f (n + 1)
        (extPrecompIso eT F (n + 1) (R.extMk c (n + 2) rfl hc))) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R n c' hc' := by
  intro eT e c' hc'
  let z := R.extMk c (n + 2) rfl hc
  let y := extPrecompIso e F (n + 1) (extPrecompIso eT F (n + 1) z)
  have hy : y = R.extMk c' (n + 2) rfl hc' := by
    change (Ext.mk₀ e.hom).comp
      ((Ext.mk₀ eT.hom).comp (R.extMk c (n + 2) rfl hc) (zero_add (n + 1)))
      (zero_add (n + 1)) = R.extMk c' (n + 2) rfl hc'
    rw [InjectiveResolution.mk₀_comp_extMk, InjectiveResolution.mk₀_comp_extMk]
  calc
    _ = (relHToHomology (smallEtaleSiteTopology S)
        (smallEtaleBaseChange f) R n).app (op (topEtale S)) y := by
      change (higherDirectImageIsoHomology f R n).hom.hom.app (op (topEtale S))
        ((toHigherDirectImage f (n + 1) F).app (op (topEtale S)) y) = _
      erw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        higherDirectImageIsoHomology_toHigher_fac f R n] <;> rfl
    _ = extToHomology (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R n
        (topEtale S) y :=
      relHToHomology_app_apply (smallEtaleSiteTopology S) (smallEtaleBaseChange f)
        R n (op (topEtale S)) y
    _ = _ := by
      rw [hy]
      exact extToHomology_extMk (smallEtaleSiteTopology S) (smallEtaleBaseChange f)
        R n c' hc'

end WeilConjectures.PoincareDuality.TraceFK
end

end

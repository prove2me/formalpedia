-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_entry
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:50:20.436587+00:00
-- url     : https://prove2.me/submissions/a8f49e58-88b1-4bb5-baa2-5a2e0379c191

import Mathlib
import Definitions.hex_3b.hex_a4.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy1
import Definitions.hex_1c.hex_c7.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy4
import Theorems.hex_2a.hex_37.Thm_WeilConjectures_Etale_TraceFlat_shriekCompFiniteMap_stalkGenerator

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_entry`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.TraceFlat.entry_calculation from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private entry_calculation from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end Square

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private entry_calculation from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "s" => u ≫ (a ≫ f)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat
open private entry_calculation from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

section Section

variable {P : Scheme.{0}}
  (d : V ⟶ P)
  [IsOpenImmersion d]
  [IsClosedImmersion d]
  (p : P ⟶ V)

end Section
end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private entry_calculation from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V P C : Scheme.{0}}
  (d : V ⟶ P)
  [IsOpenImmersion d]
  [IsClosedImmersion d]
  (p : P ⟶ V)
  (b : P ⟶ C)
  (a : V ⟶ C)
  {K : Type}
  [Field K]
  [IsAlgClosed K]
  (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private entry_calculation from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

variable (u : Spec (.of K) ⟶ V)
local notation "p" => finiteShriekGraphLeft a f
local notation "d" => finiteShriekGraph a f

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private entry_calculation from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "s" => u ≫ (a ≫ f)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Matrix entries of the comparison $(f\circ a)_!\to f_*a_!$ at a geometric point -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf V) (t : FibPt p u) :
    let H := (shriek a).obj G
    let ψ := (Scheme.pointSmallEtale u).sheafFiber (A := Ab.{1})
    let y := (shriekAdj a).unit.app G ≫ (restrIsoPullback a).hom.app H
    let x := (sectionSupportedUnit d p b a (finiteShriekGraph_left a f)
      (finiteShriekGraph_right a f)).app H
    (shriekStalkGenerator (a ≫ f) s ⟨u, rfl⟩ G ≫
      (Scheme.pointSmallEtale s).sheafFiber.map ((shriekCompFiniteMap a f).app G) ≫
      stalkMap f s H (fibPtEquiv (finiteShriekSquare a f) u t)) ≫
      (sheafFiberPullbackIso b t.val).hom.app H =
    ψ.map y ≫ (ψ.map x ≫ stalkMap p u ((smallEtalePullback b).obj H) t) := by
  let H := (shriek a).obj G
  let ψ := (Scheme.pointSmallEtale u).sheafFiber (A := Ab.{1})
  let β := (bcIso (finiteShriekSquare a f)).hom.app H
  let η := (shriekCompFiniteUnit a f).app G
  let α := (sheafFiberPullbackIso (a ≫ f) u).hom.app ((smallEtalePushforward f).obj H)
  let v := stalkMap f s H (fibPtEquiv (finiteShriekSquare a f) u t)
  let ρ := (sheafFiberPullbackIso b t.val).hom.app H
  let m := stalkMap p u ((smallEtalePullback b).obj H) t
  let y := (shriekAdj a).unit.app G ≫ (restrIsoPullback a).hom.app H
  let x := (sectionSupportedUnit d p b a (finiteShriekGraph_left a f)
    (finiteShriekGraph_right a f)).app H
  let e := shriekStalkGenerator (a ≫ f) s ⟨u, rfl⟩ G
  let g := (Scheme.pointSmallEtale s).sheafFiber.map ((shriekCompFiniteMap a f).app G)
  change (e ≫ g ≫ v) ≫ ρ = ψ.map y ≫ (ψ.map x ≫ m)
  exact entry_calculation ψ η β y x e g α v ρ m
    (shriekCompFiniteMap_stalkGenerator a f u G) (compFiniteUnit_after_bc a f G)
    (finiteBaseChange_stalkMap (finiteShriekSquare a f) u H t)

end WeilConjectures.Etale.TraceFlat
end
end
end
end
end
end

end

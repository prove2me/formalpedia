-- Prove2me | Definitions.hex_20.hex_29.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy3
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:27:31.126162+00:00
-- url     : https://prove2.me/theorems/202942f2-4adc-5ae5-b8be-471e4a03b354
-- title:
--   The stalk of $p_*d_*G$ at the graph point
-- statement:
--   For $d:V\to P$ open and closed with $p\circ d=\mathrm{id}$, the stalk component of $p_*(d_*G)$ at the graph point $d\circ u$ is an isomorphism (`isIso_sectionStalkMap`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_9f.hex_e0.Thm_WeilConjectures_Etale_TraceFlat_stalkMap_comp
import Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of $p_*d_*G$ at the graph point -/

open private WeilConjectures.Etale.TraceFlat.isIso_stalkMap_of_unique from Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private isIso_stalkMap_of_unique from Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end Square

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private isIso_stalkMap_of_unique from Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2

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
open private isIso_stalkMap_of_unique from Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2

variable {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

section Section

variable {P : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (hd : d ≫ p = 𝟙 V)

set_option backward.isDefEq.respectTransparency.types false in

lemma isIso_sectionStalkMap (G : SmallEtaleAbelianSheaf V) :
    IsIso (stalkMap p u ((smallEtalePushforward d).obj G) (sectionGraphPoint u d p hd)) := by
  let w : FibPt (d ≫ p) u := ⟨u, (congrArg (fun m ↦ u ≫ m) hd).trans (Category.comp_id _)⟩
  let : IsFinite (d ≫ p) := by rw [hd]; infer_instance
  have hw (v : FibPt (d ≫ p) u) : v = w := by
    apply Subtype.ext
    change v.val = u
    exact ((congrArg (fun k : V ⟶ V ↦ v.val ≫ k) hd).trans (Category.comp_id _)).symm.trans
      v.property
  let w' : FibPt d (u ≫ d) := ⟨u, rfl⟩
  have hd' (v : FibPt d (u ≫ d)) : v = w' :=
    Subtype.ext ((cancel_mono d).mp v.property)
  have hD : IsIso (stalkMap d (u ≫ d) G w') := isIso_stalkMap_of_unique (u ≫ d) d G w' hd'
  have hQ : IsIso (stalkMap (d ≫ p) u G w) := isIso_stalkMap_of_unique u (d ≫ p) G w hw
  have hC : IsIso ((Scheme.pointSmallEtale u).sheafFiber.map ((smallEtalePushforwardComp d p).hom.app G) ≫
      stalkMap (d ≫ p) u G w) := inferInstance
  have hEq : (Scheme.pointSmallEtale u).sheafFiber.map ((smallEtalePushforwardComp d p).hom.app G) ≫
      stalkMap (d ≫ p) u G w =
      stalkMap p u ((smallEtalePushforward d).obj G) (sectionGraphPoint u d p hd) ≫
        stalkMap d (u ≫ d) G w' := WeilConjectures.Etale.TraceFlat.stalkMap_comp d p u w G
  have hPD : IsIso (stalkMap p u ((smallEtalePushforward d).obj G) (sectionGraphPoint u d p hd) ≫
        stalkMap d (u ≫ d) G w') := hEq ▸ hC
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hD hPD

end Section
end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private isIso_stalkMap_of_unique from Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private isIso_stalkMap_of_unique from Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

variable (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private isIso_stalkMap_of_unique from Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)


end WeilConjectures.Etale.TraceFlat



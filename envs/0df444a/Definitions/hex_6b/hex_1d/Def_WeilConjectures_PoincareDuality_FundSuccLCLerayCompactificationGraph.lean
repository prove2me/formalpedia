-- Prove2me | Definitions.hex_6b.hex_1d.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayCompactificationGraph
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayCompactificationGraph
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:56:29.828892+00:00
-- url     : https://prove2.me/theorems/6b1d505a-bf65-5835-8832-542bc1ebebac
-- title:
--   Common compactifications of a morphism
-- statement:
--   Given compactifications $X\subset P$ and $Y\subset Q$ over $S$ and $f:X\to Y$, a `LerayCompactificationGraph` is a compactification of the graph of $f$ dominating both; one exists (`lerayCompactificationGraph`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Common compactifications of a morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Glue
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.PoincareDuality.FundSucc.LC

/-- A compactification of the graph of `f`, dominating the two given compactifications. -/
structure LerayCompactificationGraph {K : Type} [Field K] {X Y P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) (p : P ⟶ S) (k : Y ⟶ Q) (q : Q ⟶ S)
    (f : X ⟶ Y) where
  T : Scheme.{0}
  u : X ⟶ T
  a : T ⟶ P
  b : T ⟶ Q
  [open_u : IsOpenImmersion u]
  [proper_a : IsProper a]
  [proper_b : IsProper b]
  left : u ≫ a = j
  right : u ≫ b = f ≫ k
  overBase : a ≫ p = b ≫ q
  leftSquare : IsPullback u (𝟙 X) a j
  leftProjective : LocallyProjective K a
  rightProjective : LocallyProjective K b

attribute [instance] LerayCompactificationGraph.open_u LerayCompactificationGraph.proper_a
  LerayCompactificationGraph.proper_b

set_option backward.isDefEq.respectTransparency.types false in

/-- Such a compactification exists. -/
def lerayCompactificationGraph {K : Type} [Field K] {X Y P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) (q : Q ⟶ S) [IsProper q] (f : X ⟶ Y)
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q)
    (h : j ≫ p = (f ≫ k) ≫ q) :
    LerayCompactificationGraph w j p k q f := by
  let i := pullback.lift j (f ≫ k) h
  have hi₁ : i ≫ pullback.fst p q = j := pullback.lift_fst _ _ _
  have hi₂ : i ≫ pullback.snd p q = f ≫ k := pullback.lift_snd _ _ _
  have : IsImmersion i := by
    have : IsImmersion (i ≫ pullback.fst p q) := by rw [hi₁]; infer_instance
    exact IsImmersion.of_comp i (pullback.fst p q)
  have : IsProper (pullback.fst p q) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsProper (pullback.snd p q) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsProper (pullback.fst q p) := MorphismProperty.pullback_fst _ _ inferInstance
  let a := i.imageι ≫ pullback.fst p q
  let b := i.imageι ≫ pullback.snd p q
  have ha : i.toImage ≫ a = j := by
    rw [show a = i.imageι ≫ pullback.fst p q from rfl, ← Category.assoc,
      Scheme.Hom.toImage_imageι, hi₁]
  have hb : i.toImage ≫ b = f ≫ k := by
    rw [show b = i.imageι ≫ pullback.snd p q from rfl, ← Category.assoc,
      Scheme.Hom.toImage_imageι, hi₂]
  have hbase : a ≫ p = b ≫ q := by
    change (i.imageι ≫ pullback.fst p q) ≫ p = (i.imageι ≫ pullback.snd p q) ≫ q
    rw [Category.assoc, Category.assoc, pullback.condition]
  have ha' : LocallyProjective K a :=
    locallyProjective_comp_closed i.imageι (locallyProjective_pullback_fst p q w hq)
  have hb' : LocallyProjective K b := by
    have h := locallyProjective_comp_closed (i.imageι ≫ (pullbackSymmetry p q).hom)
      (locallyProjective_pullback_fst q p w hp)
    simpa only [Category.assoc, pullbackSymmetry_hom_comp_fst] using h
  exact
    { T := i.image
      u := i.toImage
      a := a
      b := b
      open_u := inferInstance
      proper_a := inferInstance
      proper_b := inferInstance
      left := ha
      right := hb
      overBase := hbase
      leftSquare := isPullback_toImage_of_section i (pullback.fst p q) j hi₁
      leftProjective := ha'
      rightProjective := hb' }

set_option backward.isDefEq.respectTransparency.types false in

theorem LerayCompactificationGraph.exists_open_model {K : Type} [Field K]
    {X Y P Q S : Scheme.{0}} {w : S ⟶ Spec (.of K)} {j : X ⟶ P} {p : P ⟶ S}
    {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S} {f : X ⟶ Y}
    (G : LerayCompactificationGraph w j p k q f) :
    ∃ v : X ⟶ pullback G.b k, IsOpenImmersion v ∧
      v ≫ pullback.fst G.b k = G.u ∧ v ≫ pullback.snd G.b k = f := by
  let v := pullback.lift G.u f G.right
  have hv : v ≫ pullback.fst G.b k = G.u := pullback.lift_fst _ _ _
  have : IsOpenImmersion (v ≫ pullback.fst G.b k) := by rw [hv]; infer_instance
  exact ⟨v, IsOpenImmersion.of_comp v (pullback.fst G.b k), hv, pullback.lift_snd _ _ _⟩

end WeilConjectures.PoincareDuality.FundSucc.LC



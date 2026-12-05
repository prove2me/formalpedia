-- Prove2me | Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
-- name    : WeilConjectures_Etale_TraceFlatSupportTraceHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:30.592159+00:00
-- url     : https://prove2.me/theorems/c2413908-27e0-56a7-9b36-6c83e62a6624
-- title:
--   The trace with support for a finite map flat over an open
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ finite (universe $0$); for an abelian sheaf $F$ on $Y_{ét}$ consider $j_!(p\circ j)^{*}F$ and the forget-support map $j_!(p\circ j)^{*}F\to p^{*}F$, with $p$ finite and $p\circ j$ flat of finite presentation. Every section of $p_*j_!(p\circ j)^{*}F$ has, locally and then globally, a trace section after forgetting support (`exists_local_supportedTrace`, `exists_supportedTraceSection`); this defines `supportedTraceSectionMap`, `supportedTraceHom` and the natural transformation `supportedTrace`: $p_*j_!(p\circ j)^{*}\to\mathrm{id}$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b5.hex_3d.Thm_WeilConjectures_Etale_TraceFlat_exists_split_supported_section
import Theorems.hex_b9.hex_24.Thm_WeilConjectures_Etale_TraceFlat_exists_traceSection_near_flatPieces
import Theorems.hex_98.hex_be.Thm_WeilConjectures_Etale_TraceFlat_flat_lfp_of_piece_in_open
import Definitions.hex_55.hex_84.Def_WeilConjectures_Etale_TraceFlatNaturalityHeavy
import Definitions.hex_9f.hex_70.Def_WeilConjectures_Etale_TraceFlatSupportTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace with support for a finite map flat over an open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)

namespace WeilConjectures.Etale.TraceFlat

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

local notation "S" => (smallEtalePullback (j ≫ p) ⋙ shriek j) ⋙ smallEtalePushforward p
local notation "H" => smallEtalePullback p ⋙ smallEtalePushforward p

variable (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in

theorem exists_local_supportedTrace (V : Y.Etale)
    (a : ToType (((S).obj F).obj.obj (op V))) (v : V.left) :
    ∃ (W : Y.Etale) (k : W ⟶ V) (c : ToType (F.obj.obj (op W))),
      v ∈ Set.range k.left ∧
        IsTraceSection p F (((H).obj F).obj.map k.op
          (((supportedToAmbient j p).app F).hom.app (op V) a)) c := by
  let α := (supportedToAmbient j p).app F
  let a₀ := α.hom.app (op V) a
  let q := algPt V.left v
  let s := q ≫ V.hom
  let x : (Scheme.pointSmallEtale s).fiber.obj V := Over.homMk q rfl
  letI : Finite (FibPt p s) := fibPt_finite
  obtain ⟨V', x', g, D, i, b, hg, hi, hc, hd, hb, ha⟩ :=
    WeilConjectures.Etale.TraceFlat.exists_split_supported_section j p s F V x a
  have hpieces (t : FibPt p s) : b t = 0 ∨
      (Flat ((i t).left ≫ pullback.fst V'.hom p) ∧
        LocallyOfFinitePresentation ((i t).left ≫ pullback.fst V'.hom p)) := by
    refine (hb t).imp_right fun h ↦ ?_
    have hcomp : (i t).left ≫ pullback.snd V'.hom p = (D t).hom :=
      MorphismProperty.Over.w (i t)
    exact @WeilConjectures.Etale.TraceFlat.flat_lfp_of_piece_in_open _ _ _ _ _ j inferInstance p inferInstance inferInstance
      V'.hom (i t).left (hi t) (hcomp.symm ▸ h)
  let q' : Spec (.of (AlgebraicClosure (V.left.residueField v))) ⟶ V'.left := x'.left
  obtain ⟨W, k, c, hcov, htr⟩ := WeilConjectures.Etale.TraceFlat.exists_traceSection_near_flatPieces p F V'
    (q' default) i hi hc hd (((H).obj F).obj.map g.op a₀) b hpieces ha
  have hleft : q' ≫ g.left = q := congrArg (fun z ↦ z.left) hg
  obtain ⟨w, hw⟩ := hcov
  have hwv : (k ≫ g).left w = v := by
    change g.left (k.left w) = v
    rw [hw, ← Scheme.Hom.comp_apply, hleft, algPt_default]
  refine ⟨W, k ≫ g, c, ⟨w, hwv⟩, ?_⟩
  change IsTraceSection p F (((H).obj F).obj.map (k ≫ g).op a₀) c
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact htr

theorem exists_supportedTraceSection (V : Y.Etale)
    (a : ToType (((S).obj F).obj.obj (op V))) :
    ∃ b, IsTraceSection p F (((supportedToAmbient j p).app F).hom.app (op V) a) b :=
  exists_traceSection_of_local p F V _ (exists_local_supportedTrace j p F V a)

/-- The additive map on sections given by supported trace sections. -/
def supportedTraceSectionMap (V : Y.Etale) :
    ToType (((S).obj F).obj.obj (op V)) →+ ToType (F.obj.obj (op V)) where
  toFun a := (exists_supportedTraceSection j p F V a).choose
  map_zero' := by
    apply IsTraceSection.unique p F (exists_supportedTraceSection j p F V 0).choose_spec
    intro K _ _ s x
    change germ F x 0 = weightedStalkTrace p s F (fibreWeight p s)
      (germ ((H).obj F) x (((supportedToAmbient j p).app F).hom.app (op V) 0))
    simp only [germ, map_zero]
    exact (weightedStalkTrace p s F (fibreWeight p s)).hom.map_zero.symm
  map_add' a c := by
    apply IsTraceSection.unique p F (exists_supportedTraceSection j p F V (a + c)).choose_spec
    intro K _ _ s x
    simp only [germ, map_add]
    exact (congrArg₂ (· + ·)
      ((exists_supportedTraceSection j p F V a).choose_spec K s x)
      ((exists_supportedTraceSection j p F V c).choose_spec K s x)).trans
        ((weightedStalkTrace p s F (fibreWeight p s)).hom.map_add _ _).symm

set_option backward.isDefEq.respectTransparency.types false in

/-- The supported trace `p_* j_! (j ≫ p)^* F ⟶ F` for one sheaf. -/
def supportedTraceHom : (S).obj F ⟶ F where
  hom := {
    app := fun V ↦ AddCommGrpCat.ofHom (supportedTraceSectionMap j p F V.unop)
    naturality := fun V W k ↦ by
      ext a
      let α := (supportedToAmbient j p).app F
      apply IsTraceSection.unique p F
        (exists_supportedTraceSection j p F W.unop _).choose_spec
      have h := (exists_supportedTraceSection j p F V.unop a).choose_spec.restrict p F k.unop
      have hα := ConcreteCategory.congr_hom (α.hom.naturality k) a
      exact hα ▸ h }

set_option backward.isDefEq.respectTransparency.types false in

/-- The supported trace as a natural transformation. -/
def supportedTrace : S ⟶ 𝟭 _ where
  app F := supportedTraceHom j p F
  naturality F F' g := by
    ext V a
    apply IsTraceSection.unique p F'
      (exists_supportedTraceSection j p F' V.unop _).choose_spec
    have h := (exists_supportedTraceSection j p F V.unop a).choose_spec.map p g
    have hα := ConcreteCategory.congr_hom
      (congrArg (fun k ↦ k.hom.app V) ((supportedToAmbient j p).naturality g)) a
    exact hα.symm ▸ h

end WeilConjectures.Etale.TraceFlat



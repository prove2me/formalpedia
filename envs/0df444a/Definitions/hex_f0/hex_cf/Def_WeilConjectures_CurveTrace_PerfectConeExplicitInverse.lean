-- Prove2me | Definitions.hex_f0.hex_cf.Def_WeilConjectures_CurveTrace_PerfectConeExplicitInverse
-- name    : WeilConjectures_CurveTrace_PerfectConeExplicitInverse
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:33.709504+00:00
-- url     : https://prove2.me/theorems/f0cf9a2a-f8ac-5057-92e1-25a17d258b36
-- title:
--   An explicit map homotopic to the inverse of the map of mapping cones induced by a homotopy-commutative square of homotopy equivalences, when that map is a homotopy equivalence
-- statement:
--   Let $\mathcal C$ be an abelian category, $f\colon K_1\to L_1$ and $g\colon K_2\to L_2$ morphisms of cochain complexes indexed by $\mathbb Z$, $a\colon K_1\simeq K_2$ and $b\colon L_1\simeq L_2$ homotopy equivalences, and $H$ a homotopy between $f\,;b$ and $a\,;g$. Then $H$ induces a map of mapping cones $c_H\colon\operatorname{cone}(f)\to\operatorname{cone}(g)$.
--
--   - `coneComparisonReverseSquare`: a homotopy between $g\,;b^{-1}$ and $a^{-1}\,;f$, built from $H$ and the homotopies of $a$ and $b$.
--   - `coneComparisonReverseMap`: the map $r\colon\operatorname{cone}(g)\to\operatorname{cone}(f)$ induced by that homotopy.
--   - `coneComparisonCorrectedInverse`: the map $r\,;(2\cdot\mathrm{id}-c_H\,;r)\colon\operatorname{cone}(g)\to\operatorname{cone}(f)$.
--   - `coneComparisonCorrectedInverseHomotopy`: if $e$ is a homotopy equivalence $\operatorname{cone}(f)\simeq\operatorname{cone}(g)$ whose forward map is $c_H$, a homotopy between the corrected inverse and the inverse map of $e$.
--
--   The file does not prove that $c_H$ is a homotopy equivalence; that is an input of the last item.
--
--   **Formalization Note.** All four items are definitions (homotopies are data). Here $a^{-1}$, $b^{-1}$ denote the chosen homotopy inverses `a.inv`, `b.inv`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Tactic.NoncommRing
import Definitions.hex_2b.hex_6e.Def_WeilConjectures_CurveTrace_PerfectConeCorrectionNilpotence
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open HomologicalComplex CochainComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C]
  {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂}
  (a : HomotopyEquiv K₁ K₂) (b : HomotopyEquiv L₁ L₂)
  (H : Homotopy (f ≫ b.hom) (a.hom ≫ g))

def _root_.WeilConjectures.CurveTrace.coneComparisonReverseSquare : Homotopy (g ≫ b.inv) (a.inv ≫ f) := by
  have h₁ := (a.homotopyInvHomId.compRightId (g ≫ b.inv)).symm
  have h₂ := ((H.symm.compLeft a.inv).compRight b.inv)
  have h₃ := b.homotopyHomInvId.compLeftId (a.inv ≫ f)
  exact (h₁.trans (by simpa only [Category.assoc] using h₂)).trans
    (by simpa only [Category.assoc] using h₃)

def _root_.WeilConjectures.CurveTrace.coneComparisonReverseMap : mappingCone g ⟶ mappingCone f :=
  mappingCone.mapOfHomotopy (WeilConjectures.CurveTrace.coneComparisonReverseSquare a b H)

def _root_.WeilConjectures.CurveTrace.coneComparisonCorrectedInverse : mappingCone g ⟶ mappingCone f :=
  WeilConjectures.CurveTrace.coneComparisonReverseMap a b H ≫
    (𝟙 (mappingCone f) + 𝟙 (mappingCone f) -
      mappingCone.mapOfHomotopy H ≫ WeilConjectures.CurveTrace.coneComparisonReverseMap a b H)


def _root_.WeilConjectures.CurveTrace.coneComparisonCorrectedInverseHomotopy
    (e : HomotopyEquiv (mappingCone f) (mappingCone g))
    (he : e.hom = mappingCone.mapOfHomotopy H) :
    Homotopy (WeilConjectures.CurveTrace.coneComparisonCorrectedInverse a b H) e.inv := by
  apply HomotopyCategory.homotopyOfEq
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let u := mappingCone.trianglehMapOfHomotopy H
  let v := mappingCone.trianglehMapOfHomotopy (WeilConjectures.CurveTrace.coneComparisonReverseSquare a b H)
  have h₁ : u.hom₁ ≫ v.hom₁ = 𝟙 _ := by
    change Q.map a.hom ≫ Q.map a.inv = 𝟙 _
    rw [← Functor.map_comp]
    exact (HomotopyCategory.eq_of_homotopy _ _ a.homotopyHomInvId).trans (Q.map_id _)
  have h₂ : u.hom₂ ≫ v.hom₂ = 𝟙 _ := by
    change Q.map b.hom ≫ Q.map b.inv = 𝟙 _
    rw [← Functor.map_comp]
    exact (HomotopyCategory.eq_of_homotopy _ _ b.homotopyHomInvId).trans (Q.map_id _)
  have hz := WeilConjectures.CurveTrace.triangle_third_deviation_square_zero (mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f) u v h₁ h₂
  have hc := WeilConjectures.CurveTrace.square_zero_deviation_corrects_inverse u.hom₃ v.hom₃ hz
  have hi : IsIso (Q.map (mappingCone.mapOfHomotopy H)) := by
    rw [← he]
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e).hom
    infer_instance
  apply (cancel_epi (Q.map (mappingCone.mapOfHomotopy H))).1
  calc
    _ = 𝟙 _ := by
      simp only [WeilConjectures.CurveTrace.coneComparisonCorrectedInverse, Functor.map_comp,
        Functor.map_sub, Functor.map_add]
      rw [show Q.map (𝟙 (mappingCone f)) = 𝟙 _ from Q.map_id _]
      exact hc
    _ = _ := by
      rw [← he, ← Functor.map_comp]
      exact ((HomotopyCategory.eq_of_homotopy _ _ e.homotopyHomInvId).trans (Q.map_id _)).symm

end WeilConjectures.CurveTrace

end



-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.isTraceSection_of_constant_piece_ranks
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:09.512162+00:00
-- url     : https://prove2.me/submissions/f5e9ee9f-a0d3-41d5-832c-0d22ae554c89

import Mathlib
import Definitions.hex_05.hex_4e.Def_WeilConjectures_Etale_TraceFlatGluing
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Theorems.hex_d3.hex_32.Thm_WeilConjectures_Etale_TraceFlat_isClosedImmersion_of_disjointCover
import Theorems.hex_5c.hex_08.Thm_WeilConjectures_Etale_TraceFlat_traceComponent_of_piece
import Theorems.hex_a4.hex_da.Thm_WeilConjectures_Etale_TraceFlat_weightedStalkTrace_eq_partitionSum

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.isTraceSection_of_constant_piece_ranks`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale)

local notation "G" => Functor.obj (smallEtalePullback f) F
local notation "H" => Functor.obj (smallEtalePushforward f) G
local notation "Z" => Functor.obj (smallEtaleBaseChange f) V
local notation "p" => pullback.fst V.hom f

variable [Flat f]

set_option backward.isDefEq.respectTransparency.types false in

/-- Trace sections from a disjoint cover by flat pieces of constant rank -/
theorem _root_.solution {I : Type*} [Finite I]
    {P : I → X.Etale} (i : ∀ j, P j ⟶ (Z))
    (hi : ∀ j, IsOpenImmersion (i j).left)
    (hc : ⋃ j, Set.range (i j).left = Set.univ)
    (hd : ∀ j k, j ≠ k → Disjoint (Set.range (i j).left) (Set.range (i k).left))
    (d : I → ℕ) (hr : ∀ y : V.left, ∀ j, ((i j).left ≫ p).finrank y = d j)
    (a : ToType ((H).obj.obj (op V))) (b : I → ToType (F.obj.obj (op V)))
    (ha : ∀ j, (G).obj.map (i j).op a = (G).obj.map (i j).op
      (((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op V) (b j))) :
    IsTraceSection f F a (∑ᶠ j, d j • b j) := by
  classical
  have hpFin : IsFinite p := MorphismProperty.pullback_fst (P := @IsFinite) V.hom f inferInstance
  have hpFlat : Flat p := MorphismProperty.pullback_fst (P := @Flat) V.hom f inferInstance
  have hclosed : ∀ j, IsClosedImmersion (i j).left :=
    isClosedImmersion_of_disjointCover (fun j ↦ (i j).left) hi hc hd
  have hf (j : I) : IsFinite ((i j).left ≫ p) := by
    exact MorphismProperty.comp_mem @IsFinite (i j).left p
      ((IsClosedImmersion.iff_isFinite_and_mono _).mp (hclosed j)).1 hpFin
  let : Fintype I := Fintype.ofFinite _
  intro K _ _ s x
  have aux (q : Spec (.of K) ⟶ V.left) (r : Spec (.of K) ⟶ Y)
      (hqr : q ≫ V.hom = r) (y : (Scheme.pointSmallEtale r).fiber.obj V)
      (hy : y.left = q) :
      germ F y (∑ᶠ j, d j • b j) =
        weightedStalkTrace f r F (fibreWeight f r) (germ H y a) := by
    subst r
    have hx : y = (Over.homMk q rfl :
        (Scheme.pointSmallEtale (q ≫ V.hom)).fiber.obj V) := Over.OverMorphism.ext hy
    rw [hx]
    let s := q ≫ V.hom
    let x : (Scheme.pointSmallEtale s).fiber.obj V := Over.homMk q rfl
    let h := (IsPullback.of_hasPullback V.hom f).flip
    let J (j : I) := FibPt ((i j).left ≫ p) q
    let : ∀ j, Finite (J j) := fun j ↦ by
      letI : IsFinite ((i j).left ≫ p) := hf j
      exact fibPt_finite
    let e₁ : (Σ j, J j) ≃ FibPt p q :=
      Equiv.ofBijective _ (piecePoint_bijective p q (fun j ↦ (i j).left) hi hc hd)
    let e := e₁.trans (fibPtEquiv h q)
    have hw (j : I) : (∑ᶠ u : J j, fibreWeight f s (e ⟨j, u⟩)) = d j := by
      exact (finsum_pieceWeight_baseChange f p (i j).left h q
        (pFin := hpFin) (pFlat := hpFlat) (iOpen := hi j) (iClosed := hclosed j)).trans
        (hr (q default) j)
    have hb (j : I) (u : J j) : traceComponent f s F (e ⟨j, u⟩) (germ H x a) =
        germ F x (b j) :=
      traceComponent_of_piece f F V (i j) a (b j) (ha j) q u
    have hsum := weightedStalkTrace_eq_partitionSum f s F e (germ H x a)
      (fun j ↦ germ F x (b j)) d hw hb
    refine Eq.trans ?_ hsum.symm
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    let m := (Scheme.pointSmallEtale s).toPresheafFiber V x F.obj
    change m.hom (∑ j, d j • b j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ m.hom.map_nsmul (d j) (b j)

  exact aux x.left s (Over.w x) x rfl

end WeilConjectures.Etale.TraceFlat
end

end

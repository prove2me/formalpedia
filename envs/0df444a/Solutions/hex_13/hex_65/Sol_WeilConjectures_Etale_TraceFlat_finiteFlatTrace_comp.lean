-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.finiteFlatTrace_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:15.660424+00:00
-- url     : https://prove2.me/submissions/d373aad3-0d4d-4381-bc82-dd7736e09d7d

import Mathlib
import Definitions.hex_4f.hex_26.Def_WeilConjectures_Etale_TraceFlatFiniteTraceComposition
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Theorems.hex_54.hex_23.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_comp
import Theorems.hex_fd.hex_63.Thm_WeilConjectures_Etale_TraceFlat_traceComponent_comp
import Theorems.hex_1f.hex_01.Thm_WeilConjectures_Etale_TraceFlat_weightedStalkTrace_comp_apply_of_weights

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.finiteFlatTrace_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "pt" => Scheme.pointSmallEtale

set_option backward.isDefEq.respectTransparency.types false in

theorem traceComponent_comp_sigma {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z)
    (u : FibPt g s) (w : FibPt f u.val) (F : SmallEtaleAbelianSheaf Z) :
    let H := (PB g).obj F
    let G := (PB f).obj H
    (pt s).sheafFiber.map
        ((PF (f ≫ g)).map ((smallEtalePullbackComp f g).hom.app F) ≫
          (smallEtalePushforwardComp f g).inv.app G) ≫
      stalkMap g s ((PF f).obj G) u ≫ traceComponent f u.val H w ≫
        (componentIso g s F u).hom =
    traceComponent (f ≫ g) s F (fibPtCompEquiv f g s ⟨u, w⟩) := by
  rcases u with ⟨y, hy⟩
  rcases w with ⟨x, hx⟩
  change x ≫ f = y at hx
  subst y
  let z : FibPt (f ≫ g) s := ⟨x, (Category.assoc x f g).symm.trans hy⟩
  exact traceComponent_comp f g s z F

end WeilConjectures.Etale.TraceFlat
end

end

section

open private WeilConjectures.Etale.TraceFlat.compTraceInput from Definitions.hex_4f.hex_26.Def_WeilConjectures_Etale_TraceFlatFiniteTraceComposition

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale GrothendieckTopology

namespace WeilConjectures.Etale.TraceFlat
open private compTraceInput from Definitions.hex_4f.hex_26.Def_WeilConjectures_Etale_TraceFlatFiniteTraceComposition

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "pt" => Scheme.pointSmallEtale

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]

set_option backward.isDefEq.respectTransparency.types false in
private theorem finiteFlatTrace_comp_stalk (F : SmallEtaleAbelianSheaf Z)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z) :
    (pt s).sheafFiber.map ((finiteFlatTrace (f ≫ g)).hom.app F) =
    (pt s).sheafFiber.map (compTraceInput f g F ≫
      (PF g).map ((finiteFlatTrace f).hom.app ((PB g).obj F)) ≫
      (finiteFlatTrace g).hom.app F) := by
  classical
  let S := (pt s).sheafFiber (A := Ab.{1})
  let H := (PB g).obj F
  let G := (PB f).obj H
  let A := (PF f).obj G
  let b := (finiteFlatTrace f).hom.app H
  let c := (finiteFlatTrace g).hom.app F
  let d := (finiteFlatTrace (f ≫ g)).hom.app F
  let a := compTraceInput f g F
  have hd : S.map d = weightedStalkTrace (f ≫ g) s F (fibreWeight (f ≫ g) s) :=
    traceOfLocal_stalk (f ≫ g) F (locallyRealizesTrace_finiteFlat (f ≫ g) F) s
  have hc : S.map c = weightedStalkTrace g s F (fibreWeight g s) :=
    traceOfLocal_stalk g F (locallyRealizesTrace_finiteFlat g F) s
  have hb (t : FibPt g s) :
      (pt t.val).sheafFiber.map b = weightedStalkTrace f t.val H (fibreWeight f t.val) :=
    traceOfLocal_stalk f H (locallyRealizesTrace_finiteFlat f H) t.val
  have hn (t : FibPt g s) :
      S.map ((PF g).map b) ≫ stalkMap g s H t =
        stalkMap g s A t ≫ (pt t.val).sheafFiber.map b :=
    CurveTrace.finiteStalkMap_naturality g s b t
  change S.map d = S.map (a ≫ (PF g).map b ≫ c)
  rw [hd, S.map_comp a, S.map_comp ((PF g).map b) c, hc]
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rw [weightedStalkTrace_comp_apply_of_weights f g s F (fibreWeight_comp f g s)]
  let : Finite (FibPt g s) := fibPt_finite
  let : Fintype (FibPt g s) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp only [weightedStalkTrace, finsum_eq_sum_of_fintype, ConcreteCategory.comp_apply]
  erw [AddCommGrpCat.sum_apply']
  apply Finset.sum_congr rfl
  intro t _
  erw [AddMonoidHom.nsmul_apply]
  congr 1
  have h₀ : S.map a ≫ S.map ((PF g).map b) ≫ traceComponent g s F t =
      S.map a ≫ stalkMap g s A t ≫
        (weightedStalkTrace f t.val H (fibreWeight f t.val)) ≫ (componentIso g s F t).hom := by
    simp only [traceComponent]
    rw [reassoc_of% (hn t), hb t]
  have h₁ := ConcreteCategory.congr_hom h₀ z
  simp only [ConcreteCategory.comp_apply] at h₁
  rw [h₁]
  let : Finite (FibPt f t.val) := fibPt_finite
  let : Fintype (FibPt f t.val) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp only [weightedStalkTrace, finsum_eq_sum_of_fintype]
  erw [AddCommGrpCat.sum_apply']
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  erw [AddMonoidHom.nsmul_apply, map_nsmul]
  have hcoord := traceComponent_comp_sigma f g s t w F
  simpa only [ConcreteCategory.comp_apply] using
    congrArg (fun x ↦ fibreWeight f t.val w • x) (ConcreteCategory.congr_hom hcoord.symm z)

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace of a composite of finite flat morphisms is the composite of traces -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf Z) :
    (finiteFlatTrace (f ≫ g)).hom.app F = compTraceInput f g F ≫
      (PF g).map ((finiteFlatTrace f).hom.app ((PB g).obj F)) ≫
      (finiteFlatTrace g).hom.app F := by
  let L := (finiteFlatTrace (f ≫ g)).hom.app F
  let R := compTraceInput f g F ≫ (PF g).map ((finiteFlatTrace f).hom.app ((PB g).obj F)) ≫
    (finiteFlatTrace g).hom.app F
  have hP := isConservative_pointSmallEtale_ulift (fun z : Z ↦ algPt Z z) (by
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨z, default, algPt_default _ z⟩)
  apply (hP.jointlyFaithful (A := Ab.{1})).map_injective
  rintro ⟨_, ⟨z⟩⟩
  change (Point.ulift.{0, 1} (pt (algPt Z z))).sheafFiber.map L =
    (Point.ulift.{0, 1} (pt (algPt Z z))).sheafFiber.map R
  rw [← cancel_mono ((sheafFiberUliftIso _).hom.app _),
    NatTrans.naturality, NatTrans.naturality, finiteFlatTrace_comp_stalk f g F]
  rfl

end WeilConjectures.Etale.TraceFlat
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.qfTraceConst_clopen_finiteFlat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:05:04.194748+00:00
-- url     : https://prove2.me/submissions/c175a594-9c7a-4d34-8958-4f5e53408a85

import Mathlib
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_ee.hex_33.Def_WeilConjectures_Etale_TraceFlatPieceHeavy1
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_ca.hex_bd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceClopenComponentHeavy
import Definitions.hex_d9.hex_c1.Def_WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy
import Theorems.hex_61.hex_3f.Thm_WeilConjectures_Etale_TraceFlat_supportedWeightedStalkTrace_eq_sum
import Theorems.hex_fd.hex_63.Thm_WeilConjectures_Etale_TraceFlat_traceComponent_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.qfTraceConst_clopen_finiteFlat`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite


namespace WeilConjectures.Etale.TraceFlat

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

local notation "S" => (smallEtalePullback (j ≫ p) ⋙ shriek j) ⋙ smallEtalePushforward p
local notation "H" => smallEtalePullback p ⋙ smallEtalePushforward p

variable (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedTrace_stalk {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) =
      supportedWeightedStalkTrace j p s F := by
  let pt := Scheme.pointSmallEtale s
  let τ := (supportedTrace j p).app F
  let α := (supportedToAmbient j p).app F
  apply pt.presheafFiber_hom_ext
  intro V x
  ext a
  have hτ := pt.toPresheafFiber_naturality_apply τ.hom V x a
  have hα := pt.toPresheafFiber_naturality_apply α.hom V x a
  exact hτ.trans (((exists_supportedTraceSection j p F V a).choose_spec K s x).trans
    (congrArg (fun z ↦ weightedStalkTrace p s F (fibreWeight p s) z) hα.symm))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem qfTraceConst_app {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f]
    (c : Model f) [IsFinite c.p] (A : Ab.{1}) :
    (qfTraceConst c).app A =
      (higher c 0).map (constIso f A).inv ≫ (qfTrace c).app (const Y A) := by
  unfold qfTraceConst
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Category.id_comp]
  exact congrArg ((higher c 0).map (constIso f A).inv ≫ ·)
    (Category.comp_id ((qfTrace c).app (const Y A)))

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency.types false in

theorem qfTrace_openFiniteModel_app {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (F : SmallEtaleAbelianSheaf Y) :
    (qfTrace (openFiniteModel j p)).app F =
      (higherDirectImageZeroIso p).hom.app ((PB (j ≫ p) ⋙ shriek j).obj F) ≫
        (supportedTrace j p).app F := by
  let D := (PB (j ≫ p) ⋙ shriek j).obj F
  let H := higher (openFiniteModel j p) 0
  let Z := (higherDirectImageZeroIso p).hom.app D
  let τ := (supportedTrace j p).app F
  change H.map (𝟙 ((PB (j ≫ p)).obj F)) ≫ Z ≫ 𝟙 _ ≫ τ = Z ≫ τ
  rw [H.map_id, Category.id_comp, Category.id_comp]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem mate_unit {C D : Type*} [Category* C] [Category* D]
    {J : C ⥤ D} {R : D ⥤ C} {S : C ⥤ D} (L : J ⊣ R) (A : R ⊣ S)
    {G : C} {H : D} [IsIso (A.counit.app (R.obj H))]
    (w : G ⟶ R.obj H) (ρ : G ⟶ R.obj (S.obj G))
    (hρ : ρ ≫ A.counit.app G = 𝟙 G) :
    (L.homEquiv G H).symm w ≫ A.unit.app H =
      (L.homEquiv G (S.obj G)).symm ρ ≫ S.map w := by
  apply (L.homEquiv G (S.obj (R.obj H))).injective
  rw [L.homEquiv_naturality_right, L.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (cancel_mono (A.counit.app (R.obj H))).1
  rw [Category.assoc, A.left_triangle_components, Category.comp_id, Category.assoc]
  have hw : R.map (S.map w) ≫ A.counit.app (R.obj H) = A.counit.app G ≫ w :=
    A.counit.naturality w
  rw [hw, ← Category.assoc, hρ, Category.id_comp]

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

set_option backward.isDefEq.respectTransparency.types false in

theorem forgetSupport_comp_unit {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    (F : SmallEtaleAbelianSheaf Y) :
    (forgetSupport j p).app F ≫
      (smallEtalePullbackPushforwardAdjunction j).unit.app ((PB p).obj F) =
    (ShriekFin.clopenIso j).hom.app ((PB (j ≫ p)).obj F) ≫
      (PF j).map ((smallEtalePullbackComp j p).hom.app F) := by
  let H := (PB p).obj F
  let G := (PB (j ≫ p)).obj F
  let L := shriekAdj j
  let A := restrAdj j
  let r := (restrIsoPullback j).app H
  let e := (smallEtalePullbackComp j p).hom.app F
  let w := e ≫ r.inv
  let α := (ShriekFin.alpha j).app G
  let ε := L.counit.app H
  let η := (smallEtalePullbackPushforwardAdjunction j).unit.app H
  have ha : (ShriekFin.clopenIso j).hom.app G = α := rfl
  have hf : (forgetSupport j p).app F = (shriek j).map w ≫ ε := by
    unfold forgetSupport
    simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Iso.trans_hom, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.rightUnitor_hom_app, Category.id_comp]
    exact congrArg ((shriek j).map w ≫ ·) (Category.comp_id ε)
  have hη : A.unit.app H ≫ (PF j).map r.hom = η :=
    Adjunction.unit_leftAdjointUniq_hom_app A (smallEtalePullbackPushforwardAdjunction j) H
  have hc : ((shriek j).map w ≫ ε) ≫ A.unit.app H = α ≫ (PF j).map w := by
    change ((shriek j).map w ≫ ε) ≫ A.unit.app H = (ShriekFin.alpha j).app G ≫ (PF j).map w
    have hL : (L.homEquiv G H).symm w = (shriek j).map w ≫ ε :=
      L.homEquiv_counit G H w
    rw [ShriekFin.alpha_app_eq, ← hL]
    have hρ : (ShriekFin.rho j).inv.app G ≫ A.counit.app G = 𝟙 G :=
      (ShriekFin.rho j).inv_hom_id_app G
    exact mate_unit L A (G := G) (H := H) w _ hρ
  rw [hf, ha]
  change ((shriek j).map w ≫ ε) ≫ η = α ≫ (PF j).map e
  rw [← hη, ← Category.assoc, hc, Category.assoc, ← (PF j).map_comp]
  have hw : w ≫ r.hom = e := by
    simp only [w, Category.assoc, r.inv_hom_id]
    exact Category.comp_id e
  exact congrArg (fun m ↦ α ≫ (PF j).map m) hw

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

set_option backward.isDefEq.respectTransparency.types false in

theorem clopenSupportToFinite_component {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
    (F : SmallEtaleAbelianSheaf Y) (t : FibPt (j ≫ p) s) :
    (Scheme.pointSmallEtale s).sheafFiber.map (clopenSupportToFinite j p F) ≫
      traceComponent (j ≫ p) s F t =
    supportedStalkComponent j p s F (piecePoint p s j t) := by
  let H := (PB p).obj F
  let G := (PB (j ≫ p)).obj F
  let G' := (PB j).obj H
  let W := (shriek j).obj G
  let a := (ShriekFin.clopenIso j).hom.app G
  let b := (forgetSupport j p).app F
  let e := (smallEtalePullbackComp j p).hom.app F
  let η := (smallEtalePullbackPushforwardAdjunction j).unit.app H
  let E := smallEtalePushforwardComp j p
  let S := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let tP := piecePoint p s j t
  let tJ : FibPt j tP.val := ⟨t.val, rfl⟩
  let T := (Scheme.pointSmallEtale tP.val).sheafFiber (A := Ab.{1})
  let c := (componentIso p s F tP).hom
  let m := stalkMap p s ((PF j).obj G') tP
  let m₀ := stalkMap p s W tP
  let u := traceComponent j tP.val H tJ
  let k := (PF (j ≫ p)).map e ≫ E.inv.app G'
  let k₀ := clopenSupportToFinite j p F
  have hcomp : S.map k ≫ m ≫ u ≫ c = traceComponent (j ≫ p) s F t :=
    traceComponent_comp j p s t F
  have hE : E.hom.app G ≫ (PF (j ≫ p)).map e ≫ E.inv.app G' =
      (PF p).map ((PF j).map e) := by
    let k := (PF p).map ((PF j).map e)
    have he : k ≫ E.hom.app G' = E.hom.app G ≫ (PF (j ≫ p)).map e :=
      E.hom.naturality e
    rw [← Category.assoc, ← he, Category.assoc, E.hom_inv_id_app]
    exact Category.comp_id k
  have hk : k₀ ≫ k = (PF p).map (b ≫ η) := by
    change ((PF p).map a ≫ E.hom.app G) ≫ ((PF (j ≫ p)).map e ≫ E.inv.app G') = _
    rw [Category.assoc, hE, ← (PF p).map_comp, ← forgetSupport_comp_unit j p F]
  have hn : S.map ((PF p).map (b ≫ η)) ≫ m = m₀ ≫ T.map (b ≫ η) :=
    CurveTrace.finiteStalkMap_naturality p s (b ≫ η) tP
  have hu : T.map η ≫ u = 𝟙 _ := unit_traceComponent j tP.val H tJ
  change S.map k₀ ≫ traceComponent (j ≫ p) s F t = m₀ ≫ T.map b ≫ c
  rw [← hcomp, ← S.map_comp_assoc, hk, reassoc_of% hn, T.map_comp, Category.assoc,
    reassoc_of% hu]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem piecePoint_injective {U P Y : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Y) :
    Function.Injective (piecePoint p s j) := by
  intro a b h
  exact Subtype.ext ((cancel_mono j).mp (congrArg Subtype.val h))

private theorem mem_range_piecePoint {U P Y : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Y) (t : FibPt p s)
    (h : t.val default ∈ Set.range j) : t ∈ Set.range (piecePoint p s j) := by
  have ht : Set.range t.val ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a default]
    exact h
  let u := IsOpenImmersion.lift j t.val ht
  have hu : u ≫ j = t.val := IsOpenImmersion.lift_fac _ _ _
  exact ⟨⟨u, (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ p) hu).trans t.property)⟩, Subtype.ext hu⟩

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedWeightedStalkTrace_eq_piece_sum {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsFinite p] [IsFinite (j ≫ p)]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
    (F : SmallEtaleAbelianSheaf Y) :
    supportedWeightedStalkTrace j p s F =
      ∑ᶠ t : FibPt (j ≫ p) s,
        fibreWeight (j ≫ p) s t • supportedStalkComponent j p s F (piecePoint p s j t) := by
  classical
  let : Finite (FibPt p s) := fibPt_finite
  let : Finite (FibPt (j ≫ p) s) := fibPt_finite
  let : Fintype (FibPt p s) := Fintype.ofFinite _
  let : Fintype (FibPt (j ≫ p) s) := Fintype.ofFinite _
  rw [supportedWeightedStalkTrace_eq_sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_of_injective (piecePoint p s j) (piecePoint_injective j p s)
  · intro t ht
    have h : t.val default ∉ Set.range j := fun hu ↦ ht (mem_range_piecePoint j p s t hu)
    rw [supportedStalkComponent_offOpen j p s F t h, nsmul_zero]
  · intro t
    rw [fibreWeight_piece p s j t]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback
local notation "pt" => Scheme.pointSmallEtale

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedTrace_clopen_finite {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (F : SmallEtaleAbelianSheaf Y) :
    (supportedTrace j p).app F = clopenSupportToFinite j p F ≫ (finiteFlatTrace (j ≫ p)).hom.app F := by
  let f := j ≫ p
  let L := (supportedTrace j p).app F
  let R := clopenSupportToFinite j p F ≫ (finiteFlatTrace f).hom.app F
  have key (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) :
      (pt s).sheafFiber.map L = (pt s).sheafFiber.map R := by
    classical
    let S := (pt s).sheafFiber (A := Ab.{1})
    let e := clopenSupportToFinite j p F
    let : Finite (FibPt f s) := fibPt_finite
    let : Fintype (FibPt f s) := Fintype.ofFinite _
    have hL : S.map L = supportedWeightedStalkTrace j p s F := supportedTrace_stalk j p F s
    have hR : S.map ((finiteFlatTrace f).hom.app F) = weightedStalkTrace f s F (fibreWeight f s) :=
      traceOfLocal_stalk f F (locallyRealizesTrace_finiteFlat f F) s
    change S.map L = S.map (e ≫ (finiteFlatTrace f).hom.app F)
    rw [hL, supportedWeightedStalkTrace_eq_piece_sum, S.map_comp, hR, weightedStalkTrace,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Preadditive.comp_nsmul, clopenSupportToFinite_component]
  change L = R
  have hP := isConservative_pointSmallEtale_ulift (fun x : Y ↦ algPt Y x) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, default, algPt_default _ x⟩)
  apply (hP.jointlyFaithful (A := Ab.{1})).map_injective
  rintro ⟨_, ⟨x⟩⟩
  change (Point.ulift.{0, 1} (pt (algPt Y x))).sheafFiber.map L =
    (Point.ulift.{0, 1} (pt (algPt Y x))).sheafFiber.map R
  rw [← cancel_mono ((sheafFiberUliftIso _).hom.app _), NatTrans.naturality, NatTrans.naturality, key] <;> rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem qfTrace_openFiniteModel_clopen {U P Y : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j] [IsClosedImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (F : SmallEtaleAbelianSheaf Y) :
    (qfTrace (openFiniteModel j p)).app F =
      (openFiniteModelHigherZeroIso j p).hom.app ((PB (j ≫ p)).obj F) ≫
        (finiteFlatTrace (j ≫ p)).hom.app F := by
  rw [qfTrace_openFiniteModel_app, supportedTrace_clopen_finite]
  change _ = (_ ≫ _) ≫ _
  exact (Category.assoc _ _ _).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 4) for a finite model with open and closed section: the degree-zero trace is the finite flat trace -/
theorem _root_.solution {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j]
    (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (M : Ab.{1}) :
    (qfTraceConst (openFiniteModel j p)).app M =
      (openFiniteModelHigherZeroIso j p).hom.app (const U M) ≫
        (smallEtalePushforward (j ≫ p)).map (constIso (j ≫ p) M).inv ≫
        (finiteFlatTrace (j ≫ p)).hom.app (const Y M) := by
  have h1 := qfTraceConst_app (openFiniteModel j p) M
  have h2 := qfTrace_openFiniteModel_clopen j p (const Y M)
  have h3 := (openFiniteModelHigherZeroIso j p).hom.naturality (constIso (j ≫ p) M).inv
  rw [h1, h2, ← Category.assoc]
  erw [h3]
  rw [Category.assoc]

end WeilConjectures.Etale
end

end

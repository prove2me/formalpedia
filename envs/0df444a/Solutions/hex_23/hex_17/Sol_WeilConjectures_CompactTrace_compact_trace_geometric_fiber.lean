-- Prove2me | solution 1 for WeilConjectures.CompactTrace.compact_trace_geometric_fiber
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:34.975148+00:00
-- url     : https://prove2.me/submissions/f985b314-27cd-4106-a0ff-edcb5f4e1079

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_bd.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGeometric
import Definitions.hex_63.hex_5d.Def_WeilConjectures_TraceFormula_GlueCtfLineFibre
import Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_52.hex_88.Def_WeilConjectures_P1Proper_StrictDescentAllHeavy3
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Theorems.hex_ef.hex_79.Thm_WeilConjectures_CurveTrace_ConstantBaseChange_bcMap_const
import Theorems.hex_23.hex_6a.Thm_WeilConjectures_HigherDirectImage_Closed_bijective_res_i0_of_res
import Theorems.hex_e3.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_PhiBC_eq_res
import Theorems.hex_9b.hex_84.Thm_WeilConjectures_TraceFormula_Glue_canonicalBC_identity_closedPoint_isIso
import Theorems.hex_19.hex_d4.Thm_WeilConjectures_TraceFormula_Glue_finitePoint_bijective_res_fieldExtension
import Theorems.hex_61.hex_35.Thm_WeilConjectures_TraceFormula_Glue_finitePoint_stalk_isIso_of_bijective_PhiBC
import Theorems.hex_e3.hex_94.Thm_WeilConjectures_P1Proper_ElemFib_isTorsionSheaf_pushforward
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CompactTrace.compact_trace_geometric_fiber`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.IndEtalePresentation.etaleMorphismProperty WeilConjectures.Etale.IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private IndEtalePresentation.etaleMorphismProperty IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation
open private etaleMorphismProperty etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

private instance instSolutionAux1 : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux2 : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance instSolutionAux3 : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

end IndEtalePresentation

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux4 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux5 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux6 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux7 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux8 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.Henselization.S WeilConjectures.Etale.Henselization.algebra_S WeilConjectures.Etale.Henselization.commRing_S WeilConjectures.Etale.Henselization.idealJ WeilConjectures.Etale.Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private Henselization.S Henselization.algebra_S Henselization.commRing_S Henselization.idealJ Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair


universe u

variable {A C : Type u} [CommRing A] [CommRing C]

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization
open private S algebra_S commRing_S idealJ submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private instance instSolutionAux9 : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

end Criterion

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ConstantBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

theorem restrUnit_pullback {U X : Scheme.{0}} (i : U ⟶ X) [Etale i] (F : SmallEtaleAbelianSheaf X) :
    (restrAdj i).unit.app F ≫ (smallEtalePushforward i).map ((restrIsoPullback i).hom.app F) =
      (adj i).unit.app F :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ F

section Mate
variable {C Y : Scheme.{0}} {a : Y ⟶ C} [Etale a] {β : C ⟶ C} {β' : Y ⟶ Y} (H : IsPullback β' a a β)

theorem restrUnit_constIso (A : Ab.{1}) :
    (restrAdj a).unit.app (const C A) = can a A ≫ (smallEtalePushforward a).map (restrConstIso (a := a) A).hom := by
  have e : (restrAdj a).unit.app (const C A) ≫ (smallEtalePushforward a).map (restrConstIso (a := a) A).inv =
      can a A := by
    rw [Iso.symm_inv, Iso.trans_hom, Iso.app_hom, CategoryTheory.Functor.map_comp, ← Category.assoc,
      restrUnit_pullback]
    rfl
  rw [← e, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

end Mate

end WeilConjectures.CurveTrace.ConstantBaseChange
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.CurveTrace.ParallelComponents.Pasting
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {U X X' : Scheme.{0}} (j : U ⟶ X) [Etale j] (g : X' ⟶ X)

theorem shriekSiteIso_inv_eq_cartesian (W : SmallEtaleSite U) :
    (shriekSiteIso j g).inv.app W =
      (shriekCartesianSiteIso j g (pullback.fst j g) (pullback.snd j g)
        (IsPullback.of_hasPullback j g)).hom.app W := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · simp [shriekSiteIso, shriekCartesianSiteIso]
  · simp [shriekSiteIso, shriekCartesianSiteIso]

theorem restrPushforwardIso_eq_cartesian :
    restrPushforwardIso j g = restrCartesianPushforwardIso j g (pullback.fst j g) (pullback.snd j g)
      (IsPullback.of_hasPullback j g) := by
  apply Iso.ext
  ext G : 2
  apply Sheaf.hom_ext
  ext V : 1
  have hN : (shriekSiteIso j g).inv = (shriekCartesianSiteIso j g (pullback.fst j g)
      (pullback.snd j g) (IsPullback.of_hasPullback j g)).hom :=
    NatTrans.ext (funext (shriekSiteIso_inv_eq_cartesian j g))
  simp [restrPushforwardIso, restrCartesianPushforwardIso, Functor.sheafPushforwardContinuousComp',
    Functor.sheafPushforwardContinuousIso]
  rw [hN]

end WeilConjectures.CurveTrace.Twist
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Additivity

namespace WeilConjectures.TraceFormula.Glue

theorem strictResidueMap_point {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    (Spec.map (CommRingCat.ofHom (strictResidueMap s)) ≫
      HenselPair.specMk (IsLocalRing.maximalIdeal (OSh s))) ≫ ShStalk.tc s = s := by
  have h : Spec.map (CommRingCat.ofHom (strictResidueMap s)) ≫
      HenselPair.specMk (IsLocalRing.maximalIdeal (OSh s)) = HigherDirectImage.Sp.cPt s := by
    rw [← Spec.map_comp]
    rfl
  rw [h, HigherDirectImage.Sp.cPt_tc]

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
namespace WeilConjectures.TraceFormula.Glue
open WeilConjectures.TraceFormula.Proj WeilConjectures.HigherDirectImage.Curve
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem canonicalBC_spec_phiKap {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    Spec.map (CommRingCat.ofHom (phiKap s)) =
      HenselPair.specMk (IsLocalRing.maximalIdeal (OSh s)) ≫ tc s := by
  change Spec.map (CommRingCat.ofHom (algebraMap A (OSh s)) ≫
      CommRingCat.ofHom (IsLocalRing.residue (OSh s))) = _
  rw [Spec.map_comp, P1BaseChange.specMap_algebraMap_OSh]
  rfl

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
namespace WeilConjectures.TraceFormula.Glue
open WeilConjectures.TraceFormula.Proj WeilConjectures.HigherDirectImage.Curve
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem canonicalBC_strictResidueMap_kmap {A B : Type} [CommRing A] [CommRing B]
    (π : Spec (.of B) ⟶ Spec (.of A))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of B)) :
    (strictResidueMap t).comp (kmapG π t) = strictResidueMap (t ≫ π) := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  change strictResidueMap t (IsLocalRing.ResidueField.map (rho π t).hom
      (IsLocalRing.residue (OSh (t ≫ π)) a)) = _
  rw [IsLocalRing.ResidueField.map_residue]
  change (shToΩ t).hom ((rho π t).hom a) = (shToΩ (t ≫ π)).hom a
  exact congrArg (fun f : OSh (t ≫ π) ⟶ CommRingCat.of Ω ↦ f.hom a)
    (WeilConjectures.TraceFormula.Finiteness.rho_shToΩ π t)

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.TraceFormula.Finiteness ProLim CohPb

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem finitePoint_bijective_PhiBC_of_res
    {X Y X' Y' : Scheme.{0}} {g : X ⟶ Y} {π : Y' ⟶ Y}
    {g' : X' ⟶ Y'} {π' : X' ⟶ X} (H : IsPullback π' g' g π)
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y')
    (q : ℕ) (G : SmallEtaleAbelianSheaf X)
    (hRes : Function.Bijective (GabberAffine.res (phiY H s)
      ((smallEtalePullback (psh (s ≫ π) g)).obj G) q)) :
    Function.Bijective (PhiBC H s q G) := by
  have := isIso_thetaBC H s G
  have e : ⇑(PhiBC H s q G) =
      (fun z ↦ z.comp (Ext.mk₀ (asIso (thetaBC H s G)).hom) (add_zero q)) ∘
        ⇑(GabberAffine.res (phiY H s) ((smallEtalePullback (psh (s ≫ π) g)).obj G) q) ∘
          (fun w ↦ w.comp (Ext.mk₀ ((pstarIso (psh (s ≫ π) g)).app G).hom) (add_zero q)) :=
    funext (PhiBC_eq_res H s q G)
  rw [e]
  exact (CohPb.ext_postcomp_bijective _ q).comp
    (hRes.comp (CohPb.ext_postcomp_bijective _ q))

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.TraceFormula.Proj

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {Y Y' : Scheme.{0}} (π : Y' ⟶ Y)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Y')

theorem strict_residue_map_ring_square :
    rho π s' ≫ CommRingCat.ofHom (IsLocalRing.residue (OSh s')) =
      CommRingCat.ofHom (IsLocalRing.residue (OSh (s' ≫ π))) ≫
        CommRingCat.ofHom (kmapG π s') := by
  apply CommRingCat.hom_ext
  exact (IsLocalRing.ResidueField.map_comp_residue (rho π s').hom).symm

theorem strict_residue_map_square :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh s')))) ≫
        psi π s' =
      Spec.map (CommRingCat.ofHom (kmapG π s')) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh (s' ≫ π))))) := by
  change Spec.map (CommRingCat.ofHom (IsLocalRing.residue (OSh s'))) ≫
      Spec.map (rho π s') =
    Spec.map (CommRingCat.ofHom (kmapG π s')) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue (OSh (s' ≫ π))))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (strict_residue_map_ring_square π s')

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem finitePoint_phiY_closedFibre_square
    {X Y X' Y' : Scheme.{0}} {g : X ⟶ Y} {π : Y' ⟶ Y}
    {g' : X' ⟶ Y'} {π' : X' ⟶ X} (H : IsPullback π' g' g π)
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Y') :
    let s := s' ≫ π
    let q := pullback.snd g (tc s)
    let q' := pullback.snd g' (tc s')
    let i₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh s))))
    let i₀' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh s'))))
    let km := Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Proj.kmapG π s'))
    ∃ w : pullback q' i₀' ⟶ pullback q i₀,
      w ≫ pullback.fst q i₀ = pullback.fst q' i₀' ≫ phiY H s' ∧
      IsPullback w (pullback.snd q' i₀') (pullback.snd q i₀) km := by
  let s := s' ≫ π
  let q := pullback.snd g (tc s)
  let q' := pullback.snd g' (tc s')
  let i₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh s))))
  let i₀' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (OSh s'))))
  let km := Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Proj.kmapG π s'))
  let i := pullback.fst q i₀
  let r := pullback.snd q i₀
  let i' := pullback.fst q' i₀'
  let r' := pullback.snd q' i₀'
  let φ := phiY H s'
  have hφ : φ ≫ q = q' ≫ psi π s' := phiY_snd H s'
  have hpsi : i₀' ≫ psi π s' = km ≫ i₀ := strict_residue_map_square π s'
  let w : pullback q' i₀' ⟶ pullback q i₀ :=
    pullback.lift (i' ≫ φ) (r' ≫ km) (by
      simp only [Category.assoc]
      rw [hφ, ← Category.assoc i' q', pullback.condition, Category.assoc, hpsi])
  have hw : w ≫ i = i' ≫ φ := pullback.lift_fst _ _ _
  have hw' : w ≫ r = r' ≫ km := pullback.lift_snd _ _ _
  have hZ : IsPullback i r q i₀ := IsPullback.of_hasPullback q i₀
  have hZ' : IsPullback i' r' q' i₀' := IsPullback.of_hasPullback q' i₀'
  have hout : IsPullback (w ≫ i) r' q (km ≫ i₀) := by
    rw [hw, ← hpsi]
    exact hZ'.paste_horiz (isPullback_phiY H s')
  exact ⟨w, hw, IsPullback.of_right hout hw' hZ⟩

end WeilConjectures.TraceFormula.Glue
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.TraceFormula.Glue
open WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.Proj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem res_bijective_of_closed_square
    {X X' Z Z' : Scheme.{0}} (φ : X' ⟶ X) (i : Z ⟶ X) (i' : Z' ⟶ X') (w : Z' ⟶ Z)
    (hcomm : w ≫ i = i' ≫ φ) (F : SmallEtaleAbelianSheaf X) (q : ℕ)
    (hi : Function.Bijective (GabberAffine.res i F q))
    (hw : Function.Bijective (GabberAffine.res w ((smallEtalePullback i).obj F) q))
    (hi' : Function.Bijective (GabberAffine.res i' ((smallEtalePullback φ).obj F) q)) :
    Function.Bijective (GabberAffine.res φ F q) := by
  have hc : Function.Bijective (GabberAffine.res (w ≫ i) F q) :=
    (bijective_res_iff_comp_right w i F q hi).1 hw
  rw [hcomm] at hc
  exact (bijective_res_iff_comp_left i' φ F q hi').2 hc

theorem good_of_closed_square
    {X X' Z Z' : Scheme.{0}} [CompactSpace X'] [QuasiSeparatedSpace X']
    (φ : X' ⟶ X) (i : Z ⟶ X) (i' : Z' ⟶ X') (w : Z' ⟶ Z)
    (hcomm : w ≫ i = i' ≫ φ) (hi : Good i) (hi' : Good i')
    (hw : ∀ (F : SmallEtaleAbelianSheaf Z) (q : ℕ), Function.Bijective (GabberAffine.res w F q)) :
    Good φ := by
  intro F hF q
  have hFφ : HenselPair.IsTorsionSheaf ((smallEtalePullback φ).obj F) :=
    P1BaseChange.isTorsionSheaf_pullback φ hF
  exact res_bijective_of_closed_square φ i i' w hcomm F q
    (hi F hF q) (hw _ q) (hi' _ hFφ q)

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.TraceFK (higherGlobalSectionHom)
open WeilConjectures.HigherDirectImage.Sp (tP)
namespace WeilConjectures.CompactTrace

universe u v w z

private instance shriek_additive {X Y : Scheme.{0}} (j : X ⟶ Y) [hj : Etale j] :
    (shriek j).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

private theorem functor_killed {C : Type u} {E : Type v}
    [hC : Category.{w} C] [hE : Category.{z} E] [hPC : Preadditive C] [hPE : Preadditive E]
    (L : C ⥤ E) [hL : L.Additive] {G : C} {n : ℕ} (h : n • 𝟙 G = 0) :
    n • 𝟙 (L.obj G) = 0 := by
  rw [← L.map_id, ← Functor.map_nsmul, h, L.map_zero]

private theorem sheaf_nsmul_apply {X : Scheme.{0}} {F G : SmallEtaleAbelianSheaf X}
    (f : F ⟶ G) (n : ℕ) (V : X.Etaleᵒᵖ) (x : ToType (F.obj.obj V)) :
    (n • f).hom.app V x = n • f.hom.app V x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Sheaf.Hom.add_app, AddCommGrpCat.hom_add_apply, ih, succ_nsmul]

private theorem torsion_of_killed {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X)
    (n : ℕ) (hn : 0 < n) (h : n • 𝟙 F = 0) : HenselPair.IsTorsionSheaf F := by
  intro V x
  refine ⟨⊤, (Scheme.smallEtaleTopology X).top_mem V, ?_⟩
  intro W f hf
  refine ⟨n, hn, ?_⟩
  have he := congrArg (fun k : F ⟶ F => k.hom.app (op W) (F.obj.map f.op x)) h
  change (n • 𝟙 F).hom.app (op W) (F.obj.map f.op x) = 0 at he
  rw [sheaf_nsmul_apply] at he
  exact he

private def cohomology_iso {X : Scheme.{0}} {F G : SmallEtaleAbelianSheaf X}
    (e : F ≅ G) (q : ℕ) : F.H q ≃+ G.H q where
  toFun := Sheaf.H.map e.hom q
  invFun := Sheaf.H.map e.inv q
  left_inv x := by
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv x := by
    rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' := map_add _

private theorem cohomology_iso_apply {X : Scheme.{0}} {F G : SmallEtaleAbelianSheaf X}
    (e : F ≅ G) (q : ℕ) (x : F.H q) :
    cohomology_iso e q x = Sheaf.H.map e.hom q x := rfl

private theorem cohomology_square {X : Scheme.{0}}
    {F G F1 G1 : SmallEtaleAbelianSheaf X} (eF : F ≅ F1) (eG : G ≅ G1)
    (b : F ⟶ G) (b1 : F1 ⟶ G1) (hb : b ≫ eG.hom = eF.hom ≫ b1)
    (q : ℕ) (x : F.H q) :
    cohomology_iso eG q (Sheaf.H.map b q x) =
      Sheaf.H.map b1 q (cohomology_iso eF q x) := by
  rw [cohomology_iso_apply, cohomology_iso_apply,
    ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, hb]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem mate_site_gen {U W Y U' V : Scheme.{0}} {j : U ⟶ W} {g : Y ⟶ W}
    {u : U' ⟶ U} {j' : U' ⟶ Y} (h : IsPullback u j' j g) (v : V ⟶ W) :
    ((IsPullback.of_hasPullback (pullback.snd v j) u).paste_vert h).isoPullback.hom ≫
      pullback.lift (pullback.fst _ g ≫ pullback.fst v j) (pullback.snd _ g) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, Category.assoc]
        exact pullback.condition) =
    bcTauLeft h.flip v ≫ pullback.fst (pullback.snd v g) j' := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc,
      bcTauLeft_fst_fst]
  · simp only [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd,
      bcTauLeft_fst_snd]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem restrCart_mate_gen {U W Y U' : Scheme.{0}} {j : U ⟶ W} [hj : Etale j]
    {g : Y ⟶ W} {u : U' ⟶ U} {j' : U' ⟶ Y} [hj' : Etale j'] (h : IsPullback u j' j g)
    (N : SmallEtaleAbelianSheaf Y) :
    (restrAdj j).unit.app ((smallEtalePushforward g).obj N) ≫
        (smallEtalePushforward j).map
          ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso
            j g u j' h).hom.app N) =
      (smallEtalePushforward g).map ((restrAdj j').unit.app N) ≫
        (bcTheta h.flip).app ((restr j').obj N) := by
  ext V : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, push_map_app,
    WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_hom_app]
  erw [bcTheta_app]
  change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso,
    NatIso.ofComponents_hom_app, etaleMap_map_left, smallEtaleBaseChange, bcTau, etaleMapAdj]
  simp only [MorphismProperty.Over.isoMk_hom_left]
  dsimp only [MorphismProperty.Over.homMk]
  exact mate_site_gen h (unop V).hom

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem can_theta_gen {U W Y U' : Scheme.{0}} {j : U ⟶ W} {g : Y ⟶ W}
    {u : U' ⟶ U} {j' : U' ⟶ Y} (h : IsPullback u j' j g) (A : Ab.{1}) :
    WeilConjectures.CurveTrace.ConstantBaseChange.can g A ≫
        (smallEtalePushforward g).map (WeilConjectures.CurveTrace.ConstantBaseChange.can j' A) ≫
        (bcTheta h.flip).app (const U' A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can j A ≫
        (smallEtalePushforward j).map (WeilConjectures.CurveTrace.ConstantBaseChange.can u A) := by
  have t := bcMap_transpose h.flip (const Y A)
  have nθ := (bcTheta h.flip).naturality (constIso j' A).hom
  have nu := (smallEtalePullbackPushforwardAdjunction j).unit.naturality
    (WeilConjectures.CurveTrace.ConstantBaseChange.can g A)
  have bc := congrArg (fun z => (smallEtalePushforward j).map z)
    (WeilConjectures.CurveTrace.ConstantBaseChange.bcMap_const h.flip A)
  simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, Functor.comp_map, Functor.id_map,
    Functor.id_obj, CategoryTheory.Functor.map_comp, Category.assoc] at t nθ nu bc ⊢
  rw [nθ, reassoc_of% t, reassoc_of% nu, bc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem restr_can_cart_gen {U W Y U' : Scheme.{0}} {j : U ⟶ W} [hj : Etale j]
    {g : Y ⟶ W} {u : U' ⟶ U} {j' : U' ⟶ Y} [hj' : Etale j'] (h : IsPullback u j' j g)
    (A : Ab.{1}) :
    (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j) A).hom ≫
        (restr j).map (WeilConjectures.CurveTrace.ConstantBaseChange.can g A) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso
          j g u j' h).hom.app (const Y A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can u A ≫ (smallEtalePushforward u).map
        (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j') A).hom := by
  rw [← cancel_epi (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j) A).inv,
    Iso.inv_hom_id_assoc]
  apply ((restrAdj j).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  have u1 := (restrAdj j).unit.naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can g A)
  have m := restrCart_mate_gen h (const Y A)
  have hη := WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_constIso (a := j') A
  have hηj := WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_constIso (a := j) A
  have hη' : (restrAdj j).unit.app (const W A) ≫ (smallEtalePushforward j).map
      (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j) A).inv =
      WeilConjectures.CurveTrace.ConstantBaseChange.can j A := by
    rw [hηj, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have nθ := (bcTheta h.flip).naturality
    (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := j') A).hom
  have gf := can_theta_gen h A
  have hηβ := congrArg (fun z => (smallEtalePushforward g).map z) hη
  simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, Functor.comp_map, Functor.id_map,
    Functor.id_obj, CategoryTheory.Functor.map_comp, Category.assoc] at u1 m hη' nθ gf hηβ ⊢
  rw [← reassoc_of% u1, m, hηβ, Category.assoc, Category.assoc, nθ, reassoc_of% gf,
    reassoc_of% hη']

private theorem counit_base_change_abstract {CU CW CY CU' : Type*} [Category* CU]
    [Category* CW] [Category* CY] [Category* CU']
    {jS : CU ⥤ CW} {jR : CW ⥤ CU} (aj : jS ⊣ jR)
    {gP : CW ⥤ CY} {gF : CY ⥤ CW} (ag : gP ⊣ gF)
    {uP : CU ⥤ CU'} {uF : CU' ⥤ CU} (au : uP ⊣ uF)
    {j'S : CU' ⥤ CY} {j'R : CY ⥤ CU'} (aj' : j'S ⊣ j'R)
    (ρ : gF ⋙ jR ≅ j'R ⋙ uF)
    {cU : CU} {cW : CW} {cY : CY} {cU' : CU'}
    (E : cU ⟶ jR.obj cW) (E' : cU' ⟶ j'R.obj cY) (κ : gP.obj cW ⟶ cY) (κ' : uP.obj cU ⟶ cU')
    (hD : E ≫ jR.map (ag.unit.app cW ≫ gF.map κ) ≫ ρ.hom.app cY =
      (au.unit.app cU ≫ uF.map κ') ≫ uF.map E') :
    gP.map (jS.map E ≫ aj.counit.app cW) ≫ κ =
      ((aj.comp ag).leftAdjointUniq ((au.comp aj').ofNatIsoRight ρ.symm)).hom.app cU ≫
        j'S.map κ' ≫ j'S.map E' ≫ aj'.counit.app cY := by
  have hL : ((aj.comp ag).homEquiv cU cY) (gP.map (jS.map E ≫ aj.counit.app cW) ≫ κ) =
      E ≫ jR.map (ag.unit.app cW ≫ gF.map κ) := by
    simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
    rw [ag.homEquiv_naturality_left, Category.assoc, aj.homEquiv_naturality_left,
      aj.homEquiv_naturality_right, aj.homEquiv_unit, aj.right_triangle_components,
      Category.id_comp, ag.homEquiv_unit]
    rfl
  have hR : ((aj.comp ag).homEquiv cU cY)
      (((aj.comp ag).leftAdjointUniq ((au.comp aj').ofNatIsoRight ρ.symm)).hom.app cU ≫
        j'S.map κ' ≫ j'S.map E' ≫ aj'.counit.app cY) =
      (au.homEquiv _ _) (κ' ≫ E') ≫ ρ.inv.app cY := by
    rw [(aj.comp ag).homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      ← ((au.comp aj').ofNatIsoRight ρ.symm).homEquiv_unit,
      Adjunction.homEquiv_ofNatIsoRight_apply]
    simp only [Adjunction.comp_homEquiv, Equiv.trans_apply, Iso.symm_hom]
    rw [aj'.homEquiv_naturality_left, aj'.homEquiv_naturality_left, aj'.homEquiv_unit,
      aj'.right_triangle_components, Category.comp_id]
  apply ((aj.comp ag).homEquiv cU cY).injective
  rw [hL, hR, ← cancel_mono (ρ.hom.app cY)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [hD, au.homEquiv_unit, CategoryTheory.Functor.map_comp, Category.assoc]
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem constant_trace_base_change {U W Y : Scheme.{0}}
    (j : U ⟶ W) [hj : Etale j] (g : Y ⟶ W) (Lambda : Ab.{1}) :
    (smallEtalePullback g).map (etaleAug j Lambda) ≫ (constIso g Lambda).hom =
      ((shriekBaseChangeIso j g).app (const U Lambda)).hom ≫
        (shriek (pullback.snd j g)).map (constIso (pullback.fst j g) Lambda).hom ≫
          etaleAug (pullback.snd j g) Lambda := by
  have hD := restr_can_cart_gen (IsPullback.of_hasPullback j g) Lambda
  rw [← WeilConjectures.CurveTrace.Twist.restrPushforwardIso_eq_cartesian] at hD
  exact counit_base_change_abstract (shriekAdj j) (smallEtalePullbackPushforwardAdjunction g)
    (smallEtalePullbackPushforwardAdjunction (pullback.fst j g)) (shriekAdj (pullback.snd j g))
    (restrPushforwardIso j g)
    (((restrIsoPullback j).app (const W Lambda) ≪≫ constIso j Lambda).inv)
    (((restrIsoPullback (pullback.snd j g)).app (const Y Lambda) ≪≫
      constIso (pullback.snd j g) Lambda).inv)
    (constIso g Lambda).hom (constIso (pullback.fst j g) Lambda).hom hD

private theorem supported_trace_base_change {U W P Y : Scheme.{0}}
    (a : W ⟶ P) [ha : Etale a] (j : U ⟶ W) [hj : Etale j]
    (g : Y ⟶ P) (Lambda : Ab.{1}) :
    (smallEtalePullback g).map (supportedTrace a j Lambda) ≫
        (targetFiberIso a g Lambda).hom =
      (sourceFiberIso a j g Lambda).hom ≫ fiberTrace a j g Lambda := by
  have hn : (smallEtalePullback g).map ((shriek a).map (etaleAug j Lambda)) ≫
      ((shriekBaseChangeIso a g).app (const W Lambda)).hom =
      ((shriekBaseChangeIso a g).app ((shriek j).obj (const U Lambda))).hom ≫
        (shriek (pullback.snd a g)).map
          ((smallEtalePullback (pullback.fst a g)).map (etaleAug j Lambda)) :=
    (shriekBaseChangeIso a g).hom.naturality (etaleAug j Lambda)
  have hjn := constant_trace_base_change j (pullback.fst a g) Lambda
  change (smallEtalePullback g).map ((shriek a).map (etaleAug j Lambda)) ≫
      ((shriekBaseChangeIso a g).app (const W Lambda)).hom ≫
        (shriek (pullback.snd a g)).map (constIso (pullback.fst a g) Lambda).hom =
    (((shriekBaseChangeIso a g).app ((shriek j).obj (const U Lambda))).hom ≫
      (shriek (pullback.snd a g)).map
        (((shriekBaseChangeIso j (pullback.fst a g)).app (const U Lambda)).hom ≫
          (shriek (pullback.snd j (pullback.fst a g))).map
            (constIso (pullback.fst j (pullback.fst a g)) Lambda).hom)) ≫
      (shriek (pullback.snd a g)).map (etaleAug (pullback.snd j (pullback.fst a g)) Lambda)
  rw [reassoc_of% hn, ← (shriek (pullback.snd a g)).map_comp, hjn, Category.assoc,
    ← (shriek (pullback.snd a g)).map_comp, Category.assoc]

private theorem cohomology_to_stalk_bijective {Omega : Type} [hOmega : Field Omega]
    [hClosed : IsSepClosed Omega] {Y : Scheme.{0}}
    (c : Y ⟶ Spec (.of Omega)) (q : ℕ) (F : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (cohomologyToStalk c q F) := by
  have := WeilConjectures.PoincareDuality.TraceFK.isIso_germ_topEtale_id (K := Omega)
    ((higherDirectImage c q).obj F).obj
  exact (ConcreteCategory.bijective_of_isIso
    ((Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber (topEtale _)
      (tP (𝟙 (Spec (.of Omega)))) ((higherDirectImage c q).obj F).obj)).comp
    ((WeilConjectures.PoincareDuality.TraceFK.bijective_higherGlobalSection_sepClosed c q F).comp
      (extTopEquiv F q).symm.bijective)

private theorem cohomology_to_stalk_natural {Omega : Type} [hOmega : Field Omega]
    [hClosed : IsSepClosed Omega] {Y : Scheme.{0}}
    (c : Y ⟶ Spec (.of Omega)) (q : ℕ) {F G : SmallEtaleAbelianSheaf Y}
    (a : F ⟶ G) (x : F.H q) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber.map
        ((higherDirectImage c q).map a) (cohomologyToStalk c q F x) =
      cohomologyToStalk c q G (Sheaf.H.map a q x) := by
  have hn := (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber_naturality_apply
    ((higherDirectImage c q).map a).hom (topEtale _) (tP (𝟙 (Spec (.of Omega))))
    (higherGlobalSectionHom c q F ((extTopEquiv F q).symm x))
  have he : (extTopEquiv G q).symm (Sheaf.H.map a q x) =
      ((extTopEquiv F q).symm x).comp (Ext.mk₀ a) (add_zero q) := by
    change (Ext.mk₀ _).comp (x.comp (Ext.mk₀ a) (add_zero q)) (zero_add q) = _
    exact (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add q)).symm
  exact hn.trans (congrArg
    (fun v => (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber (topEtale _)
      (tP (𝟙 (Spec (.of Omega)))) ((higherDirectImage c q).obj G).obj v)
    ((WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_coefficient c q a
      ((extTopEquiv F q).symm x)).trans
      (congrArg (higherGlobalSectionHom c q G) he.symm)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem stalkBaseChange_bijective
    {A : Type} [hA : CommRing A] (D : ElemFibData A)
    (K : Type) [hK : Field K] [hPerfect : PerfectField K]
    [hAlgebra : Algebra K A] [hFiniteType : Algebra.FiniteType K A]
    {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ Spec (.of A))
    (hs : ∀ y : Omega, ∃ p : Polynomial A, p.map (Spec.preimage s).hom ≠ 0 ∧
      (p.map (Spec.preimage s).hom).eval y = 0) (q : ℕ)
    (G : SmallEtaleAbelianSheaf D.X) (hG : HenselPair.IsTorsionSheaf G) :
    Function.Bijective (stalkBaseChange D.f s q G) := by
  have hNoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A

  have hφ : (WeilConjectures.TraceFormula.Glue.strictResidueMap (𝟙 (Spec (.of Omega)) ≫ s)).comp
      (WeilConjectures.HigherDirectImage.Curve.phiKap (𝟙 (Spec (.of Omega)) ≫ s)) =
      (Spec.preimage s).hom := by
    as_aux_lemma =>
      have h1 : Spec.map (CommRingCat.ofHom
          ((WeilConjectures.TraceFormula.Glue.strictResidueMap (𝟙 (Spec (.of Omega)) ≫ s)).comp
            (WeilConjectures.HigherDirectImage.Curve.phiKap (𝟙 (Spec (.of Omega)) ≫ s)))) = s := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp,
          WeilConjectures.TraceFormula.Glue.canonicalBC_spec_phiKap, ← Category.assoc,
          WeilConjectures.TraceFormula.Glue.strictResidueMap_point, Category.id_comp]
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective (h1.trans (Spec.map_preimage s).symm))
  let := (WeilConjectures.TraceFormula.Proj.kmapG s (𝟙 (Spec (.of Omega)))).toAlgebra
  have hkalg : Algebra.IsAlgebraic
      (WeilConjectures.TraceFormula.Proj.kG (𝟙 (Spec (.of Omega)) ≫ s))
      (WeilConjectures.TraceFormula.Proj.kG (𝟙 (Spec (.of Omega)))) := by
    as_aux_lemma =>
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨p, hp, hpy⟩ :=
        hs (WeilConjectures.TraceFormula.Glue.strictResidueMap (𝟙 (Spec (.of Omega))) y)
      refine ⟨p.map (WeilConjectures.HigherDirectImage.Curve.phiKap (𝟙 (Spec (.of Omega)) ≫ s)), ?_, ?_⟩
      · intro h0
        apply hp
        rw [← hφ, ← Polynomial.map_map, h0, Polynomial.map_zero]
      · apply (WeilConjectures.TraceFormula.Glue.strictResidueMap (𝟙 (Spec (.of Omega)))).injective
        rw [map_zero, Polynomial.aeval_def, RingHom.algebraMap_toAlgebra, Polynomial.hom_eval₂,
          WeilConjectures.TraceFormula.Glue.canonicalBC_strictResidueMap_kmap,
          Polynomial.eval₂_eq_eval_map, Polynomial.map_map, hφ]
        exact hpy

  obtain ⟨w, hw, hsqw⟩ := WeilConjectures.TraceFormula.Glue.finitePoint_phiY_closedFibre_square
    (IsPullback.of_hasPullback D.f s) (𝟙 (Spec (.of Omega)))
  have hres_w : ∀ F (n : ℕ), Function.Bijective (GabberAffine.res w F n) :=
    fun F n ↦ WeilConjectures.TraceFormula.Glue.finitePoint_bijective_res_fieldExtension
      (WeilConjectures.TraceFormula.Proj.kG (𝟙 (Spec (.of Omega)) ≫ s))
      (WeilConjectures.TraceFormula.Proj.kG (𝟙 (Spec (.of Omega)))) hsqw F n

  have hiso : IsIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (OSh (𝟙 (Spec (.of Omega)))))))) :=
    WeilConjectures.TraceFormula.Glue.canonicalBC_identity_closedPoint_isIso Omega
  have hi' : WeilConjectures.TraceFormula.Proj.Good (pullback.fst
      (pullback.snd (pullback.snd D.f s) (ShStalk.tc (𝟙 (Spec (.of Omega)))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (OSh (𝟙 (Spec (.of Omega))))))))) := by
    as_aux_lemma =>
      intro F _ n
      exact P1BaseChange.bijective_res_of_isIso _ F n

  have hi : WeilConjectures.TraceFormula.Proj.Good (pullback.fst
      (pullback.snd D.f (ShStalk.tc (𝟙 (Spec (.of Omega)) ≫ s)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (OSh (𝟙 (Spec (.of Omega)) ≫ s))))))) := by
    as_aux_lemma =>
      intro F hF n
      have hsq : IsPullback
          (i0 D (𝟙 (Spec (.of Omega)) ≫ s) ≫ (yshIsoXO D (𝟙 (Spec (.of Omega)) ≫ s)).hom)
          (π0 D (𝟙 (Spec (.of Omega)) ≫ s) ≫ WeilConjectures.ProjLine.P1.π _)
          (pullback.snd D.f (ShStalk.tc (𝟙 (Spec (.of Omega)) ≫ s)))
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (IsLocalRing.maximalIdeal (OSh (𝟙 (Spec (.of Omega)) ≫ s)))))) :=
        (isPullback_X0 D (𝟙 (Spec (.of Omega)) ≫ s)).of_iso (Iso.refl _)
          (yshIsoXO D (𝟙 (Spec (.of Omega)) ≫ s)) (Iso.refl _) (Iso.refl _)
          (by simp only [Iso.refl_hom, Category.id_comp])
          (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
          (by
            rw [Iso.refl_hom, Category.comp_id]
            exact ((isPullback_XO D (𝟙 (Spec (.of Omega)) ≫ s)).isoPullback_hom_snd).symm)
          (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
            Ideal.Quotient.algebraMap_eq])
      rw [WeilConjectures.TraceFormula.Finiteness.bijective_res_iff_comp_left hsq.isoPullback.hom _ F n
          (P1BaseChange.bijective_res_of_isIso _ _ n), hsq.isoPullback_hom_fst,
        ← WeilConjectures.TraceFormula.Finiteness.bijective_res_iff_comp_right
          (i0 D (𝟙 (Spec (.of Omega)) ≫ s)) (yshIsoXO D (𝟙 (Spec (.of Omega)) ≫ s)).hom F n
          (P1BaseChange.bijective_res_of_isIso _ F n)]
      exact WeilConjectures.HigherDirectImage.Closed.bijective_res_i0_of_res D _ n _
        (WeilConjectures.P1Proper.Assembly.bijective_res_P1_of_esurj
          (WeilConjectures.P1Proper.StrictDescent.esurj0A48_OSh_all
            (s := 𝟙 (Spec (.of Omega)) ≫ s) K) n _
          (isTorsionSheaf_pushforward _ (P1BaseChange.isTorsionSheaf_pullback _ hF)))

  have hX' : CompactSpace (ShStalk.Ysh (𝟙 (Spec (.of Omega))) (pullback.snd D.f s)) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd (pullback.snd D.f s) (ShStalk.tc (𝟙 (Spec (.of Omega)))))
  have hX'' : QuasiSeparatedSpace (ShStalk.Ysh (𝟙 (Spec (.of Omega))) (pullback.snd D.f s)) :=
    quasiSeparatedSpace_of_quasiSeparated
      (pullback.snd (pullback.snd D.f s) (ShStalk.tc (𝟙 (Spec (.of Omega)))))
  have hY : CompactSpace (ShStalk.Ysh (𝟙 (Spec (.of Omega)) ≫ s) D.f) :=
    QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd D.f (ShStalk.tc (𝟙 (Spec (.of Omega)) ≫ s)))
  have hY' : QuasiSeparatedSpace (ShStalk.Ysh (𝟙 (Spec (.of Omega)) ≫ s) D.f) :=
    quasiSeparatedSpace_of_quasiSeparated
      (pullback.snd D.f (ShStalk.tc (𝟙 (Spec (.of Omega)) ≫ s)))
  have hGood : WeilConjectures.TraceFormula.Proj.Good
      (ShStalk.phiY (IsPullback.of_hasPullback D.f s) (𝟙 (Spec (.of Omega)))) := by
    as_aux_lemma =>
      exact WeilConjectures.TraceFormula.Glue.good_of_closed_square _ _ _ w hw hi hi' hres_w
  have hRes := hGood _
    (P1BaseChange.isTorsionSheaf_pullback (ShStalk.psh (𝟙 (Spec (.of Omega)) ≫ s) D.f) hG) q
  have hI : IsIso ((Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber (A := Ab.{1}).map
      ((higherDirectImageBaseChangeNat (IsPullback.of_hasPullback D.f s) q).app G)) := by
    as_aux_lemma =>
      exact WeilConjectures.TraceFormula.Glue.finitePoint_stalk_isIso_of_bijective_PhiBC
          (IsPullback.of_hasPullback D.f s) _ q G
          (WeilConjectures.TraceFormula.Glue.finitePoint_bijective_PhiBC_of_res
            (IsPullback.of_hasPullback D.f s) _ q G hRes)
  have hB : IsIso (stalkBaseChange D.f s q G) := by
    as_aux_lemma =>
      simp only [stalkBaseChange, stalkBaseChangeNat, NatTrans.comp_app, Functor.whiskerLeft_app,
        Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
        Category.id_comp, Category.comp_id]
      infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem geometric_comparison_exists
    {A : Type} [hA : CommRing A] (D : ElemFibData A)
    (K : Type) [hK : Field K] [hPerfect : PerfectField K]
    [hAlgebra : Algebra K A] [hFiniteType : Algebra.FiniteType K A]
    {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ Spec (.of A))
    (hs : ∀ y : Omega, ∃ p : Polynomial A, p.map (Spec.preimage s).hom ≠ 0 ∧
      (p.map (Spec.preimage s).hom).eval y = 0) (q : ℕ)
    (G : SmallEtaleAbelianSheaf D.X) (hG : HenselPair.IsTorsionSheaf G) :
    ∃ e : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage D.f q).obj G)) ≃+
      SmallEtaleCohomology (pullback D.f s)
        ((smallEtalePullback (pullback.fst D.f s)).obj G) q,
      ∀ y, cohomologyToStalk (pullback.snd D.f s) q _ (e y) =
        stalkBaseChange D.f s q G y := by
  have hS := stalkBaseChange_bijective D K s hs q G hG
  have hC := cohomology_to_stalk_bijective (pullback.snd D.f s) q
    ((smallEtalePullback (pullback.fst D.f s)).obj G)
  refine ⟨(AddEquiv.ofBijective (stalkBaseChange D.f s q G).hom hS).trans
    (AddEquiv.ofBijective _ hC).symm, fun y => ?_⟩
  exact (AddEquiv.ofBijective _ hC).apply_symm_apply _

/-- Reading the compactly supported trace on the geometric fibre -/
theorem _root_.solution
    {A : Type} [hA : CommRing A] (D : ElemFibData A)
    (K : Type) [hK : Field K] [hPerfect : PerfectField K]
    [hAlgebra : Algebra K A] [hFiniteType : Algebra.FiniteType K A]
    {W U : Scheme.{0}} (a : W ⟶ D.X) [hOpen : IsOpenImmersion a]
    (j : U ⟶ W) [hEtale : Etale j] [hSeparated : IsSeparated j]
    [hQuasiCompact : QuasiCompact j]
    {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ Spec (.of A))
    (hs : ∀ y : Omega, ∃ p : Polynomial A, p.map (Spec.preimage s).hom ≠ 0 ∧
      (p.map (Spec.preimage s).hom).eval y = 0) (q : ℕ)
    (Lambda : Ab.{1}) (n : ℕ) (hn : 0 < n) (hLambda : n • 𝟙 Lambda = 0) :
    ∃ eU : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage D.f q).obj (sourceCoefficient a j Lambda))) ≃+
        SmallEtaleCohomology (pullback D.f s)
          (sourceFiberCoefficient a j (pullback.fst D.f s) Lambda) q,
    ∃ eF : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
        ((higherDirectImage D.f q).obj (targetCoefficient a Lambda))) ≃+
        SmallEtaleCohomology (pullback D.f s)
          (targetFiberCoefficient a (pullback.fst D.f s) Lambda) q,
      (∀ y, cohomologyToStalk (pullback.snd D.f s) q _
          (Sheaf.H.map (sourceFiberIso a j (pullback.fst D.f s) Lambda).inv q (eU y)) =
        stalkBaseChange D.f s q (sourceCoefficient a j Lambda) y) ∧
      (∀ y, cohomologyToStalk (pullback.snd D.f s) q _
          (Sheaf.H.map (targetFiberIso a (pullback.fst D.f s) Lambda).inv q (eF y)) =
        stalkBaseChange D.f s q (targetCoefficient a Lambda) y) ∧
      (∀ y, eF (stalkTrace a j D.f s q Lambda y) =
        Sheaf.H.map (fiberTrace a j (pullback.fst D.f s) Lambda) q (eU y)) := by
  classical
  have hU : n • 𝟙 (const U Lambda) = 0 :=
    functor_killed (constantSheaf (smallEtaleSiteTopology U) Ab.{1}) hLambda
  have hW : n • 𝟙 (const W Lambda) = 0 :=
    functor_killed (constantSheaf (smallEtaleSiteTopology W) Ab.{1}) hLambda
  have hSource : HenselPair.IsTorsionSheaf (sourceCoefficient a j Lambda) :=
    torsion_of_killed _ n hn (functor_killed (shriek a) (functor_killed (shriek j) hU))
  have hTarget : HenselPair.IsTorsionSheaf (targetCoefficient a Lambda) :=
    torsion_of_killed _ n hn (functor_killed (shriek a) hW)
  obtain ⟨eG, heG⟩ := geometric_comparison_exists D K s hs q (sourceCoefficient a j Lambda) hSource
  obtain ⟨eH, heH⟩ := geometric_comparison_exists D K s hs q (targetCoefficient a Lambda) hTarget
  have hProper : ∀ y, eH (stalkTrace a j D.f s q Lambda y) =
      Sheaf.H.map ((smallEtalePullback (pullback.fst D.f s)).map (supportedTrace a j Lambda)) q
        (eG y) := by
    intro y
    apply (cohomology_to_stalk_bijective (pullback.snd D.f s) q _).1
    rw [heH, ← cohomology_to_stalk_natural, heG]
    exact ConcreteCategory.congr_hom
      ((stalkBaseChangeNat D.f s q).naturality (supportedTrace a j Lambda)) y
  refine ⟨eG.trans (cohomology_iso (sourceFiberIso a j (pullback.fst D.f s) Lambda) q),
    eH.trans (cohomology_iso (targetFiberIso a (pullback.fst D.f s) Lambda) q), ?_, ?_, ?_⟩
  · intro y
    rw [AddEquiv.trans_apply, cohomology_iso_apply, ← Sheaf.H.map_comp_apply, Iso.hom_inv_id,
      Sheaf.H.map_id_apply]
    exact heG y
  · intro y
    rw [AddEquiv.trans_apply, cohomology_iso_apply, ← Sheaf.H.map_comp_apply, Iso.hom_inv_id,
      Sheaf.H.map_id_apply]
    exact heH y
  · intro y
    rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hProper]
    exact cohomology_square _ _ _ _
      (supported_trace_base_change a j (pullback.fst D.f s) Lambda) q (eG y)

end WeilConjectures.CompactTrace
end

end

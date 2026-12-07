-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.bijective_res_phiY_const_two
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:37.732277+00:00
-- url     : https://prove2.me/submissions/6fbe4e97-6a65-41df-94c7-c839d5ca942b

import Mathlib
import Definitions.hex_2e.hex_f7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineStalkRestriction
import Definitions.hex_a4.hex_b5.Def_WeilConjectures_P1Proper_StalkClosedHeavy1
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Theorems.hex_cb.hex_88.Thm_WeilConjectures_TraceFormula_Proj_yshIsoW_phiY
import Theorems.hex_08.hex_a0.Thm_WeilConjectures_PoincareDuality_TraceFK_bijective_res_projectiveLine_const_two_sepClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.bijective_res_phiY_const_two`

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

open private WeilConjectures.PoincareDuality.TraceFK.constZN_torsion from Definitions.hex_2e.hex_f7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineStalkRestriction

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.Etale.GabberAffine WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale.ProperBaseChange (bijective_res_of_iso)
open WeilConjectures.P1Proper
open WeilConjectures.P1Proper.Torsor0A5G

namespace WeilConjectures.PoincareDuality.TraceFK
open private constZN_torsion from Definitions.hex_2e.hex_f7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineStalkRestriction

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Restriction to the closed fibre for constant coefficients in degree two -/
theorem _root_.solution {W Y W' Y' : Scheme.{0}}
    {f : Y ⟶ W} {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ}
    (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c) [QuasiCompact f] [QuasiSeparated f]
    {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W}
    {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ W')
    [IsNoetherianRing (OSh (s' ≫ g))] [IsNoetherianRing (OSh s')]
    (hE : ESurj0A48 (OSh (s' ≫ g))) (hE' : ESurj0A48 (OSh s'))
    (m : ℕ) [NeZero m] (hm : (m : kG (s' ≫ g)) ≠ 0) :
    Function.Bijective (WeilConjectures.Etale.GabberAffine.res (phiY h s')
      ((smallEtalePullback (psh (s' ≫ g) f)).obj (constZN Y m)) 2) := by
  set s := s' ≫ g
  let _ := (rho g s').hom.toAlgebra
  let _ := (kmapG g s').toAlgebra
  let e := yshIsoW hY s
  let e' := yshIsoW (h.paste_horiz hY) s'
  rw [bijective_res_iff_comp_left e'.hom _ _ _ (P1BaseChange.bijective_res_of_isIso _ _ _),
    yshIsoW_phiY hY h s', ← bijective_res_iff_comp_right _ e.hom _ _
      (P1BaseChange.bijective_res_of_isIso _ _ _)]
  let G := constZN Y m
  let G₁ := (smallEtalePullback (psh s f)).obj G
  let H := (smallEtalePullback e.hom).obj G₁
  let Hiso : H ≅ constZN (P1 (OSh s)) m :=
    (smallEtalePullback e.hom).mapIso (constIso (psh s f) (ZN.{0} m)) ≪≫ constIso e.hom (ZN.{0} m)
  let i := ProperBaseChangeP1.iP1 (IsLocalRing.maximalIdeal (OSh s))
  let Hκ : (smallEtalePullback i).obj H ≅ constZN (P1 (kG s)) m :=
    (smallEtalePullback i).mapIso Hiso ≪≫ constIso i (ZN.{0} m)
  have hH : HenselPair.IsTorsionSheaf H :=
    GabberAffine.isTorsionSheaf_of_epi Hiso.inv (constZN_torsion _ m)
  have hΦH : HenselPair.IsTorsionSheaf
      ((smallEtalePullback (P1.bcMap (OSh s) (OSh s'))).obj H) :=
    P1BaseChange.isTorsionSheaf_pullback _ hH
  rw [bijective_res_iff_comp_left _ _ H 2 (Assembly.bijective_res_P1_of_esurj hE' 2 _ hΦH),
    iP1_bcMapG (g := g) s', ← bijective_res_iff_comp_right _ _ H 2
      (Assembly.bijective_res_P1_of_esurj hE 2 H hH)]
  exact bijective_res_of_iso _ Hκ.symm 2 (bijective_res_projectiveLine_const_two_sepClosed _ _ m hm)

end WeilConjectures.PoincareDuality.TraceFK
end

end

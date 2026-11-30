-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.char_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:45.729018+00:00
-- url     : https://prove2.me/submissions/f94e389a-c1b6-4213-897f-eab36a1ec5b3

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
namespace PositivityTheory.Xgn.TestGroupPoint
section Der
variable {R RC C N W : Type} [CommRing R] [IsDomain R] [CommRing RC] [IsDomain RC] [Field C] [Algebra R RC]
  [Algebra RC C] [AddCommGroup N] [Finite N] [AddCommGroup W] [Module RC W] [Module R W] [IsScalarTower R RC W]
end Der
section Cot
variable {R T W : Type} [CommRing R] [CommGroup T] [AddCommGroup W] [Module R W]
end Cot
private theorem valAt_top_lemma {B : Type} [CommRing B] {X : Scheme} (f : Spec (CommRingCat.of B) ⟶ X)
    (h : ⊤ ≤ f ⁻¹ᵁ ⊤) (s : Γ(X, ⊤)) :
    valAt f ⊤ h s = (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (f.appTop.hom s) := by
  unfold valAt
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl
end PositivityTheory.Xgn.TestGroupPoint
end
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T) (χ : T →* Rˣ)
    (s : Γ(Γ.G.left, ⊤)) (hs : Γ.HasValues s fun t => ((χ t : Rˣ) : R)) :
    (fun t => ((χ t : Rˣ) : R)) ∈ Γ.btOrder ⊤ := by
  apply Algebra.subset_adjoin
  intro t g _
  refine ⟨⊤, trivial, Γ.G.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((χ t : Rˣ) : R)) * s,
    fun h hh => ?_⟩
  have h1 := (valAt_top_lemma (Γ.pt h).left hh s).symm.trans (hs h)
  refine (valAt_top_lemma (Γ.pt h).left hh _).trans ?_
  rw [map_mul, map_mul, h1]
  have e1 : (Γ.pt h).left.appTop.hom (Γ.G.hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((χ t : Rˣ) : R))) =
      ((Γ.pt h).left ≫ Γ.G.hom).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((χ t : Rˣ) : R)) := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [e1, Over.w (Γ.pt h)]
  have n' := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((χ t : Rˣ) : R)))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R (FractionRing R))))
  have n'' : (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).hom.hom
      ((Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((χ t : Rˣ) : R))) =
      algebraMap R (FractionRing R) ((χ t : Rˣ) : R) := by
    refine n'.trans ?_
    show algebraMap R (FractionRing R) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((χ t : Rˣ) : R))) = _
    rw [Iso.inv_hom_id_apply]
  rw [show (BT.genPt R).hom = Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) from rfl, n'']
  show _ = algebraMap R (FractionRing R) ((χ (t * h) : Rˣ) : R)
  rw [map_mul, Units.val_mul, map_mul]
end PositivityTheory.Xgn.TestGroupPoint

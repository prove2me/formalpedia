-- Prove2me | solution 1 for GlobalTheory.ProjFlat.projRep_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:36:05.082527+00:00
-- url     : https://prove2.me/submissions/3eee5215-fe40-4daf-9cc8-cab1a32ba2fa

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
namespace GlobalTheory.ProjFlat
theorem _root_.solution {R σ : Type} [CommRing R] [IsEmpty σ] (I : Ideal (MvPolynomial σ R)) :
    ProjRep I (Scheme.emptyTo (Sp R)) (⟨PEmpty, PEmpty.elim, fun i => i.elim⟩ : LB ∅) isEmptyElim := by
  refine ⟨⟨Subsingleton.elim _ _, fun i => i.elim, fun i => i.elim⟩, fun R' _ β x v _ _ => ?_,
    fun R' _ β v hv _ => ?_⟩
  · have : IsEmpty (PrimeSpectrum R') := Function.isEmpty (β := (∅ : Scheme.{0})) x
    have : Subsingleton R' := PrimeSpectrum.isEmpty_iff_subsingleton.1 this
    exact ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  · rw [Set.range_eq_empty, Ideal.span_empty] at hv
    have : Subsingleton R' := subsingleton_of_zero_eq_one (Ideal.mem_bot.1 (hv.ge Submodule.mem_top : (1 : R') ∈ _)).symm
    have : IsEmpty (Sp R') := PrimeSpectrum.isEmpty_iff_subsingleton.2 this
    have hi : IsInitial (Sp R') := isInitialOfIsEmpty
    exact ⟨hi.to _, ⟨hi.hom_ext _ _, ⟨fun j => (j ⟨⟩).elim⟩, fun j => (j ⟨⟩).elim, fun i => isEmptyElim i⟩,
      fun _ _ => hi.hom_ext _ _⟩
end GlobalTheory.ProjFlat

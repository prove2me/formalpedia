-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.exists_gaugeMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:22:58.922712+00:00
-- url     : https://prove2.me/submissions/791dca96-a3a8-4134-ad08-2338f369d774

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesTorsionPairingSeparationIntegra
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralGauge
import Definitions.hex_ff.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumDHomDegenerationValuesFieldExtension
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevel
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianPartValuesOfExpansionLawsStatement
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_0a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueDescentAutomorphismInvariantMorphismStatement
import Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisedIsoCommutesFieldAutomorphismOfTorsionStatement
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoPolarisedAbelianSchemesDvrOfFieldExtensStatement
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPullbackDegenerationOfValuesIsoDvrStatement
import Definitions.hex_cc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeometricValuesIsoOfIdentificationDvrStatement
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Theorems.hex_db.hex_ff.Thm_GlobalTheory_Ex_NumOf_pt_unique
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_3d.hex_9b.Thm_GlobalTheory_SeriesCompare_exists_pt
import Theorems.hex_d7.hex_11.Thm_GlobalTheory_SeriesCompare_exists_val
import Theorems.hex_f2.hex_72.Thm_GlobalTheory_SeriesCompare_pt_unique
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_SeriesCompare_qMap_iff
import Theorems.hex_95.hex_3d.Thm_GlobalTheory_SeriesCompare_qkExt_id
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
noncomputable section
namespace GlobalTheory.SeriesCompare
section Gauge
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [Field C] [Algebra (FractionRing R) C]
theorem qPt_unique' {N : NumD C} (ν : NumOf D C N) {k : ℕ} {p : QkPt D C k} {q q' : N.QT k} (h : ν.QPt p q)
    (h' : ν.QPt p q') : q = q' :=
  Subtype.ext (Prod.ext (Multiplicative.toAdd.injective (ν.eX.injective (h.1.trans h'.1.symm))) (ν.pt_unique h.2 h'.2))
end Gauge
end GlobalTheory.SeriesCompare
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {C : Type} [Field C] [Algebra (FractionRing R) C]
variable (he : D.PsiEven) (hb : D.TauBimult) [IsAlgClosed C] {N : NumD C} (ν : NumOf D C N)
include he hb
theorem solution {M : NumD C} (ν₀ : NumOf D C M) (hth : ν₀.th = ν.th) :
    ∃ I : NumD.Hom (RingHom.id C) N M, I.lam = 1 ∧ (∀ k, Function.Bijective (qMap I k)) ∧
      ∀ k (p : QkPt D C k) q, ν.QPt p q ↔ ν₀.QPt p (qMap I k q) := by
  obtain ⟨I, hl, -, hI⟩ := GaugeHom.exists_hom R D C C (RingHom.id C) (RingHom.id_comp _) N M ν ν₀ hth
  have a : ∀ k (p : QkPt D C k) q q', ν.QPt p q → ν₀.QPt p q' → q' = qMap I k q := fun k p q q' h h' =>
    (qMap_iff I).1 (hI k p p q q' (qkExt_id p) h h')
  have b : ∀ k (p : QkPt D C k) q, ν.QPt p q → ν₀.QPt p (qMap I k q) := fun k p q h => by
    obtain ⟨q', h'⟩ := exists_val he hb ν₀ p
    exact a k p q q' h h' ▸ h'
  have c : ∀ k (p : QkPt D C k) q, ν₀.QPt p (qMap I k q) → ν.QPt p q := fun k p q h => by
    obtain ⟨p', h'⟩ := exists_pt he hb ν q
    exact pt_unique he hb ν₀ (b k p' q h') h ▸ h'
  refine ⟨I, hl, fun k => ⟨fun q q' h => ?_, fun q' => ?_⟩, fun k p q => ⟨b k p q, c k p q⟩⟩
  · obtain ⟨p, hp⟩ := exists_pt he hb ν q
    exact qPt_unique' ν hp (c k p q' (h ▸ b k p q hp))
  · obtain ⟨p, hp⟩ := exists_pt he hb ν₀ q'
    obtain ⟨q, hq⟩ := exists_val he hb ν p
    exact ⟨q, (a k p q q' hq hp).symm⟩

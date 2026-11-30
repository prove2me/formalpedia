-- Prove2me | solution 1 for PositivityTheory.HtPt.Mf.genMap_point_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:44:23.956141+00:00
-- url     : https://prove2.me/submissions/af3a767e-51c6-461b-b5c6-3b2cfa443dfa

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsClopenSpecializationsGenPt
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Definitions.hex_43.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfBase
import Definitions.hex_5c.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfCoords
import Theorems.hex_32.hex_9b.Thm_PositivityTheory_HtPt_Mf_genMap_germ_eq
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_TuplePoint_le_point_preimage_iff
import Theorems.hex_76.hex_37.Thm_GlobalTheory_TuplePoint_range_valMap_point
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace PositivityTheory.HtPt.Mf
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {n : ℕ} {t : Fin (n + 1) → Ω} {ht : t ≠ 0}
    (q : Cpt (point o t ht)) (g : (PSpace o n).presheaf.stalk q.1) :
    genMap (point o t ht) q g ∈ GlobalTheory.TupleNorm.ratioField o t := by
  obtain ⟨i, hi⟩ := GlobalTheory.ProjSpace.exists_mem_chart o n q.1
  have hg : point o t ht (IsLocalRing.closedPoint Ω) ∈ chart o n i := q.2.mem_open (chart o n i).isOpen hi
  have hle : ⊤ ≤ point o t ht ⁻¹ᵁ chart o n i := (Scheme.preimage_eq_top_of_closedPoint_mem _ hg).ge
  have hti : t i ≠ 0 := (GlobalTheory.TuplePoint.le_point_preimage_iff i).mp hle
  rw [GlobalTheory.TupleNorm.ratioField_eq o hti]
  have hU : IsAffineOpen (chart o n i) := GlobalTheory.ProjSpace.isAffineOpen_chart o n i
  let xU : (chart o n i : (PSpace o n).Opens) := ⟨q.1, hi⟩
  letI := TopCat.Presheaf.algebra_section_stalk (PSpace o n).presheaf xU
  haveI := hU.isLocalization_stalk xU
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (hU.primeIdealOf xU).asIdeal.primeCompl g
  have hmem : ∀ b : Γ(PSpace o n, chart o n i),
      genMap (point o t ht) q ((PSpace o n).presheaf.germ _ q.1 hi b) ∈ GlobalTheory.TupleCone.ratioRing o t i := by
    intro b
    rw [genMap_germ_eq _ q hi b]
    have hb : valR (point o t ht) (chart o n i) b ∈
        Set.range (valMap (point o t ht) (chart o n i) hle).hom :=
      ⟨b, by simp [valR, dif_pos hle, valMap]⟩
    rw [GlobalTheory.TuplePoint.range_valMap_point hle] at hb
    exact hb
  have hunit : IsUnit (algebraMap Γ(PSpace o n, chart o n i) ((PSpace o n).presheaf.stalk q.1) s) :=
    IsLocalization.map_units _ s
  have hs' := congrArg (genMap (point o t ht) q) hs
  rw [map_mul] at hs'
  have hne : genMap (point o t ht) q (algebraMap Γ(PSpace o n, chart o n i) ((PSpace o n).presheaf.stalk q.1) s) ≠ 0 :=
    (hunit.map _).ne_zero
  have heq : genMap (point o t ht) q g =
      genMap (point o t ht) q (algebraMap Γ(PSpace o n, chart o n i) ((PSpace o n).presheaf.stalk q.1) a) /
      genMap (point o t ht) q (algebraMap Γ(PSpace o n, chart o n i) ((PSpace o n).presheaf.stalk q.1) s) := by
    rw [← hs', mul_div_cancel_right₀ _ hne]
  rw [heq]
  exact div_mem (Subfield.subset_closure (hmem a)) (Subfield.subset_closure (hmem s))
end PositivityTheory.HtPt.Mf

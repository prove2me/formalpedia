-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.ptsIntegral_combLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:52:40.072954+00:00
-- url     : https://prove2.me/submissions/0b20f66b-4df6-4372-8f46-6a852032e823

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_c0.hex_68.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreement
import Definitions.hex_85.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarizationStatement
import Definitions.hex_bb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerNefGeneralStatement
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_45.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerComponentsCompatibleLawsStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBoundStatement
import Definitions.hex_fe.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithmeticDegreePositiveHermStatement
import Definitions.hex_f8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormSectionCountStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_ee.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightEstimate
import Theorems.hex_48.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Plug_mInt_combLine_expand
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_68.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isSmoothHerm_combLine
import Theorems.hex_df.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_eq_top
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8f.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_anLogRes
import Theorems.hex_74.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ptsIntegral_one_eq_mInt
import Theorems.hex_ca.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resBridge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Plug
theorem _root_.solution {P : Ideal (MRing ι)} {e : ℕ} (hE : ResExistsStatement)
    (hP : ReciprocityTheory.ChartRestriction.G.Geo.IsArithVar P (e + 1)) {σ : Type} [Fintype σ] (L : σ → HermLine ι)
    (hL : ∀ a, IsSmoothHerm (L a)) (n : Fin e → σ → ℤ) :
    ptsIntegral P (pot fun i => Top.combLine L (n i)) (fun _ => 1) =
      ∑ w : Fin e → σ, (∏ i, (n i (w i) : ℝ)) * ptsIntegral P (pot fun i => L (w i)) (fun _ => 1) := by
  obtain ⟨J, ⟨R⟩⟩ := exists_anLogRes hE hP
  have hs : ∀ i, IsSmoothHerm (Top.combLine L (n i)) := fun i => by
    rw [← PB.combLine_eq_top]; exact isSmoothHerm_combLine hL _
  rw [ptsIntegral_one_eq_mInt hE resBridge R hP hs]
  simp_rw [← PB.combLine_eq_top]
  rw [mInt_combLine_expand R L hL n]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ptsIntegral_one_eq_mInt hE resBridge R hP fun i => hL (w i)]
end GlobalTheory.CompanionTheory.Ar.Plug

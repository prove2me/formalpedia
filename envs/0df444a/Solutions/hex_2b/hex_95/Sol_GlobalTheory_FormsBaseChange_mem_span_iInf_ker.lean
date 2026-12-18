-- Prove2me | solution 1 for GlobalTheory.FormsBaseChange.mem_span_iInf_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T10:27:40.354146+00:00
-- url     : https://prove2.me/submissions/461aa537-8d58-46bd-8f8c-010e656cf747

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_a2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentComplexOfSubfieldCoeffLatticeStatement
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicLatticeFgAndSpansValueSpace
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_60.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralFormsEqSpanDedekindCoefRing
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_FormsBaseChange_mem_span_ker
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_58.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_HIext_of_le
import Theorems.hex_42.hex_b6.Thm_Formalism_MainNotions_DIV_Ev_of_le
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f4.hex_d7.Thm_GlobalTheory_BigTop_PtAt_Realised_induction
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_63.hex_38.Thm_GlobalTheory_Mass_FiniteClasses_of_le
import Theorems.hex_9b.hex_e7.Thm_GlobalTheory_Mem_DivInhab_mem_span_ker
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_de.hex_57.Thm_GlobalTheory_Up_FreeBall_of_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.PlaceRead
open GlobalTheory.HeightCounting.Up (PrN)
open GlobalTheory GlobalTheory.FormsBaseChange
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {R O : Subring ℂ}
namespace GlobalTheory.FormsBaseChange
theorem _root_.solution [IsDedekindDomain R] {M : Submodule R W} (hM : Indep M) {A : Type} (T : A → V →ₗ[ℂ] W) (n : ℕ) :
    ∀ L : Submodule R V, L.FG → Module.finrank ℂ (Submodule.span ℂ (L : Set V)) = n → (∀ a, ∀ x ∈ L, T a x ∈ M) →
      ∀ x ∈ Submodule.span O (L : Set V), (∀ a, T a x = 0) → x ∈ Submodule.span O {y | y ∈ L ∧ ∀ a, T a y = 0} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hL hn hT x hx h0
    by_cases h : ∀ a, ∀ y ∈ L, T a y = 0
    · exact Submodule.span_mono (fun y hy => And.intro hy fun a => h a y hy) hx
    push Not at h
    obtain ⟨a, y, hy, hy0⟩ := h
    let L' : Submodule R V := L ⊓ (LinearMap.ker (T a)).restrictScalars R
    have hL' : L'.FG := hL.of_le inf_le_left
    haveI : Module.Finite ℂ (Submodule.span ℂ (L : Set V)) := by
      obtain ⟨s, rfl⟩ := hL
      rw [Submodule.span_span_of_tower]
      exact Module.Finite.span_finset ℂ s
    have hlt : Submodule.span ℂ (L' : Set V) < Submodule.span ℂ (L : Set V) := by
      refine lt_of_le_of_ne (Submodule.span_mono fun z hz => hz.1) fun e => hy0 ?_
      have h1 : Submodule.span ℂ (L' : Set V) ≤ LinearMap.ker (T a) := Submodule.span_le.2 fun z hz => hz.2
      exact h1 (e ▸ Submodule.subset_span hy)
    have := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) L' hL' rfl (fun b z hz => hT b z hz.1) x
      (mem_span_ker hL hM (T a) (hT a) hx (h0 a)) h0
    exact Submodule.span_mono (fun z hz => And.intro hz.1.1 hz.2) this
end GlobalTheory.FormsBaseChange

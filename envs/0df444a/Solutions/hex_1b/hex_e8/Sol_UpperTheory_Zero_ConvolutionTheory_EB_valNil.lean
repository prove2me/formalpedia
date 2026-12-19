-- Prove2me | solution 1 for UpperTheory.Zero.ConvolutionTheory.EB.valNil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:41:54.299471+00:00
-- url     : https://prove2.me/submissions/7af7477c-fe7b-492d-9483-befea2d13935

import Definitions.hex_67.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_SphComm2
import Definitions.hex_d6.hex_49.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_SatCard
import Definitions.hex_8a.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_Places
import Definitions.hex_b0.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_FiniteAdelicEstimates_ValNil
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ef.hex_60.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Asm_places
import Theorems.hex_33.hex_56.Thm_UpperTheory_Zero_ConvolutionTheory_EB_satCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] borelG borelF borelA borelH
namespace UpperTheory.Zero.ConvolutionTheory.EB
theorem _root_.solution :
    UpperTheory.Zero.ConvolutionTheory.EB.ValNil := by
  intro E _ _ _ n Z T S D B₁ B₂ e₁ e₂ hS hZ hT hd hB
  obtain ⟨-, hc, -, hsec⟩ := UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.places E
  have hoff : ∀ w ∈ T, Off Z w ∧ Off Z (cPl w) := by
    intro w hw
    have h₁ : w ∉ Z := Finset.disjoint_left.mp hd hw
    have h₂ : cPl w ∉ Z := by
      intro h
      obtain ⟨hs, hsp⟩ := hZ _ h
      have hne : cPl (cPl w) ≠ cPl w := ((hc (cPl w)).2).mp hsp
      rw [(hc w).1] at hne
      exact hne ((hsec S hS w).2 (hT w hw) hs).symm
    exact ⟨⟨h₁, h₂⟩, h₂, by rwa [(hc w).1]⟩
  have hz : ∀ w, Off Z w → B₂ w = 0 := fun w hw =>
    Multiset.card_eq_zero.mp (UpperTheory.Zero.ConvolutionTheory.EB.satCard E 0 D w _ (hB w hw))
  unfold UpperTheory.V.Z.Tf.GlobalTraceComparison.val
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨h₁, h₂⟩ := hoff w hw
  rw [hz w h₁, hz _ h₂]
  rfl
end UpperTheory.Zero.ConvolutionTheory.EB

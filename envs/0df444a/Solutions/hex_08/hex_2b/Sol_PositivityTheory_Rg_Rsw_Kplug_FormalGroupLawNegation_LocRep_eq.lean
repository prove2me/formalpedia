-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation.LocRep.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:18:21.585741+00:00
-- url     : https://prove2.me/submissions/a05f5586-2c5c-4089-9f3b-8ee8a66d83f7

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Definitions.hex_90.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_LocalRepresentationSmoothness
import Theorems.hex_f8.hex_c8.Thm_PositivityTheory_Rg_Rsw_Kplug_FormalGroupLawNegation_lim_eq
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ff.hex_c5.Thm_GlobalTheory_CentreComm_CommOnSm_symm
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Eis
open GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
open Filter Topology Set Metric
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation
variable {D : D7} (V : HSp D) (Φ : ℂ → GA D (dblSp V) → ℂ) (d : Polynomial ℂ)
variable {V Φ d}
namespace PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation
namespace LocRep
theorem _root_.solution {z : ℂ} (h : LocRep V Φ d z) : ∃ (W : Set ℂ) (F : ℂ → GA D (dblSp V) → ℂ), IsOpen W ∧ z ∈ W ∧
    (∀ g, DifferentiableOn ℂ (F · g) W) ∧ ContinuousOn (fun y : ℂ × GA D (dblSp V) => F y.1 y.2) (W ×ˢ univ) ∧
    ∀ u ∈ W, ∀ g, Ek V Φ d u g = F u g := by
  obtain ⟨W, F, c, hW, hz, hd, hc, he⟩ := h
  exact ⟨W, F, hW, hz, hd, hc, fun u hu g => lim_eq (f := fun u => d.eval u * eisCont V Φ u g) (F := fun u => F u g)
    (c := c) hW hu (hd g).continuousOn fun u' hu' hne => (he u' hu' hne g).symm⟩
end LocRep
end PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation

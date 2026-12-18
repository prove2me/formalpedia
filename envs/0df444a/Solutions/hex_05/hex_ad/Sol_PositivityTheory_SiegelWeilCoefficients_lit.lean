-- Prove2me | solution 1 for PositivityTheory.SiegelWeilCoefficients.lit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:12:25.609342+00:00
-- url     : https://prove2.me/submissions/469f00cd-a482-4932-a8bc-3b82af751820

import Definitions.hex_ae.hex_f7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfDilation
import Definitions.hex_a8.hex_1b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_MatchMono
import Definitions.hex_95.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_Bridge
import Definitions.hex_4f.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_WlocTop
import Definitions.hex_29.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_IntegralUnitCoefficients_GenAHf
import Definitions.hex_e0.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_IntegralUnitCoefficients_CoefND
import Theorems.hex_92.hex_46.Thm_PositivityTheory_SiegelWeilCoefficients_coefND
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f
import Theorems.hex_41.hex_bb.Thm_PositivityTheory_Rg_Sw_Glob_gIdil_gen
import Theorems.hex_a6.hex_6e.Thm_PositivityTheory_Rg_Sw_Glob_genA_hf
import Theorems.hex_cf.hex_7c.Thm_PositivityTheory_Rg_Sw_Glob_top7
import Theorems.hex_5d.hex_30.Thm_PositivityTheory_Rg_Sw_Glob_wtc
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilCoefficients
open PositivityTheory.Rg.Sw.Glob PositivityTheory.PfSWUS
namespace PositivityTheory.SiegelWeilCoefficients
theorem _root_.solution : GlobalTheory.Published.SiegelWeilUnitarySchrodingerLit := by
  intro D n V a1 a2 a3 ψ hψ χ hχ hη θ hθ μ 𝓕 hμ ω hω H hH l hl s hs ν hν Φ hΦ g
  exact top7 genA_hf (gIdil_gen wtc genA_hf) coefND D n V ψ χ θ μ ω H l s ν Φ
    ⟨hψ, hχ, hη, hθ, ⟨𝓕, hμ⟩, hω, hH, hl, hs, hν, hΦ⟩ ⟨a1, a2, a3⟩ (by omega) g
end PositivityTheory.SiegelWeilCoefficients

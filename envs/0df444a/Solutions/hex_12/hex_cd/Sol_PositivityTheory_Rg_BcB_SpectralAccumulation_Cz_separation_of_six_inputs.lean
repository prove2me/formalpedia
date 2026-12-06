-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.separation_of_six_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:15:24.574996+00:00
-- url     : https://prove2.me/submissions/0331f9cc-d239-4615-be2d-3be79cdaa2c1

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_82.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChordA
import Definitions.hex_bb.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTw
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_4d.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SeparationOfSixInputs
import Theorems.hex_c1.hex_f7.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistSymmetryDecomposition_core
import Theorems.hex_8a.hex_c8.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistSymmetryDecomposition_typeB_map
import Theorems.hex_a5.hex_16.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_allLeaves_and
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
theorem _root_.solution (h1 : SliceU) (h2 : Blocks) (h3 : Leaf) (h4 : Node) (h5 : Types) (h6 : TwConc) : Sep4 := by
  intro E _ _ _ N W hW
  obtain ⟨Ω, hΩ, hK⟩ := h5 E N W hW
  refine ⟨Ω, hΩ, fun K hKo => ?_⟩
  obtain ⟨Θ, hΘ, hty⟩ := hK K hKo
  refine ⟨Θ, hΘ, ?_⟩
  intro U hN hst haut hS hnp hci hreg hU0
  obtain ⟨S, hSty, hSU, hSmin⟩ := hS

  obtain ⟨φ, hφS, hne⟩ : ∃ φ ∈ S, φ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hbot : IsStable (⊥ : Submodule ℂ (Sm E N)) := by
      intro o ψ hψ
      rw [Submodule.mem_bot] at hψ ⊢
      rw [hψ, map_zero]
    exact hU0 (eq_bot_iff.2 (hSmin ⊥ hbot fun ψ hψ => (Submodule.mem_bot ℂ).2 (hcon ψ hψ)))
  have hφ : φ ∈ U := hSU hφS
  have hfg : FinGen U := ⟨S, hSU, hSmin⟩
  let τ : E →+* ℂ := Classical.arbitrary _
  obtain ⟨m, hm, hnd⟩ := hreg τ
  obtain ⟨t, T, ht, hpos, hTe, hTs, hTφ⟩ :=
    TwistSymmetryDecomposition.core h1 h2 h3 h4 h6 τ N U hN ⟨⟨hst, haut⟩, hfg, hnp, hci, ⟨m, hm, hnd⟩, hreg⟩ φ hφ hne
  exact ⟨t, T, ht,
    allLeaves_and t hpos (hty t (T φ) ht (hTs φ hφ) hTφ (TwistSymmetryDecomposition.typeB_map haut hTe hφ (hSty φ hφS))), hTe, hTs,
    φ, hφ, hTφ⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz

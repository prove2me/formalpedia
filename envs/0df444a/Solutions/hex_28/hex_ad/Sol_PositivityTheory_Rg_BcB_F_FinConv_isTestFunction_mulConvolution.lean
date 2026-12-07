-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FinConv.isTestFunction_mulConvolution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:19.45251+00:00
-- url     : https://prove2.me/submissions/0564c51a-902e-413e-b03b-e090d209b34c

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_44.hex_7d.Thm_PositivityTheory_Rg_BcB_F_FinConv_cv_hecke
import Theorems.hex_63.hex_4e.Thm_PositivityTheory_Rg_BcB_F_FinConv_cv_ind
import Theorems.hex_bc.hex_85.Thm_PositivityTheory_Rg_BcB_F_FinConv_hecke_mono
import Theorems.hex_08.hex_08.Thm_PositivityTheory_Rg_BcB_F_FinConv_levelFam_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.FinConv
theorem _root_.solution {φ φ' : ∀ w : Pl E, GLw a w × GLw b w → ℂ} (h : IsTestP φ) (h' : IsTestP φ') :
    IsTestP (fun w => mconv (φ w) (φ' w)) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hT⟩ := h
  obtain ⟨K₁', K₂', hK₁', hK₂', hT'⟩ := h'
  refine ⟨fun w => K₁ w ⊓ K₁' w, fun w => K₂ w ⊓ K₂' w, levelFam_inf _ _ _ _ hK₁ hK₁', levelFam_inf _ _ _ _ hK₂ hK₂',
    fun w => ?_, ?_⟩
  · exact hecke_mono (cv_hecke (K2 a b w) _ _ _ _ (hT.1 w) (hT'.1 w))
      (le_inf (Subgroup.prod_mono inf_le_left inf_le_left) (Subgroup.prod_mono inf_le_right inf_le_right))
  · filter_upwards [hT.2, hT'.2] with w e e'
    show cv (K2 a b w) (φ w) (φ' w) = _
    rw [e, e', cv_ind]
end PositivityTheory.Rg.BcB.F.FinConv

-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.w_Wf_rinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:16:24.294946+00:00
-- url     : https://prove2.me/submissions/5fb7d04a-e19b-451c-8ac4-4d085c4fd322

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_06.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapB
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_d9.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesW
import Theorems.hex_09.hex_cf.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_rsp_right
import Theorems.hex_b6.hex_6c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_w_Wf_eq
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at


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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {N : ℕ} {W : Submodule ℂ (Kinf E N → ℂ)}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
theorem _root_.solution {n : ℕ} {w : Kinf E n → ℂ} (hw : w ∈ Wf N W n) (k : Kinf E n) :
    (fun k₀ => w (k₀ * k)) ∈ Wf N W n := by
  rw [w_Wf_eq] at hw ⊢
  exact rsp_right hw k
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices

-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.types_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:07:34.625536+00:00
-- url     : https://prove2.me/submissions/5b12f39e-ba62-4d38-a4f7-b0968d1235d2

import Definitions.hex_d9.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesW
import Definitions.hex_24.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesK
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypes
import Theorems.hex_d9.hex_59.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_typeB_lt
import Theorems.hex_13.hex_c1.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_main_ind
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_22.hex_b6.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_Kf_top
import Theorems.hex_75.hex_f3.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_fd_Wf
import Theorems.hex_b6.hex_ad.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_isOpen_Kf
import Theorems.hex_9c.hex_77.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_lt_le_Wf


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
theorem _root_.solution : Types := by
  intro E _ _ _ N W hW
  refine ⟨fun M => {KTypeSlices.Wf N W M}, fun M => ⟨Set.finite_singleton _, ?_⟩, ?_⟩
  · rintro _ rfl
    exact KTypeSlices.fd_Wf hW M
  intro K hK
  refine ⟨fun M => {KTypeSlices.Kf N K M}, fun M => ⟨Set.finite_singleton _, ?_⟩, ?_⟩
  · rintro _ rfl
    exact KTypeSlices.isOpen_Kf hK M
  intro t f _ hf hf0 hT
  exact KTypeSlices.main_ind K hK W t le_rfl f hf hf0
    ⟨fun u hu g => hT.1 u (KTypeSlices.Kf_top hu) g, fun g => KTypeSlices.lt_le_Wf (KTypeSlices.typeB_lt hT g)⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz

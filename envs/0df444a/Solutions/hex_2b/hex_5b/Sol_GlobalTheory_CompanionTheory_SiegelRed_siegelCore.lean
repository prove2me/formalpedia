-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelRed.siegelCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T20:57:59.435477+00:00
-- url     : https://prove2.me/submissions/73a4e635-4827-4ad4-9625-5c19c7d020d4

import Mathlib
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Definitions.hex_35.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactIwasawa
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
import Definitions.hex_4e.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaCompactStatement
import Definitions.hex_a5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySiegelDomainExistsStatement
import Definitions.hex_53.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormSiegelBoundStatement
import Definitions.hex_72.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormRapidDecayStatement
import Definitions.hex_e5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SiegelSetUnitary
import Theorems.hex_92.hex_5d.Thm_GlobalTheory_CompanionTheory_SiegelArch_exists_kInf
import Theorems.hex_2a.hex_2f.Thm_GlobalTheory_CompanionTheory_SiegelAssemble_exists_compact_iwasawa
import Theorems.hex_73.hex_1a.Thm_GlobalTheory_CompanionTheory_SiegelConj_conj_compact
import Theorems.hex_aa.hex_c8.Thm_GlobalTheory_T_cusp_form_rapid_decay
import Theorems.hex_ff.hex_4a.Thm_GlobalTheory_T_cusp_form_siegel_bound
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_T_unitary_adelic_iwasawa_compact
import Theorems.hex_55.hex_61.Thm_GlobalTheory_T_unitary_siegel_domain_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelRed
namespace GlobalTheory.CompanionTheory.SiegelRed
theorem _root_.solution : SiegelCore := by
  intro F E _ _ _ _ _ σ h n J hJ r X Y hW
  obtain ⟨K₁, h₁, c₁, i₁, g₁⟩ := GlobalTheory.CompanionTheory.SiegelArch.exists_kInf F E σ h n J hJ r X Y hW
  obtain ⟨K₂, h₂, c₂, i₂, g₂⟩ := GlobalTheory.T.unitary_adelic_iwasawa_compact F E σ h n J hJ r X Y hW
  obtain ⟨K, hK, hI, hG⟩ := GlobalTheory.CompanionTheory.SiegelAssemble.exists_compact_iwasawa F E σ h n J hJ r X Y hW K₁ K₂ h₁ h₂ c₁ c₂
    i₁ i₂ g₁ g₂
  obtain ⟨Ω, c, hΩ, hΩP, hc, hcov⟩ := GlobalTheory.T.unitary_siegel_domain_exists F E σ h n J hJ r X Y hW K hK hI hG
  exact ⟨K, Ω, c, hK, hΩ, hΩP, hc, hI, hG, hcov,
    GlobalTheory.CompanionTheory.SiegelConj.conj_compact F E σ h n J hJ r X Y hW Ω c hΩ hΩP hc,
    GlobalTheory.T.cusp_form_siegel_bound F E σ h n J hJ r X Y hW K Ω c hK hΩ hΩP hc,
    GlobalTheory.T.cusp_form_rapid_decay F E σ h n J hJ r X Y hW K Ω c hK hΩ hΩP hc⟩
end GlobalTheory.CompanionTheory.SiegelRed

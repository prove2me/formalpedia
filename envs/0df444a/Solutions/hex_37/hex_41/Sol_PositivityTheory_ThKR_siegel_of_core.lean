-- Prove2me | solution 1 for PositivityTheory.ThKR.siegel_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:17.935362+00:00
-- url     : https://prove2.me/submissions/b5c3e7b5-e642-4384-9308-5aff06ca5839

import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_60.hex_18.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelHaar
import Definitions.hex_d7.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelOfCore
import Theorems.hex_04.hex_88.Thm_PositivityTheory_ThKR_iwasawa_of
import Theorems.hex_06.hex_08.Thm_PositivityTheory_ThKR_isClosed_siegelSet
import Theorems.hex_db.hex_df.Thm_PositivityTheory_ThKR_siegel_measure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open PositivityTheory PositivityTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace PositivityTheory.ThKR
theorem _root_.solution (hC : SiegelCore) : GlobalTheory.Published.SiegelSetUnitary := by
  intro F E _ _ _ _ _ σ h n J hJ r X Y hW
  obtain ⟨K, Ω, c, hK, hΩ, hΩP, hc, hPK, hG, hcov, hconj, hht, hrap⟩ := hC F E σ h n J hJ r X Y hW
  exact ⟨K, Ω, c, hK, hΩ, hΩP, hc, iwasawa_of h hJ hW hPK, isClosed_siegelSet h hJ hW hK hΩ hΩP hc, hcov, hconj,
    siegel_measure h hJ hW hK hΩ hΩP hc hPK hG, hht, hrap⟩
end PositivityTheory.ThKR

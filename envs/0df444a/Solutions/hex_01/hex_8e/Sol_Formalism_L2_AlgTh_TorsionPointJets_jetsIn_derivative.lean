-- Prove2me | solution 1 for Formalism.L2.AlgTh.TorsionPointJets.jetsIn_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:12:56.155163+00:00
-- url     : https://prove2.me/submissions/93aa9716-bacb-461c-b288-8853b72b663f

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_9d.hex_52.Thm_Formalism_L2_AlgTh_TorsionPointJets_jets_in_iff_factorial_coeff
import Theorems.hex_76.hex_a8.Thm_Formalism_L2_AlgTh_TorsionPointJets_jet_derivative

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
variable {K : Type} [Field K]
namespace Formalism.L2.AlgTh.TorsionPointJets
theorem _root_.solution {R : Subring K} {f : PowerSeries K}
    (hf : JetsIn R (f : MvPowerSeries Unit K)) :
    JetsIn R ((derivative K f : PowerSeries K) : MvPowerSeries Unit K) := by
  rw [jets_in_iff_factorial_coeff] at hf ⊢
  intro n
  rw [jet_derivative]
  exact hf (n + 1)
end Formalism.L2.AlgTh.TorsionPointJets

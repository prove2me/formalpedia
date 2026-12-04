-- Prove2me | Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:32:40.215743+00:00
-- url     : https://prove2.me/theorems/a652fdf8-4ebd-51b7-9b7c-54a1ddb4909b
-- title:
--   Et Jets
-- statement:
--   Definitions and structural lemmas for Et Jets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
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
namespace Formalism.L2.AlgTh
namespace TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
section Field
variable {K : Type} [Field K]
variable [CharZero K]
end Field
section Norm
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
end Norm
end TorsionPointJets
open TorsionPointJets
end Formalism.L2.AlgTh



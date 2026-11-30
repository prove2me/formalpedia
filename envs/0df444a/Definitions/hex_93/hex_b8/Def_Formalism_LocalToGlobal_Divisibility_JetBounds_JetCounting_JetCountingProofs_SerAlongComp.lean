-- Prove2me | Definitions.hex_93.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_JetCountingProofs_SerAlongComp
-- name    : Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_JetCountingProofs_SerAlongComp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:21:23.616429+00:00
-- url     : https://prove2.me/theorems/93b8b38b-000a-4ac9-979a-399e9c5f217b
-- title:
--   Ser Along Comp
-- statement:
--   Definitions and structural lemmas for Ser Along Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetCounting/JetCountingProofs/SerAlongComp.lean

import Definitions.hex_d3.hex_92.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_RelShape
import Definitions.hex_e7.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_TwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.DIV.C
open Formalism.DworkPowerSeriesWeights (Integral mvExp serAlong)
open Formalism.InvariantFactorPaths.G7 (Simeq)
open MvPowerSeries
open Formalism.L2.Th1.D.BiextensionAlongSeries Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
section Field
variable {K : Type} [Field K]
end Field
section Normed
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
end Normed
end Formalism.L2.DIV.C



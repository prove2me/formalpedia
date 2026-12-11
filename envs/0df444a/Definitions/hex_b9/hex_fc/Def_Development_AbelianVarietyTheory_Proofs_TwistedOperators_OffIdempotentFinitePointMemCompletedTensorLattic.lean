-- Prove2me | Definitions.hex_b9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffIdempotentFinitePointMemCompletedTensorLattic
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OffIdempotentFinitePointMemCompletedTensorLattic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T22:08:17.987503+00:00
-- url     : https://prove2.me/theorems/b9fceca2-a7c9-5098-b3ef-cf88e2c2ecd6
-- title:
--   Off Idempotent Finite Point Mem Completed Tensor Lattic
-- statement:
--   Definitions and structural lemmas for Off Idempotent Finite Point Mem Completed Tensor Lattic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OffIdempotentFinitePointMemCompletedTensorLattic.lean

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_8f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledTensorLatticeLeCompletedHomLatticeOffPlace
import Definitions.hex_3b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftedTensorLatticePartMemLiftGroupPoints
import Definitions.hex_de.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedMatrixGroupOfLocalMultiplier
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplierShiftedLatticeAwayFromPlaces
import Definitions.hex_17.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteAdeleOfSplitPlacesIdempotentSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LiftLevel.OffTens
end GlobalTheory.LiftLevel.OffTens
end



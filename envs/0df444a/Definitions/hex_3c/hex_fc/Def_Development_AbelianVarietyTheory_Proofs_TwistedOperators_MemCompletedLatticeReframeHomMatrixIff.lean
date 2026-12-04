-- Prove2me | Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedLatticeReframeHomMatrixIff
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedLatticeReframeHomMatrixIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:42:17.734541+00:00
-- url     : https://prove2.me/theorems/3cfcb7b3-1b61-5730-a75a-0d1b7eac8cfa
-- title:
--   Mem Completed Lattice Reframe Hom Matrix Iff
-- statement:
--   Definitions and structural lemmas for Mem Completed Lattice Reframe Hom Matrix Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemCompletedLatticeReframeHomMatrixIff.lean

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.AdSpan.ReVec.Lat
variable {D : D7} (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V)
end GlobalTheory.AdSpan.ReVec.Lat
end



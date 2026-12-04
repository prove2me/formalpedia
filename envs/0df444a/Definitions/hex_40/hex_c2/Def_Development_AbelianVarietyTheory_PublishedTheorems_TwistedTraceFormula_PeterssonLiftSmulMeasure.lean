-- Prove2me | Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PeterssonLiftSmulMeasure
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PeterssonLiftSmulMeasure
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:00:54.349103+00:00
-- url     : https://prove2.me/theorems/40c2f691-517a-565c-9c99-6995fd36243e
-- title:
--   Petersson Lift Smul Measure
-- statement:
--   Definitions and structural lemmas for Petersson Lift Smul Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/PeterssonLiftSmulMeasure.lean

import Mathlib
import Definitions.hex_7e.hex_7d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LowerLiftsZeroOfWittIdxEqZero
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_07.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsTraceClassOfRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate NNReal ENNReal
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Cusp GlobalTheory.MixModel
open GlobalTheory.Mem.Th (InfF CptF)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (delta swSec sZero IsKFinVec ThetaClause DoublingIso)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RallisIP.Model
variable {D : D7} {A B : HSp D}
variable {ω : GA D A × GA D B →* Module.End ℂ (WO A B → ℂ)} {m : Measure (GA D A)}
end GlobalTheory.RallisIP.Model
end



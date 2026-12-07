-- Prove2me | Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:33:06.345107+00:00
-- url     : https://prove2.me/theorems/3602d50e-80cc-5f4e-9fa8-47b95b35a76e
-- title:
--   Integrable Of Mem
-- statement:
--   Definitions and structural lemmas for Integrable Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOfMem.lean

import Definitions.hex_2f.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnisoClauseOfFirstTerm
import Definitions.hex_3e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SchwartzAInt
open GlobalTheory.RegSch.IkSchwartz GlobalTheory.PartialIntegral
end GlobalTheory.SchwartzAInt



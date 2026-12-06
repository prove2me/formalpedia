-- Prove2me | Definitions.hex_45.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteApproximation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteApproximation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:13:44.617733+00:00
-- url     : https://prove2.me/theorems/45eb2a10-d048-5d39-a0c3-a97b0c88461b
-- title:
--   Schwartz Finite Approximation
-- statement:
--   Definitions and structural lemmas for Schwartz Finite Approximation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFiniteApproximation.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicityLevelHeightBound
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_60.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsIntMulIsIntegralOfTrace_d66162b46f1d0309
import Definitions.hex_48.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSchwartzSetIntegralShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.FinPartHeis
end GlobalTheory.FinPartHeis



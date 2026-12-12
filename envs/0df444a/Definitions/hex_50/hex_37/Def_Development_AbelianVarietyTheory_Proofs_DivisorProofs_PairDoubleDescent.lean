-- Prove2me | Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:06:23.620473+00:00
-- url     : https://prove2.me/theorems/50373a6f-be74-5be8-82db-394807a1d290
-- title:
--   Pair Double Descent
-- statement:
--   Definitions and structural lemmas for Pair Double Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairDoubleDescent.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_e1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairAdaptedPlanesStatement
import Definitions.hex_2d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalsLagrangianStatement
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
namespace GlobalTheory.ThK.EvLawUniq
end GlobalTheory.ThK.EvLawUniq



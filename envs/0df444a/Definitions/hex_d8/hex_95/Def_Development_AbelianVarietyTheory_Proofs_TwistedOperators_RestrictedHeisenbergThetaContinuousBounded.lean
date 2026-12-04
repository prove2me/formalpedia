-- Prove2me | Definitions.hex_d8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergThetaContinuousBounded
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergThetaContinuousBounded
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:34:06.969933+00:00
-- url     : https://prove2.me/theorems/d895f0d5-fed1-59a5-a0bc-bd92411ce807
-- title:
--   Restricted Heisenberg Theta Continuous Bounded
-- statement:
--   Definitions and structural lemmas for Restricted Heisenberg Theta Continuous Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedHeisenbergThetaContinuousBounded.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
namespace GlobalTheory.IndefiniteRowSideFullHecke.ResCont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.IndefiniteRowSideFullHecke.ResCont
end



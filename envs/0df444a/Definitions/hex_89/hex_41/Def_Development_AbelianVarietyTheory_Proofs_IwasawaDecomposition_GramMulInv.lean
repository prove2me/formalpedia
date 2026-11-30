-- Prove2me | Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:28.993113+00:00
-- url     : https://prove2.me/theorems/8941a5cc-8c50-5cb4-82d4-dc6dfd2e1b42
-- title:
--   Gram Mul Inv
-- statement:
--   Definitions and structural lemmas for Gram Mul Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramMulInv.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open GlobalTheory.DualPairCheck
open scoped TensorProduct
namespace GlobalTheory.OrientedAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Generic
variable {A : Type} [CommRing A] {m n : ℕ}
end Generic
end GlobalTheory.OrientedAdjoint
end



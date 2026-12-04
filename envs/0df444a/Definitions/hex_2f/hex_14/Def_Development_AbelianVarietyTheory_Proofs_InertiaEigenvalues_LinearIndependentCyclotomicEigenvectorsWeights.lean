-- Prove2me | Definitions.hex_2f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentCyclotomicEigenvectorsWeights
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentCyclotomicEigenvectorsWeights
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:05.470985+00:00
-- url     : https://prove2.me/theorems/2f14ac1e-9b73-524e-98f6-ffb11db6ddd5
-- title:
--   Linear Independent Cyclotomic Eigenvectors Weights
-- statement:
--   Definitions and structural lemmas for Linear Independent Cyclotomic Eigenvectors Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentCyclotomicEigenvectorsWeights.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PowLtFirstRadius
import Definitions.hex_d6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsTwist
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.PMon
end GlobalTheory.PMon



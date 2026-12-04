-- Prove2me | Definitions.hex_71.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisUnique
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisUnique
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:02:52.143037+00:00
-- url     : https://prove2.me/theorems/718648ce-a663-58fe-9a52-dec85bb06f80
-- title:
--   Gauss Norm Acris Unique
-- statement:
--   Definitions and structural lemmas for Gauss Norm Acris Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaussNormAcrisUnique.lean

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_eb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open Filter Topology
namespace GlobalTheory.PMon.Gauss
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.PMon.Gauss
end



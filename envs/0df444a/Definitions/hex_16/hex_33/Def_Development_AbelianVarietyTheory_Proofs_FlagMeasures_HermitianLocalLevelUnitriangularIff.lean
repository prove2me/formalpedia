-- Prove2me | Definitions.hex_16.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIff
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:22:55.095727+00:00
-- url     : https://prove2.me/theorems/1633dcba-3bee-5d66-b1af-6ecb87260896
-- title:
--   Hermitian Local Level Unitriangular Iff
-- statement:
--   Definitions and structural lemmas for Hermitian Local Level Unitriangular Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLocalLevelUnitriangularIff.lean

import Mathlib
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.St.G.FirstColumn
section Abstract
variable {K A : Type} [Field K] [CommRing A] {n : ℕ}
end Abstract
section Residue
end Residue
end GlobalTheory.St.G.FirstColumn
end



-- Prove2me | Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:12:24.481778+00:00
-- url     : https://prove2.me/theorems/ce022b4f-05c5-5280-a089-1edc7ef26fa3
-- title:
--   Class Pair Moved Of Multiplies Local Functional
-- statement:
--   Definitions and structural lemmas for Class Pair Moved Of Multiplies Local Functional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassPairMovedOfMultipliesLocalFunctional.lean

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_9b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmulMemLatticeOfMemCompletionStatement
import Definitions.hex_49.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLatticesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LevelHecke.MovePair
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
section Tied
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
end Tied
end GlobalTheory.LevelHecke.MovePair
end



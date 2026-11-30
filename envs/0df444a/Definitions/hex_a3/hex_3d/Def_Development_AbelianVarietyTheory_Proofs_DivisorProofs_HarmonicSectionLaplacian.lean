-- Prove2me | Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacian
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:14:52.331808+00:00
-- url     : https://prove2.me/theorems/a33de0c7-166e-5377-bfe2-1bba3c9fd742
-- title:
--   Harmonic Section Laplacian
-- statement:
--   Definitions and structural lemmas for Harmonic Section Laplacian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicSectionLaplacian.lean

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSquaredEqZeroStatement
import Definitions.hex_6e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetricStatement
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
namespace GlobalTheory.TorsionForm.FlatAcyc
end GlobalTheory.TorsionForm.FlatAcyc



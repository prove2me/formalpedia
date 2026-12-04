-- Prove2me | Definitions.hex_57.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingCharacterArgumentCompUnipotentRadicals
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingCharacterArgumentCompUnipotentRadicals
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:47:12.772958+00:00
-- url     : https://prove2.me/theorems/5711644d-1cea-5ec6-8ecb-f796594d2d4a
-- title:
--   Unfolding Character Argument Comp Unipotent Radicals
-- statement:
--   Definitions and structural lemmas for Unfolding Character Argument Comp Unipotent Radicals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnfoldingCharacterArgumentCompUnipotentRadicals.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
namespace GlobalTheory.Proof.unfoldingCharacterArgument_comp_unipotentRadicals
variable {F : Type} [Field F] {n' c' n c : ℕ}
end GlobalTheory.Proof.unfoldingCharacterArgument_comp_unipotentRadicals



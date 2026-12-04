-- Prove2me | Definitions.hex_3e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorCharacterScaledTable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorCharacterScaledTable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:23:59.234807+00:00
-- url     : https://prove2.me/theorems/3e926dc8-2c09-590e-9519-a094821ae332
-- title:
--   Jet Operator Character Scaled Table
-- statement:
--   Definitions and structural lemmas for Jet Operator Character Scaled Table, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean

import Mathlib
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.JetCharScale
variable {K : Type} [Field K]
def scaleVar {σ : Type} (u : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval fun v => C (u v) * X v
variable {ι : Type} {a b : ℕ}
variable [Fintype ι]
end GlobalTheory.JetCharScale
end



-- Prove2me | Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:18:13.973353+00:00
-- url     : https://prove2.me/theorems/6a5b1a57-11b3-5dc8-8ccf-4a30fdd2b1fe
-- title:
--   Unitary Weyl Cell Shell Is Open Compact Subgroup
-- statement:
--   Definitions and structural lemmas for Unitary Weyl Cell Shell Is Open Compact Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylCellShellIsOpenCompactSubgroup.lean

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
namespace GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
section Order
end Order
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
section Block
variable {n : ℕ}
def InBlock (a a' : Fin n) (X : GL (Fin n) L) : Prop :=
  X ∈ unipB L (Fin n) ∧ ∀ i j : Fin n, i < j → (i < a ∨ a' < j) → (X : Matrix (Fin n) (Fin n) L) i j = 0
variable {a m a' : Fin n}
end Block
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
namespace GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {a m a' : Fin n} {σ : L →+* L}
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
namespace GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
namespace GlobalTheory.WeylCell.WeylUnipotentShell
end GlobalTheory.WeylCell.WeylUnipotentShell
end



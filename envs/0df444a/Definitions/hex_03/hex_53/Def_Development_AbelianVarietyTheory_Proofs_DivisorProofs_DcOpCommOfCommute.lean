-- Prove2me | Definitions.hex_03.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DcOpCommOfCommute
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:47:25.088167+00:00
-- url     : https://prove2.me/theorems/0353f8bf-87fb-5581-bd21-1d26a436b26a
-- title:
--   Dc Op Comm Of Commute
-- statement:
--   Definitions and structural lemmas for Dc Op Comm Of Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DcOpCommOfCommute.lean

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Bridge Formalism.L2.Col
namespace GlobalTheory.HeckeParts
section Grp
variable {G : Type} [Group G] {J Q L : Subgroup G}
def Splits (Q J L : Subgroup G) : Prop :=
  ∀ κ ∈ Q, ∃ k₁ ∈ J, ∃ k₂, k₁ ∈ L ∧ κ = k₁ * k₂ ∧ ∀ l ∈ L, Commute k₂ l
def RInv (J : Subgroup G) (F : G → ℂ) : Prop := ∀ k ∈ J, ∀ h, F (h * k) = F h
end Grp
section Normal
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
end Normal
end GlobalTheory.HeckeParts
end



-- Prove2me | Definitions.hex_28.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriMemParab
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriMemParab
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:02:48.194195+00:00
-- url     : https://prove2.me/theorems/289cd7cb-c4b5-4d9b-bfe2-9a58ad1bd1eb
-- title:
--   Block Tri Mem Parab
-- statement:
--   Definitions and structural lemmas for Block Tri Mem Parab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockTriMemParab.lean

import Mathlib
import Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvAtParabNeZero
import Definitions.hex_c9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.CuspidalSupportClasses GlobalTheory.TypeDim ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.TypeDim.Coset
def Pres (r t : ℕ) (v : Equiv.Perm (Fin (r + t))) : Prop :=
  ∀ (i : Fin t) (j : Fin r), Fin.natAdd r i ≠ v (Fin.castAdd t j)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k) in

def permO (n : ℕ) : Equiv.Perm (Fin n) →* GL (Fin n) 𝒪[k] := (Matrix.permMatrixHom (R := 𝒪[k])).toHomUnits
end GlobalTheory.TypeDim.Coset



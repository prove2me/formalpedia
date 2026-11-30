-- Prove2me | Definitions.hex_df.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_EntriesZero
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_EntriesZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:15:58.219579+00:00
-- url     : https://prove2.me/theorems/df9cb259-7230-5a04-8d5b-add7a9ca4c22
-- title:
--   Entries Zero
-- statement:
--   Definitions and structural lemmas for Entries Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/EntriesZero.lean

import Mathlib
import Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
import Definitions.hex_95.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_SkewExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD UpperTheory.RealTr
open Formalism.REAL (GlRel IsWeight KHighest Cas)
namespace UpperTheory.RealTr.DerivativeAtIdentity
variable {n : ℕ}
def dX {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin n → Fin n → Module.End ℂ V) (X : Mat n) :
    Module.End ℂ V := ∑ a, ∑ b, X a b • F a b
section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {σ : UK n →* (V →ₗ[ℂ] V)}
  {F : Fin n → Fin n → Module.End ℂ V}
end
end UpperTheory.RealTr.DerivativeAtIdentity



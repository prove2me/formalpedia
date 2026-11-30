-- Prove2me | Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:42:06.970579+00:00
-- url     : https://prove2.me/theorems/7c721f36-c463-58ee-94a1-508aeb9cbe27
-- title:
--   Ladj Frame
-- statement:
--   Definitions and structural lemmas for Ladj Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LadjFrame.lean

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module
section
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
def ladjG : Matrix (Fin S.rank) (Fin S.rank) E := fun i k => S.hT (S.frame i) (S.frame k)
def ladjOp (B : S.V →ₗ[E] S.V) : S.V →ₗ[E] S.V :=
  ∑ i, (∑ k, ((ladjG S)⁻¹ i k) • S.hT (B (S.frame k))).smulRight (S.frame i)
end
end Formalism.MainNotions.BridgeLemma
end



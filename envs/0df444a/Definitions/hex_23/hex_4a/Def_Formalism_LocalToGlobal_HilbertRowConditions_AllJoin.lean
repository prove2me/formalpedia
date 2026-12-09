-- Prove2me | Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoin
-- name    : Formalism_LocalToGlobal_HilbertRowConditions_AllJoin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T00:11:29.519708+00:00
-- url     : https://prove2.me/theorems/234ae5f1-760e-5c1f-a67a-f26e2c72bce6
-- title:
--   All Join
-- statement:
--   Definitions and structural lemmas for All Join, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/AllJoin.lean

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_ae.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DstarEq
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.AllJoin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders
variable {D : D7}
def LevelSharp (A : AllRows D) : Prop :=
  ∃ ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ, (∀ k, ψ₀ k ≠ 1) ∧
    ∀ (k : Fin 2) (v : D.nd.PlG k), A.eVec k v = eJk D k (ψ₀ k)
structure AllJoinA (A : AllRows D) : Prop where

  bundle : Formalism.MainNotions.PlaceDegreeData.RowsTie D A.B

  level : LevelSharp A
end Formalism.L2.GlobalTheoryTheory.AllJoin
end



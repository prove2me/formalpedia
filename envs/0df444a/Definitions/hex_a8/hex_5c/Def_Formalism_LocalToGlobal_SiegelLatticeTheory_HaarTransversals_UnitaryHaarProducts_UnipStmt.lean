-- Prove2me | Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:25:00.831044+00:00
-- url     : https://prove2.me/theorems/a85cefed-e293-5aff-81ce-62bbe640528e
-- title:
--   Unip Stmt
-- statement:
--   Definitions and structural lemmas for Unip Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipStmt.lean

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
namespace Formalism.L2.SG.Pf
def NOCocompact {D : D7} (X : HidaSetting D) (u : D.what₂.Word) : Prop :=
  ∃ C : Set X.B.I.Ginf, IsCompact C ∧ ∀ x ∈ X.NinfU u, ∃ s ∈ NOinf X u, ∃ c ∈ C, x = s * c
def NOCocompactC : Prop := ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), NOCocompact X u
end Formalism.L2.SG.Pf



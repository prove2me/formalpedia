-- Prove2me | solution 1 for Formalism.L2.Col.perm_lt_iff_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:44:14.185329+00:00
-- url     : https://prove2.me/submissions/45c0a77b-bda5-46bf-bbfc-82735371b300

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable (κ : Type) [CommRing κ] {n : ℕ}
variable {κ}
namespace Formalism.L2.Col
theorem _root_.solution {r : ℕ} {bl : List ℕ} (s : Equiv.Perm (Fin n))
    (hco : ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) (b : Fin n) : (s b).val < r ↔ b.val < r := by
  rw [← coarse_eq_zero (bl := bl), hco, coarse_eq_zero]
end Formalism.L2.Col

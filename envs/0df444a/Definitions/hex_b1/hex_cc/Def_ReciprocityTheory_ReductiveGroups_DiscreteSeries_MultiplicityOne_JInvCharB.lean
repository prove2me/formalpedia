-- Prove2me | Definitions.hex_b1.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:55:33.88394+00:00
-- url     : https://prove2.me/theorems/b1cc3d68-0151-46b0-bfb2-633ade5dc56e
-- title:
--   JInv Char B
-- statement:
--   Definitions and structural lemmas for JInv Char B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCharB.lean

import Definitions.hex_b1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
theorem wI_val_eq_add (j : Fin (k + 1)) : (wI k r j).val = r + j.val := rfl
section
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det)
include hE
end
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr



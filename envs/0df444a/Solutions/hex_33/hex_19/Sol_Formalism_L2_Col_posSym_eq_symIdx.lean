-- Prove2me | solution 1 for Formalism.L2.Col.posSym_eq_symIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:50:56.61678+00:00
-- url     : https://prove2.me/submissions/89975849-7296-4aca-bf37-76eecc090940

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {κ : Type} [CommRing κ] {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution (k rS x : ℕ) : Formalism.L2.Forms.posSym k rS x = symIdx k rS x := by
  unfold Formalism.L2.Forms.posSym symIdx
  split_ifs <;> omega
end Formalism.L2.Col

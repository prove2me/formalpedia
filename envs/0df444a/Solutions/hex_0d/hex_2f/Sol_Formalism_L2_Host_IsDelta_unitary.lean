-- Prove2me | solution 1 for Formalism.L2.Host.IsDelta.unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:34:49.914173+00:00
-- url     : https://prove2.me/submissions/2645eeef-e47b-4562-a000-66d73b600cc6

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Theorems.hex_7a.hex_2b.Thm_Formalism_L2_Host_HChar_isUnitary_of_order

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}
namespace Formalism.L2.Host
namespace IsDelta
theorem _root_.solution {p : ℕ} {χ : HChar H.E} (h : IsDelta (H := H) p χ) : χ.IsUnitary := by
  obtain ⟨n, hn, ho⟩ := h.fin
  exact HChar.isUnitary_of_order hn ho
end IsDelta
end Formalism.L2.Host

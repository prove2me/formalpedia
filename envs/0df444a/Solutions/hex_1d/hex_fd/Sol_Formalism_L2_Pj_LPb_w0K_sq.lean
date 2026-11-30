-- Prove2me | solution 1 for Formalism.L2.Pj.LPb.w0K_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:50.17529+00:00
-- url     : https://prove2.me/submissions/446fcdfd-ff8d-4ada-a4ec-8c6ba6350668

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Theorems.hex_43.hex_6b.Thm_Formalism_L2_Pj_LPb_phiK_inj
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)
namespace Formalism.L2.Pj.LPb
theorem _root_.solution : w0K D ^ 2 = w0K D - (mE D : 𝓞 D.host.K) := by
  apply phiK_inj D
  rw [map_pow, map_sub, map_natCast]
  show ((1 + D.host.sqrtMinusD) / 2) ^ 2 = (1 + D.host.sqrtMinusD) / 2 - (mE D : D.host.E)
  have e : ((D.host.d : ℕ) : D.host.E) + 1 = 4 * (mE D : D.host.E) := by exact_mod_cast (mE_spec D).symm
  linear_combination (1 / 4 : D.host.E) * D.host.sqrtMinusD_sq - (1 / 4 : D.host.E) * e
end Formalism.L2.Pj.LPb

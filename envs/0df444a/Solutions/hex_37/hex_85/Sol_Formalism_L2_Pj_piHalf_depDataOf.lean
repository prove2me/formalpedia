-- Prove2me | solution 1 for Formalism.L2.Pj.piHalf_depDataOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:45.639135+00:00
-- url     : https://prove2.me/submissions/bc489257-66e3-4ff4-9059-0e65d49adc71

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_b1.hex_eb.Thm_Formalism_L2_Pj_Mb_eq
import Theorems.hex_b7.hex_18.Thm_Formalism_L2_Pj_span_piOf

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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
variable (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ) (nW Dp Dm : ℕ → ℕ)
namespace Formalism.L2.Pj
theorem _root_.solution (h : LawsM T) : PiHalf T.Q.l (depDataOf T EX Tn vd aL aF nW Dp Dm) := by
  show Ideal.span {piOf T EX 0 * piOf T EX 1} = T.Q.l.Mb
  rw [← Ideal.span_singleton_mul_span_singleton, span_piOf T h EX 0, span_piOf T h EX 1, Mb_eq T h]
end Formalism.L2.Pj

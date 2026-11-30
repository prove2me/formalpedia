-- Prove2me | solution 1 for Formalism.L2.Pj.span_bar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:47:30.274137+00:00
-- url     : https://prove2.me/submissions/d64821a7-5928-4375-ba1a-55df5e6d1054

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_b1.hex_eb.Thm_Formalism_L2_Pj_Mb_eq
import Theorems.hex_da.hex_9d.Thm_Formalism_L2_Pj_span_bar_piOf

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
theorem _root_.solution (h : LawsM T) :
    Ideal.span {T.Q.H.bar (piOf T EX 0) * T.Q.H.bar (piOf T EX 1)} =
      T.Q.l.Mb.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) := by
  rw [← Ideal.span_singleton_mul_span_singleton, span_bar_piOf T h EX 0, span_bar_piOf T h EX 1, Mb_eq T h,
    Ideal.map_mul]
end Formalism.L2.Pj

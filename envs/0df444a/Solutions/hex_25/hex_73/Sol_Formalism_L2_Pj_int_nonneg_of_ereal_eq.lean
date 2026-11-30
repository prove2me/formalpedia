-- Prove2me | solution 1 for Formalism.L2.Pj.int_nonneg_of_ereal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:11.145304+00:00
-- url     : https://prove2.me/submissions/1361d422-e4bd-465d-9daa-8bdcc4809f6d

import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
import Definitions.hex_e0.hex_d4.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTieA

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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0
namespace Formalism.L2.Pj
theorem _root_.solution {x e : ℤ} {w : EReal} (he : 0 ≤ e) (hw : 0 ≤ w)
    (h : (((x : ℤ) : ℝ) : EReal) = (((e : ℤ) : ℝ) : EReal) * w) : 0 ≤ x := by
  have h1 : (0 : EReal) ≤ (((e : ℤ) : ℝ) : EReal) * w := EReal.mul_nonneg (by exact_mod_cast he) hw
  rw [← h] at h1
  have h2 : (0 : ℝ) ≤ ((x : ℤ) : ℝ) := by exact_mod_cast h1
  exact_mod_cast h2
end Formalism.L2.Pj

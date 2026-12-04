-- Prove2me | solution 1 for PositivityTheory.RgJS.LocalizationEmbedding.qx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:36:33.955357+00:00
-- url     : https://prove2.me/submissions/7e037934-e563-45d6-a1db-5e63f9d5cf08

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PaddingMonotonicity_CauchyLocalOfCauchy
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.LocalizationEmbedding
namespace PositivityTheory.RgJS.LocalizationEmbedding
theorem _root_.solution {q : ℕ} (hq : 2 ≤ q) (s : ℂ) :
    (q : ℝ) ^ (-s.re) * Real.sqrt q * Real.sqrt q = (q : ℝ) ^ (1 - s.re) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [mul_assoc, Real.mul_self_sqrt hq0.le, show 1 - s.re = -s.re + 1 by ring, Real.rpow_add_one hq0.ne']
end PositivityTheory.RgJS.LocalizationEmbedding

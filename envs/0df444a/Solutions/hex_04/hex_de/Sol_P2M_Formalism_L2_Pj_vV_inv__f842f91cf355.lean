-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_vV_inv__f842f91cf355
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:46:09.452044+00:00
-- url     : https://prove2.me/submissions/3e87837d-65b3-46ec-99c7-143e00a8d0ab

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
import Theorems.hex_28.hex_cb.Thm_P2M_Formalism_L2_Pj_vV_one__09a95b1411a2
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul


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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {T : CDVR}
namespace Formalism.L2.Pj
theorem _root_.solution {b : T.Fr} (hb : b ≠ 0) : vV T.V b⁻¹ = - vV T.V b := by
  have h := vV_mul (V := T.V) hb (inv_ne_zero hb)
  rw [mul_inv_cancel₀ hb, vV_one'] at h
  omega
end Formalism.L2.Pj

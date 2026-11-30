-- Prove2me | solution 1 for Formalism.L2.Pj.SecPt.lift_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:07.81042+00:00
-- url     : https://prove2.me/submissions/e7c04e7b-2211-4fc8-a344-a5e39253effb

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
import Theorems.hex_00.hex_08.Thm_Formalism_L2_Pj_SecPt_lift_alg
import Theorems.hex_8c.hex_af.Thm_Formalism_L2_Pj_SecPt_lift_w0inv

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
variable {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀)
namespace Formalism.L2.Pj
namespace SecPt
theorem _root_.solution (k : ℕ) (g : Rp (xplus X E hM) la G.N) :
    h.lift (frac (xplus X E hM) la G.w k g) = h.ev g * (h.ev (sec (xplus X E hM) la G.w 0))⁻¹ ^ k := by
  rw [frac_apply, map_mul, map_pow, h.lift_alg, h.lift_w0inv]
end SecPt
end Formalism.L2.Pj

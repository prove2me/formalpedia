-- Prove2me | solution 2 for Formalism.L2.Pj.inBasis_up
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:19:29.548133+00:00
-- url     : https://prove2.me/submissions/aa43ca1e-483c-4037-b42b-b63cc0d646c7

import Definitions.hex_58.hex_cb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegralExtensionOfRegR1
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_fd.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_XPlusWireT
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) {ka wL wF : WeightFamilies.Wt D j}
variable {X} (G : GlobalFamilyData X ka wL wF)
theorem solution (la : HeightOneSpectrum (𝓞 B.KO)) : InBasis (gd2Xplus G E hM) la ↔ InBasis G la := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

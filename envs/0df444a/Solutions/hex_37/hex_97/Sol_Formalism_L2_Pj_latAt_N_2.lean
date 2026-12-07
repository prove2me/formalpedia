-- Prove2me | solution 2 for Formalism.L2.Pj.latAt_N
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:08:30.421616+00:00
-- url     : https://prove2.me/submissions/10fa8558-2adc-4ba1-b5aa-eb304ca0dc7a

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
variable (N : ∀ j ka, (B.KO →+* ℂ) → B.Cusp j ka → ℝ)
    (n0 : ∀ j ka σ F, 0 ≤ N j ka σ F) (n1 : ∀ j ka σ F, N j ka σ F = 0 ↔ F = 0)
    (n2 : ∀ j ka σ (a : B.KO) F, N j ka σ (a • F) = ‖σ a‖ * N j ka σ F)
    (n3 : ∀ j ka σ F G, N j ka σ (F + G) ≤ N j ka σ F + N j ka σ G)
    (n4 : ∀ j ka σ F, N j ka σ F ≤ B.supN j ka σ F)
variable {j : ℕ} (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) {ka wL wF : WeightFamilies.Wt D j}
theorem solution : LatAt (withNorm B N n0 n1 n2 n3 n4) j ka ↔ LatAt B j ka := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

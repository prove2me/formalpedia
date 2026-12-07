-- Prove2me | solution 2 for Formalism.L2.Pj.SecPt.lift_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:46.941488+00:00
-- url     : https://prove2.me/submissions/c1bff885-2138-4455-bce3-c252655dc26a

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
theorem solution (r : Rp (xplus X E hM) la G.N) : h.lift (algebraMap _ _ r) = h.ev r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

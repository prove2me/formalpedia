-- Prove2me | solution 2 for Formalism.L2.Pj.xplus_phiC_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:37.985926+00:00
-- url     : https://prove2.me/submissions/8945bfa1-427e-43a9-87f6-8b9f2bb90cd9

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E)
theorem solution (la : HeightOneSpectrum (𝓞 B.KO)) (y : X.Pt la) :
    (xplus X E hM).phiC la (.inl y) = X.phiC la y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

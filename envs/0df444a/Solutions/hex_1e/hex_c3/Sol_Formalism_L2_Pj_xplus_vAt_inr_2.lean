-- Prove2me | solution 2 for Formalism.L2.Pj.xplus_vAt_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:24.111253+00:00
-- url     : https://prove2.me/submissions/cb38831e-6aee-40a5-a5ec-194f7d9d8980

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
theorem solution (la : HeightOneSpectrum (𝓞 B.KO)) (y : E.Pt' la) (F : X.Forms) :
    (xplus X E hM).vAt la (.inr y) F = E.vAt' la y F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

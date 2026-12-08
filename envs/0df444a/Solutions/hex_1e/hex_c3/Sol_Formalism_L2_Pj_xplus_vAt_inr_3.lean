-- Prove2me | solution 3 for Formalism.L2.Pj.xplus_vAt_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:26:40.971698+00:00
-- url     : https://prove2.me/submissions/3721c027-d904-45f1-990d-9fa4534fc6f6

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold xplus; try unfold vAt; try unfold inr; first | rfl | ring | abel | norm_num | simp_all | grind)

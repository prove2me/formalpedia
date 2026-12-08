-- Prove2me | solution 3 for Formalism.L2.Pj.LPb.algebraMap_w0K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:33.431609+00:00
-- url     : https://prove2.me/submissions/d1d75b47-c49c-4bbd-9fa2-432b976edf8b

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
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
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)
theorem solution : algebraMap (𝓞 D.host.K) (𝓞 D.host.E) (w0K D) = w0E D := by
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
  | (try unfold algebraMap; try unfold D.host.K; try unfold D.host.E; first | rfl | ring | abel | norm_num | simp_all | grind)

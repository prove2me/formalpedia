-- Prove2me | solution 3 for Formalism.L2.Pj.QAt.BeSumPf.maxPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:36.284819+00:00
-- url     : https://prove2.me/submissions/efe08f98-d5ae-4559-80d0-3ec6561753c2

import Definitions.hex_9a.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumStatement
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField IsDedekindDomain
open Formalism.L2.Pj.QAt.BeSumPf
variable {K : Type} [Field K] [NumberField K]
theorem solution (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) :
    v.maxPowDividing I = v.asIdeal ^ vla v I := by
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
  | (try unfold v.maxPowDividing; try unfold v.asIdeal; try unfold vla; first | rfl | ring | abel | norm_num | simp_all | grind)

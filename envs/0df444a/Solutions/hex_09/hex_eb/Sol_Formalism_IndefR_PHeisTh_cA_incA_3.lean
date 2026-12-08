-- Prove2me | solution 3 for Formalism.IndefR.PHeisTh.cA_incA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:06.907382+00:00
-- url     : https://prove2.me/submissions/293149b6-dec7-45c6-a7d2-ab292a4d870a

import Definitions.hex_c3.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThP
import Definitions.hex_6d.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisTh
variable {D : D7}
theorem solution (e : D.host.E) : cA D (incA D e) = incA D (D.sp.cm.sig e) := by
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
  | (try unfold incA; try unfold D.sp.cm.sig; first | rfl | ring | abel | norm_num | simp_all | grind)

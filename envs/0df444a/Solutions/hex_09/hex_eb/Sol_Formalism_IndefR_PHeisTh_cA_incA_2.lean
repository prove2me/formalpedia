-- Prove2me | solution 2 for Formalism.IndefR.PHeisTh.cA_incA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:46:39.835978+00:00
-- url     : https://prove2.me/submissions/d70bebc3-1062-4094-a7eb-a00c187dfd27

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

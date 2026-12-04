-- Prove2me | solution 1 for Formalism.IndefR.PHeisTh.cA_incA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:54:22.062563+00:00
-- url     : https://prove2.me/submissions/f4e129d8-dfc6-4770-b928-62f50070f770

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
namespace Formalism.IndefR.PHeisTh
theorem _root_.solution (e : D.host.E) : cA D (incA D e) = incA D (D.sp.cm.sig e) := by
  show (Algebra.TensorProduct.map (AlgHom.id D.host.F (AF D.host.F)) D.sp.cm.sig) ((1 : AF D.host.F) ⊗ₜ[D.host.F] e) =
    (1 : AF D.host.F) ⊗ₜ[D.host.F] D.sp.cm.sig e
  rw [Algebra.TensorProduct.map_tmul]
  rfl
end Formalism.IndefR.PHeisTh

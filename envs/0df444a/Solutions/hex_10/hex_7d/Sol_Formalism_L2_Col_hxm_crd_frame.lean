-- Prove2me | solution 1 for Formalism.L2.Col.hxm_crd_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:17:06.048926+00:00
-- url     : https://prove2.me/submissions/f53d7223-78eb-40e8-8fb4-c757a0979ac7

import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec}
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) (hi : i ≤ D.R.m) (b : Fin (D.sp.X i).rank) :
    CF.crdN D i hi ((D.sp.X i).frame b) = Pi.single (finCongr (CF.rankN D i hi) b) (1 : D.host.E) := by
  funext j
  show (D.sp.X i).frame.equivFun ((D.sp.X i).frame b) ((finCongr (CF.rankN D i hi)).symm j) = _
  rw [Basis.equivFun_self, Pi.single_apply]
  congr 1
  exact propext ⟨fun h => by rw [h, Equiv.apply_symm_apply], fun h => by rw [h, Equiv.symm_apply_apply]⟩
end Formalism.L2.Col

-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.fmat_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:20:09.037564+00:00
-- url     : https://prove2.me/submissions/23bf6462-397c-4165-bb42-779a0c18f172

import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Theorems.hex_5f.hex_6b.Thm_Formalism_L2_SG_NormCut_fmat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.NormCut
theorem _root_.solution (x : X.B.I.Gf) : X.B.I.fmat x⁻¹ * X.B.I.fmat x = 1 := by
  rw [← fmat_mul X, inv_mul_cancel]
  rfl
end Formalism.L2.SG.NormCut

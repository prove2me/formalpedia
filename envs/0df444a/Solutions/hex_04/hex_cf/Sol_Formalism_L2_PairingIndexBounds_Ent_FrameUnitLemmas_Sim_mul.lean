-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas.Sim.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:17:24.131865+00:00
-- url     : https://prove2.me/submissions/d4df5cf5-ea61-4ec6-bc58-076132bc61b1

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
variable {Kc : Type} [Field Kc] (Oc : Subring Kc) (π : Kc)
variable {Oc π}
namespace Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas
namespace Sim
theorem _root_.solution (hπ : π ≠ 0) {x y : Kc} {n m : ℤ} (hx : Sim Oc π x n) (hy : Sim Oc π y m) :
    Sim Oc π (x * y) (n + m) := by
  obtain ⟨u, hu, hu', rfl⟩ := hx
  obtain ⟨v, hv, hv', rfl⟩ := hy
  refine ⟨u * v, mul_mem hu hv, ?_, ?_⟩
  · rw [mul_inv]; exact mul_mem hu' hv'
  · rw [zpow_add₀ hπ]; ring
end Sim
end Formalism.L2.PairingIndexBounds.Ent.FrameUnitLemmas

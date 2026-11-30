-- Prove2me | solution 1 for FD1D.FiniteLaw.toPMF_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:33:27.148769+00:00
-- url     : https://prove2.me/submissions/03f3a589-0277-40dd-9be3-a7a295612f35

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge

set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteLaw
variable {α β Ω : Type*} [Fintype α]
namespace FD1D.FiniteLaw
theorem _root_.solution (μ : FiniteLaw α) (x : α) :
    μ.toPMF x = ENNReal.ofReal (μ.mass x) :=
  rfl
end FD1D.FiniteLaw

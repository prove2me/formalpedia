-- Prove2me | Definitions.hex_7c.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ContragredientSwap_IsIrreducibleOfContraSwap
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ContragredientSwap_IsIrreducibleOfContraSwap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:17:37.630293+00:00
-- url     : https://prove2.me/theorems/7c186594-6546-5a68-9f43-70f872607e4b
-- title:
--   Is Irreducible Of Contra Swap
-- statement:
--   Definitions and structural lemmas for Is Irreducible Of Contra Swap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/GenericIrreducibility/ContragredientSwap/IsIrreducibleOfContraSwap.lean

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped TensorProduct
open GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
namespace PositivityTheory.RgUd.Exp.Comm
section Lemmas
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Lemmas
end PositivityTheory.RgUd.Exp.Comm
end



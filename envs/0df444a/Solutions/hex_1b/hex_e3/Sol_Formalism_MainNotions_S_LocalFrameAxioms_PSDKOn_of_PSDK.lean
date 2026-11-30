-- Prove2me | solution 1 for Formalism.MainNotions.S.LocalFrameAxioms.PSDKOn_of_PSDK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:44:56.893143+00:00
-- url     : https://prove2.me/submissions/e70c9722-ef66-4809-8d1f-9e9e4d4955aa

import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_63.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsGramNorm
import Definitions.hex_4e.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PSDKOnOfPSDK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Filter Topology
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ComplexOrder
variable (D : D7)
namespace Formalism.MainNotions.S.LocalFrameAxioms
theorem _root_.solution {α : Type*} {K : α → α → ℂ} (h : PSDK K) (S : Set α) : PSDKOn S K := fun X a _ => h X a
end Formalism.MainNotions.S.LocalFrameAxioms

-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:55.067276+00:00
-- url     : https://prove2.me/submissions/5823865c-0032-47fe-ba82-520a387f9686

import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_9b.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTAmgm
import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Theorems.hex_68.hex_0f.Thm_Formalism_HN_PlaceDecomposition_psi_apply
import Theorems.hex_63.hex_a2.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution {S : HSpace E} (M : Model S) (x : S.V) (p : Idx S) :
    psi M x p = if p.2.2 then (vec M p.1 x p.2.1).re else (vec M p.1 x p.2.1).im := by 
  rfl

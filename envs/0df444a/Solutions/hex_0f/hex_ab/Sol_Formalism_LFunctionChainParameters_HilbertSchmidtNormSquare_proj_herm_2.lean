-- Prove2me | solution 2 for Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare.proj_herm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:17:34.93512+00:00
-- url     : https://prove2.me/submissions/6b39e1b3-aa48-420b-8a66-3be1b4ea3fcd

import Definitions.hex_45.hex_59.Def_Formalism_SizeWindowBrackets_TraceSquareAndDiagBounds
import Definitions.hex_de.hex_85.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TraceConjTransposeMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.HilbertSchmidtNormSquare
noncomputable section
variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq k]
theorem solution (V : Matrix m k ℂ) : (1 - V * Vᴴ)ᴴ = 1 - V * Vᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

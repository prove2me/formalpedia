-- Prove2me | solution 2 for Formalism.L2.Col.GSD.pairAt_eq_formAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:15:12.743736+00:00
-- url     : https://prove2.me/submissions/974620b6-98b1-4291-af7c-da24f906ebd9

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem solution (S : GSD K) (v : InfinitePlace K) (x y : S.V) :
    S.pairAt v x y = formAt S.bV S.pair v x y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

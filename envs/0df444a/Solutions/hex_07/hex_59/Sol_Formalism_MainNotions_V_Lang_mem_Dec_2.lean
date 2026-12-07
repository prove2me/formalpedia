-- Prove2me | solution 2 for Formalism.MainNotions.V.Lang.mem_Dec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:17.673485+00:00
-- url     : https://prove2.me/submissions/53732197-b796-4d08-b870-99a7e7308468

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Lang
open Formalism.ConjugateSelfDual
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
theorem solution {A : ValuationSubring (Ω)} {σ : G F Ω} :
    σ ∈ Dec (F := F) A ↔ σ • A = A := by 
  exact Iff.rfl

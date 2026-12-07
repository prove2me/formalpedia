-- Prove2me | solution 2 for Formalism.MainNotions.BridgeLemma.cmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:15.469561+00:00
-- url     : https://prove2.me/submissions/91c39a98-8593-4b24-a3be-e7beca3a3bc8

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)
theorem solution (a b : 𝓞 F) : ((a * b : 𝓞 F) : F) = (a : F) * (b : F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 2 for Formalism.L2.NR.toRec_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:08.456034+00:00
-- url     : https://prove2.me/submissions/00ca4d3a-2f9e-4741-869f-adbc81cef2da

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open Formalism Formalism.L2 Formalism.L2.NR
variable {E Ω L : Type} [Field E] [Field Ω] [Algebra E Ω] [Field L]
theorem solution (j : E ≃+* L) (k : AlgebraicClosure L ≃+* Ω) (hk : FrameOver j k)
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (x : Ω) : toRec j k hk σ x = k (σ (k.symm x)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)

-- Prove2me | solution 1 for GlobalTheory.FockNormBound.mfact_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:04:19.283374+00:00
-- url     : https://prove2.me/submissions/0386dc35-e1e1-4879-9df8-46e59da582b8

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_35.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockNormBoundsMulXPderiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockNormBound
namespace GlobalTheory.FockNormBound
theorem _root_.solution {σ : Type} (α : σ →₀ ℕ) : 0 ≤ mfact α :=
  Finset.prod_nonneg fun _ _ => by positivity
end GlobalTheory.FockNormBound

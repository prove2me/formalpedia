-- Prove2me | solution 2 for Formalism.CountingSumsFrames.lcomp_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:48.1824+00:00
-- url     : https://prove2.me/submissions/d46c9cf4-6579-4a75-8335-6a05c811fcf7

import Definitions.hex_68.hex_6f.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TheoremM
import Definitions.hex_3c.hex_93.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FockBlocks
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames
open Formalism.GM Formalism.GM.TM
open M MvPolynomial Finset
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder ι]
theorem solution (φ : ι → V →ₗ[K] V) (i : ι) (l : List ι) : lcomp φ (i :: l) = φ i ∘ₗ lcomp φ l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

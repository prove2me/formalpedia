-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_prod_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:30.636876+00:00
-- url     : https://prove2.me/submissions/7a4bed31-31ba-4c1e-8b4b-ee9dd923f5aa

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {K : Type} [Field K] [NumberField K] (x : K) :
    ∏ φ : K →+* ℂ, ‖φ x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  classical
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    ← Finset.prod_fiberwise (s := Finset.univ) (g := fun φ : K →+* ℂ => InfinitePlace.mk φ)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => v x) (fun φ hφ => by
      rw [← (Finset.mem_filter.1 hφ).2]; rfl),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]
end Formalism.MainNotions.flipTwoThree

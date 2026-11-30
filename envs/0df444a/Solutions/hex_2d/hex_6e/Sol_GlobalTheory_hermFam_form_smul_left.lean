-- Prove2me | solution 1 for GlobalTheory.hermFam_form_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:13:56.872544+00:00
-- url     : https://prove2.me/submissions/3b6c9f1f-032a-4970-8846-1940f5ca2e60

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_92.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetScaleVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (h : HermFam K V) (σ : K →+* ℂ) (c : K) (x y : V) :
    h.form σ (c • x) y = starRingEnd ℂ (σ c) * h.form σ x y := by
  rw [← h.conj_symm σ y (c • x), h.smul_right, map_mul, h.conj_symm]
end GlobalTheory

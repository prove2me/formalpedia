-- Prove2me | solution 1 for GlobalTheory.baseChangeToField_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:53:26.924283+00:00
-- url     : https://prove2.me/submissions/ff088e50-94b5-4bd0-93f9-d623b5bbdf61

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
variable {R : Type*} (K S L : Type*) [CommRing R] [Field K] [CommRing S] [CommRing L]
  [Algebra R K] [Algebra K L] [Algebra S L]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']
variable [Algebra R S] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
namespace GlobalTheory
theorem _root_.solution (f : V →ₗ[K] V') (x : S ⊗[R] V) :
    f.baseChange L (baseChangeToField R K S L V x) =
      baseChangeToField R K S L V' ((f.restrictScalars R).baseChange S x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul s v => simp
end GlobalTheory

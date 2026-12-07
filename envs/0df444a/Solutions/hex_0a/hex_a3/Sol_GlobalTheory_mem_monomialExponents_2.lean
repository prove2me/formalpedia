-- Prove2me | solution 2 for GlobalTheory.mem_monomialExponents
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:28.183324+00:00
-- url     : https://prove2.me/submissions/cc417340-7465-4030-92f3-30b2455c1426

import Mathlib
import Definitions.hex_08.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSubfieldOfBilinFormBasisMonomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
theorem solution {I : Type} [Fintype I] {K : Type} [Field K] (k₀ : Subfield K)
    (t : I → Kˣ) (v : I → ℤ) :
    v ∈ monomialExponents k₀ t ↔ ((∏ k, t k ^ v k : Kˣ) : K) ∈ k₀ := by 
  exact Iff.rfl

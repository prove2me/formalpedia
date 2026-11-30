-- Prove2me | Definitions.hex_c4.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:25.319463+00:00
-- url     : https://prove2.me/theorems/c45aa27b-2ab9-57d8-b70f-3e8d4e93e308
-- title:
--   Leaf Spread Smooth1 Of
-- statement:
--   Definitions and structural lemmas for Leaf Spread Smooth1 Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmooth1Of.lean

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_18.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothAffSmPf
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut TensorProduct
namespace LateralTheory.E.SpreadingOutSmoothness
def LeafAlgDescend : Prop := ∀ (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω)
    (A : Type) [CommRing A] [Algebra R A], Algebra.FinitePresentation R A → Algebra.Smooth Ω (Ω ⊗[R] A) →
    ∀ P : PrimeSpectrum (Ω ⊗[R] A),
      PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] Ω ⊗[R] A).toRingHom P ∈ Algebra.smoothLocus R A
def LeafStalkOfAlg : Prop := LeafAlgDescend → LateralTheory.E.LeafSpreadSmoothAffSmPf.LeafStalkDescend
end LateralTheory.E.SpreadingOutSmoothness
end



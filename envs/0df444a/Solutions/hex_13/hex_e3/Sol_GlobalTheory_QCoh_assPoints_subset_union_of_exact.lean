-- Prove2me | solution 1 for GlobalTheory.QCoh.assPoints_subset_union_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:33:22.813926+00:00
-- url     : https://prove2.me/submissions/bfe86977-f37c-4dc6-8ee1-a8a8ca0de207

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_63.hex_f3.Thm_GlobalTheory_QCoh_exact_iff_stalkLinear
import Theorems.hex_92.hex_5b.Thm_GlobalTheory_QCoh_stalkLinear_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
namespace GlobalTheory.QCoh
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f] :
    assPoints S.X₂ ⊆ assPoints S.X₁ ∪ assPoints S.X₃ := fun x hx ↦
  associatedPrimes.subset_union_of_exact (stalkLinear_injective S.f x)
    ((exact_iff_stalkLinear S).1 hS x) hx
end GlobalTheory.QCoh

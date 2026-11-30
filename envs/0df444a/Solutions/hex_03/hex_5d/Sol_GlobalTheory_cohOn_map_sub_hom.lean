-- Prove2me | solution 1 for GlobalTheory.cohOn.map_sub_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T04:37:17.986258+00:00
-- url     : https://prove2.me/submissions/a5c877e3-61c3-4066-aacc-19f8a0b4212e

import Mathlib
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ToAbSheafPreservesFiniteLimits
import Definitions.hex_66.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_HdimEqZeroOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}}
open GlobalTheory.cohOn
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G H : X.Modules} {U V W : X.Opens} {n : ℕ}
variable (U n)
namespace GlobalTheory.cohOn
theorem _root_.solution (φ ψ : F ⟶ G) : map R (φ - ψ) U n = map R φ U n - map R ψ U n :=
  map_sub (mapAddHom R F G U n) φ ψ
end GlobalTheory.cohOn

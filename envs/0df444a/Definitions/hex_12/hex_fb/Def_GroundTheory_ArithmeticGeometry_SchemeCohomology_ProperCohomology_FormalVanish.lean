-- Prove2me | Definitions.hex_12.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T18:07:40.682583+00:00
-- url     : https://prove2.me/theorems/12fbea40-7c61-54d6-bc60-0d135d1d3808
-- title:
--   Formal Vanish
-- statement:
--   Definitions and structural lemmas for Formal Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalVanish.lean

import Mathlib
import Definitions.hex_2e.hex_ca.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver reesCechModule
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (F : X.Modules)
def transMap (n : ℕ) : (c : ℕ) → idealPow I F (n + c + 1) ⟶ idealPow I F (n + 1)
  | 0 => 𝟙 _
  | c + 1 => idealPowSucc I F (n + c + 1) ≫ transMap n c
variable {F} [F.IsQuasicoherent] (hF : IsCoherent F)
lemma coeff_mem_pow_of_le (r : reesAlgebra I) {n i : ℕ} (h : n ≤ i) :
    (r : Polynomial A).coeff i ∈ I ^ n :=
  Ideal.pow_le_pow_right h ((mem_reesAlgebra_iff I _).1 r.2 i)
variable {ι : Type u} (𝔘 : ι → X.Opens)
  (hU : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a))) [Finite ι] (p : ℕ)
end
end GroundTheory.Arith.SchemeCoh



-- Prove2me | Definitions.hex_3c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnValuationRings
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnValuationRings
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:14:11.027593+00:00
-- url     : https://prove2.me/theorems/3c363bd6-f70e-59a0-aeef-dd60b5e8e0c6
-- title:
--   Galois Transitive On Valuation Rings
-- statement:
--   Definitions and structural lemmas for Galois Transitive On Valuation Rings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTransitiveOnValuationRings.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemValuationSubringOfIsIntegral
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraBis
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open scoped nonZeroDivisors
namespace GlobalTheory.ProlongConj
section general
variable {Ω : Type} [Field Ω]
variable (S : Type) [CommRing S] [IsDomain S] [IsDedekindDomain S] [Algebra S Ω] [IsFractionRing S Ω]
def primeBelow (A : ValuationSubring Ω) (hS : ∀ s : S, algebraMap S Ω s ∈ A) : Ideal S :=
  (IsLocalRing.maximalIdeal A).comap ((algebraMap S Ω).codRestrict A hS)
instance isPrime_primeBelow (A : ValuationSubring Ω) (hS : ∀ s : S, algebraMap S Ω s ∈ A) :
    (primeBelow S A hS).IsPrime := by
  unfold primeBelow
  infer_instance
end general
section galois
end galois
end GlobalTheory.ProlongConj



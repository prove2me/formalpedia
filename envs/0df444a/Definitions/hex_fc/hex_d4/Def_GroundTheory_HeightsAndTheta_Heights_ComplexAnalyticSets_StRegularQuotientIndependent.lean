-- Prove2me | Definitions.hex_fc.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegularQuotientIndependent
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegularQuotientIndependent
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:16:10.081592+00:00
-- url     : https://prove2.me/theorems/fcd47600-728a-4fb2-b334-3e8421498606
-- title:
--   St Regular Quotient Independent
-- statement:
--   Definitions and structural lemmas for St Regular Quotient Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StRegularQuotientIndependent.lean

import Mathlib
import Definitions.hex_c8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFormalFibresRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open IsLocalRing
def RegularQuotientIndependent.Statement : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] (h : ℕ) (x : Fin h → S),
    (∀ i, x i ∈ maximalIdeal S) →
    (∀ a : Fin h → S, ∑ i, a i * x i ∈ maximalIdeal S ^ 2 → ∀ i, a i ∈ maximalIdeal S) →
      IsRegularLocalRing (S ⧸ Ideal.span (Set.range x))
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets



-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.TaylorExpansion.truncatedSeriesRingHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:11.591626+00:00
-- url     : https://prove2.me/submissions/46c3ca2a-456f-4ca0-92be-83fbfdf0fd75

import Mathlib
import Definitions.hex_d7.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_TaylorExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution FunctorialResolution.EmbeddedResolution.TaylorExpansion
variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra ℚ S]
theorem solution (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ) (J : Ideal S)
    (hN : 1 ≤ N) (hβ : β ^ N ∈ J) (f : R) :
    truncatedSeriesRingHom σ D β N J hN hβ f = Ideal.Quotient.mk J (truncatedSeries σ D β N f) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold truncatedSeriesRingHom; try unfold Ideal.Quotient.mk; try unfold truncatedSeries; first | rfl | simp_all | ring | omega | grind | aesop)

-- Prove2me | solution 2 for Formalism.CyclotomicNorms.CentralScalarSequence.prism_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:29:49.45684+00:00
-- url     : https://prove2.me/submissions/d52e8f53-31b1-4eff-8c14-9dfc85f7cdc0

import Definitions.hex_92.hex_fa.Def_Formalism_CyclotomicNorms_StatementA
import Definitions.hex_33.hex_aa.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_Central
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CyclotomicNorms
open Formalism.CyclotomicNorms.CentralScalarSequence
variable {G : Type} [Group G]
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
theorem solution [TopologicalSpace G] [TopologicalSpace W] [DiscreteTopology W] {n : ℕ}
    (z : G) (f : (Fin (n + 1) → G) → W) (hf : Continuous f) : Continuous (prism R z f) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold prism; first | fun_prop | continuity | measurability | simp_all | aesop)

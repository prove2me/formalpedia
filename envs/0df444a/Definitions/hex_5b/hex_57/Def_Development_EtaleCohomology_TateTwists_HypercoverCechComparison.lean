-- Prove2me | Definitions.hex_5b.hex_57.Def_Development_EtaleCohomology_TateTwists_HypercoverCechComparison
-- name    : Development_EtaleCohomology_TateTwists_HypercoverCechComparison
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T15:16:00.631445+00:00
-- url     : https://prove2.me/theorems/5b578797-4ae1-5407-93d4-9c2f6522e695
-- title:
--   Hypercover Cech Comparison
-- statement:
--   Definitions and structural lemmas for Hypercover Cech Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/HypercoverCechComparison.lean

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
def LateralTheory.EtaleFoundations.HypercoverCechComparison : Prop :=
  ∀ (R : Type) [CommRing R] (T : Type 1) [Category.{0} T] [HasFiniteWidePushouts T] (Ψ : T ⥤ PShᵒᵖ), (∀ n : ℕ, PreservesColimitsOfShape (WidePushoutShape (Fin (n + 1))) Ψ) → ∀ (U V : T) (g : U ⟶ V), Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} (Ψ.map g).unop → QuasiIso ((chains R).map (lev Ψ (coAug g)))



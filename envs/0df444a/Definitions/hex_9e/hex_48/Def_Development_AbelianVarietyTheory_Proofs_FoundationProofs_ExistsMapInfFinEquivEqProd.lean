-- Prove2me | Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T08:17:19.605287+00:00
-- url     : https://prove2.me/theorems/9e48a93a-1acf-5dbb-8613-3e10c1166e44
-- title:
--   Exists Map Inf Fin Equiv Eq Prod
-- statement:
--   Definitions and structural lemmas for Exists Map Inf Fin Equiv Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
namespace GlobalTheory.Orb
section Param
end Param
section Coord
variable {H X : Type} [Group H] [TopologicalSpace H] [NormedAddCommGroup X] [NormedSpace ℝ X]
def IsGroupCoord (c : H → X) : Prop :=
  Continuous c ∧ (∃ m : X × X → X, ContDiff ℝ ∞ m ∧ ∀ a b, c (a * b) = m (c a, c b)) ∧
    ∃ (U : Set X) (i : X → X), IsOpen U ∧ (∀ g, c g ∈ U) ∧ ContDiffOn ℝ ∞ i U ∧ ∀ g, c g⁻¹ = i (c g)
variable [IsTopologicalGroup H] {c : H → X} {f f' : H → ℂ}
variable [FiniteDimensional ℝ X]
variable [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
end Coord
section Mat
variable {H n : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Fintype n] [DecidableEq n]
  {ι : H →* Matrix n n ℂ} {f f' : H → ℂ}
variable [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
end Mat
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
end General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
section Arch
variable {w : InfinitePlace F} {f f' : GArch σ J w → ℂ}
end Arch
section Inf
variable {f f' : GInf σ J → ℂ}
end Inf
section Ad
variable {f f' : GAd σ J → ℂ}
end Ad
end GlobalTheory.Orb



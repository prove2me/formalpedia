-- Prove2me | Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:45:07.862361+00:00
-- url     : https://prove2.me/theorems/33fd1bbe-29b1-5128-960c-0a04dc3bd234
-- title:
--   PSections Dim Zero
-- statement:
--   Definitions and structural lemmas for PSections Dim Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
namespace SectionsDimZero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
def monVal (z : (Σ k, ι k) → Ω) (m : (Σ k, ι k) →₀ ℕ) : Ω :=
  ∏ p, z p ^ m p
def blockDeg (m : (Σ k, ι k) →₀ ℕ) (k : K) : ℕ :=
  ∑ i, m ⟨k, i⟩
def rt (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : (Σ k, ι k) → Ω :=
  fun p => y p / y ⟨p.1, c p.1⟩
end SectionsDimZero
end
end GroundTheory.Heights₂.Heights.HilbertSamuel



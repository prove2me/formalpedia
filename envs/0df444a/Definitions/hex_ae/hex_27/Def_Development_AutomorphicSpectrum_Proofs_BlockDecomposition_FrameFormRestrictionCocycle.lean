-- Prove2me | Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:37:33.189808+00:00
-- url     : https://prove2.me/theorems/ae27291f-2ed8-5433-9c8a-6593a535bbab
-- title:
--   Frame Form Restriction Cocycle
-- statement:
--   Definitions and structural lemmas for Frame Form Restriction Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FrameFormRestrictionCocycle.lean

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.GrPull
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ} {E : Frame Φ (d + 1)} (Q : Poly Φ) (σ : ∀ T : C, E.D ⟶ T)
variable {Fil : ℤ → IdF Φ.A}
end
end GlobalTheory.CompanionTheory.GrPull



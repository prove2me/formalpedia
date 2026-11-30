-- Prove2me | Definitions.hex_dd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelHeightBoundSection
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelHeightBoundSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:36:27.543197+00:00
-- url     : https://prove2.me/theorems/dd4c91af-a90d-55b2-8c9d-13b603879af1
-- title:
--   Siegel Height Bound Section
-- statement:
--   Definitions and structural lemmas for Siegel Height Bound Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelHeightBoundSection.lean

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_ff.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedDualVectorPairingBoundedMajorantStatement
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.SecBound
variable {k r : ℕ}
def midVec (k r : ℕ) (w : Fin (k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ := fun i =>
  if h : r ≤ i.val ∧ i.val ≤ r + k then w ⟨i.val - r, by omega⟩ else 0
def xVec (k r : ℕ) (x : Fin r → ℂ) : Fin (2 * r + k + 1) → ℂ := ∑ a, x a • bvec (eI k r a)
def yVec (k r : ℕ) (x : Fin r → ℂ) : Fin (2 * r + k + 1) → ℂ := ∑ a, x a • bvec (esI k r a)
end GlobalTheory.Amp.SecBound



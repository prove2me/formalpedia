-- Prove2me | Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:19:26.481164+00:00
-- url     : https://prove2.me/theorems/5f47142e-c56f-5f8a-98c3-141e00dee19e
-- title:
--   Exists Unitary Carries
-- statement:
--   Definitions and structural lemmas for Exists Unitary Carries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUnitaryCarries.lean

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
namespace GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
abbrev abv (P : HeightOneSpectrum (𝓞 E)) : AbsoluteValue E ℝ := NumberField.HeightOneSpectrum.adicAbv E P
def Carries (P : HeightOneSpectrum (𝓞 E)) (N : Submodule (𝓞 E) (Sp E n)) (M : Matrix (Fin n) (Fin n) E) : Prop :=
  M.det ≠ 0 ∧ ∀ x, M *ᵥ x ∈ stdAt E n P ↔ x ∈ localization₂ P.asIdeal N
variable [StarRing E]
end GlobalTheory.StdReps



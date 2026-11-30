-- Prove2me | Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:49:54.878419+00:00
-- url     : https://prove2.me/theorems/4ffdbbe1-338d-49ad-ac4a-2250b98c6f6d
-- title:
--   Isometry Op Norm Bounded By Two Frames
-- statement:
--   Definitions and structural lemmas for Isometry Op Norm Bounded By Two Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsometryOpNormBoundedByTwoFrames.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
def fam (b : ι → Fin n → ℂ) : Matrix (Fin n) ι ℂ := fun p i => b i p
def gram (H : Matrix (Fin n) (Fin n) ℂ) (b : ι → Fin n → ℂ) : Matrix ι ι ℂ := fun m i => herm H (b i) (b m)
variable [DecidableEq ι]
def proj (H : Matrix (Fin n) (Fin n) ℂ) (b : ι → Fin n → ℂ) (Ti : Matrix ι ι ℂ) (u : Fin n → ℂ) :
    Fin n → ℂ :=
  fam b *ᵥ (Ti *ᵥ ((fam b)ᴴ *ᵥ (H *ᵥ u)))
end GlobalTheory.SgInf.IsomBound
namespace GlobalTheory.SgInf
open IsomBound FrameBound
variable {k r : ℕ}
def isomConst (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r) : ℝ :=
  (∑ i, ∑ j, ‖(gramM k r z z' γ)⁻¹ i j‖) * (∑ i, eucl (gramVec k r z z' γ i)) +
    (1 + ∑ i, ∑ j, ‖(gramM k r z z' γ)⁻¹ i j‖) *
      (1 + (∑ i, ∑ j, ‖(gramM k r z z' γ)⁻¹ i j‖) * (∑ i, eucl (gramVec k r z z' γ i)) ^ 2)
end GlobalTheory.SgInf



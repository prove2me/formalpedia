-- Prove2me | Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:24:10.769885+00:00
-- url     : https://prove2.me/theorems/d311669f-f6d5-4316-a53a-f20fad88eb87
-- title:
--   Volume Period Torus Eq Det Imaginary
-- statement:
--   Definitions and structural lemmas for Volume Period Torus Eq Det Imaginary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
namespace GlobalTheory.PerVol
def reIm {g : ℕ} (z : Fin g → ℂ) : Fl g := Sum.elim (fun i => (z i).im) (fun i => (z i).re)
def perMat {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
  Matrix.fromBlocks (τ0.map Complex.im)ᵀ 0 (τ0.map Complex.re)ᵀ 1
end GlobalTheory.PerVol
namespace GlobalTheory.PerVol
end GlobalTheory.PerVol



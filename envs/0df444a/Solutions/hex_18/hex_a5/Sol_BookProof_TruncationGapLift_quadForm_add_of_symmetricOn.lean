-- Prove2me | solution 1 for BookProof.TruncationGapLift.quadForm_add_of_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-17T13:10:52.569583+00:00
-- url     : https://prove2.me/submissions/1fe78750-9950-4fbe-8ad8-0200e8816219

-- Generated from ChapterTruncationGapLift.lean — solution of BookProof.TruncationGapLift.quadForm_add_of_symmetricOn
import Mathlib
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.TruncationGapLift



noncomputable section


open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.BandEnclosure
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}

set_option maxHeartbeats 1000000 in
theorem solution (H : D →ₗ[ℂ] F) (hsym : SymmetricOn D H) (x w : D) :
    quadForm H (x + w) = quadForm H x + quadForm H w
      + 2 * (inner ℂ (x : F) (H w) : ℂ).re := by

  have hcross : (inner ℂ (w : F) (H x) : ℂ).re = (inner ℂ (x : F) (H w) : ℂ).re := by
    have h1 : (inner ℂ (H x) (w : F) : ℂ) = inner ℂ (x : F) (H w) := hsym x w
    have h2 : (inner ℂ (w : F) (H x) : ℂ) = starRingEnd ℂ (inner ℂ (H x) (w : F) : ℂ) :=
      (inner_conj_symm (𝕜 := ℂ) (w : F) (H x)).symm
    rw [h2, h1, Complex.conj_re]
  simp only [quadForm, Submodule.coe_add, map_add, inner_add_left, inner_add_right,
    Complex.add_re]
  rw [hcross]
  ring

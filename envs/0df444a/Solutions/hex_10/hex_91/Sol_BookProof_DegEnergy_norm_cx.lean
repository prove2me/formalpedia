-- Prove2me | solution 1 for BookProof.DegEnergy.norm_cx
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-05T17:38:07.90787+00:00
-- url     : https://prove2.me/submissions/f0e567e1-b739-462d-a92f-afdfd0246dc9

-- Generated from ChapterDegEnergyEstimate.lean — solution of BookProof.DegEnergy.norm_cx
import Mathlib
import Definitions.hex_89.hex_eb.Def_ChapterDegEnergyEstimate
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.DegEnergy




open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger
open BookProof.ConvolutionCalc
open BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}

variable {d : ℕ}
variable (S : Finset (Fin d))

set_option maxHeartbeats 1000000 in
theorem solution (χ : Vd d → ℝ) (x : Vd d) : ‖cx χ x‖ = |χ x| := by
  simp only [cx]
  exact Complex.norm_real (χ x)

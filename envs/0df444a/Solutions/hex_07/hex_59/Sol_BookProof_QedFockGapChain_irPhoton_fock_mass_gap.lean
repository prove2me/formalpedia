-- Prove2me | solution 1 for BookProof.QedFockGapChain.irPhoton_fock_mass_gap
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-04T22:58:06.095594+00:00
-- url     : https://prove2.me/submissions/896a84fa-ab7c-4476-afb9-4991d2e2c4f2

-- Generated from ChapterQedFockGapChain.lean — solution of BookProof.QedFockGapChain.irPhoton_fock_mass_gap
import Mathlib
import Definitions.hex_50.hex_87.Def_ChapterQedFockGapChain
import Theorems.hex_aa.hex_85.Thm_BookProof_QedFockGapChain_irPhotonDispersion_ge
import Theorems.hex_67.hex_45.Thm_BookProof_FockDiagonalGapChain_diag_fock_mass_gap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.QedFockGapChain



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FarisLavine
open BookProof.HermiteGalerkin BookProof.HermiteCore
open BookProof.FockDiagonalGapChain BookProof.YangMillsFriedrichs
open MeasureTheory
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.HermiteCore
open BookProof.YangMillsFriedrichs


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

set_option maxHeartbeats 1000000 in
theorem solution {mu : ℝ} (hmu : 0 < mu) (p : ℕ → ℝ) :
    (∃ (Dom : Submodule ℂ Fock) (A : Dom →ₗ[ℂ] Fock),
        IsPositiveSelfAdjointExtension
          (dGammaOp (opCol hermiteBasis
            (diagOnePart hermiteBasis (irPhotonDispersion mu p)))) A) ∧
      dGamma (opCol hermiteBasis (diagOnePart hermiteBasis (irPhotonDispersion mu p))) vac
          = 0 ∧
      (∀ u : FockAlg, u 0 = 0 →
        mu * ‖toLp u‖ ^ 2
          ≤ (inner ℂ (toLp u) (toLp (dGamma
              (opCol hermiteBasis
                (diagOnePart hermiteBasis (irPhotonDispersion mu p))) u)) : ℂ).re) ∧
      ∀ u : FockAlg, u 0 = 0 → u ≠ 0 →
        0 < (inner ℂ (toLp u) (toLp (dGamma
            (opCol hermiteBasis
              (diagOnePart hermiteBasis (irPhotonDispersion mu p))) u)) : ℂ).re := diag_fock_mass_gap hermiteBasis (irPhotonDispersion mu p) hmu (irPhotonDispersion_ge mu p)

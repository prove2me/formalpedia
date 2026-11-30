-- Prove2me | solution 1 for BookProof.FullQuadratic.fqTerm_hermiteMv
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T13:57:46.926256+00:00
-- url     : https://prove2.me/submissions/5f3bacb1-563f-4df7-8e29-2d775e97252d

-- Generated from ChapterFullQuadraticEsa.lean — solution of BookProof.FullQuadratic.fqTerm_hermiteMv
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Theorems.hex_4a.hex_e8.Thm_BookProof_FullQuadratic_weyl_hermiteMv_gen
import Theorems.hex_8a.hex_fe.Thm_BookProof_FullQuadratic_momsq_gen
import Theorems.hex_19.hex_6b.Thm_BookProof_FullQuadratic_xsq_gen
import Theorems.hex_c9.hex_c7.Thm_BookProof_FullQuadratic_weylxp_gen
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.FullQuadratic




open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.CarlemanTwoStep
open BookProof.CarlemanSimplex
open BookProof.ModeQuadratic
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.HermiteProductCore
open BookProof.YangMillsHermite

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (P Q S : Fin d → Fin d → ℝ) (i j : Fin d) (a : Fin d →₀ ℕ) :
    (((P i j : ℝ) : ℂ) • BookProof.YangMillsHermite.weylProd (momPoly i) (momPoly j)
      + ((Q i j : ℝ) : ℂ) • BookProof.YangMillsHermite.weylProd (mulXPoly i) (mulXPoly j)
      + ((S i j : ℝ) : ℂ) • BookProof.YangMillsHermite.weylProd (mulXPoly i) (momPoly j))
        (hermiteMv a)
      = fqAmp P Q S i j • hermiteMv (a + pvec i j)
        + ((starRingEnd ℂ) (fqMl P Q S i j) * (a i : ℂ)) • hermiteMv (shiftm a j i)
        + (fqMl P Q S i j * (a j : ℂ)) • hermiteMv (shiftm a i j)
        + ((starRingEnd ℂ) (fqAmp P Q S i j) * (a j : ℂ)
            * (((a - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℕ) : ℂ)) • hermiteMv (a - pvec i j)
        + (if i = j then (((Q i i + P i i / 4 : ℝ) : ℂ)) • hermiteMv a else 0) := by

  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [momsq_gen, xsq_gen, weylxp_gen,
    weyl_hermiteMv_gen (-1) (-1) i j a, weyl_hermiteMv_gen 1 1 i j a,
    weyl_hermiteMv_gen 1 (-1) i j a, fqAmp, fqMl]
  simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    push_cast
    module
  · simp only [if_neg hij, add_zero]
    push_cast
    module

-- Prove2me | solution 1 for BookProof.HermiteCarleman.mixOp_hermiteCore
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-27T05:42:19.300908+00:00
-- url     : https://prove2.me/submissions/88d72cfc-fcfd-406c-95c1-0249940a9bc1

-- Generated from ChapterHermiteCarlemanEsa.lean — theorem BookProof.HermiteCarleman.mixOp_hermiteCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Theorems.hex_ce.hex_66.Thm_BookProof_HyperbolicQuadratic_quadOp_hermiteMvLp
import Definitions.hex_d6.hex_43.Def_ChapterHermiteCarlemanEsa
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore
open BookProof.HermiteRelative
open BookProof.HyperbolicQuadratic
open BookProof.HermiteCarleman



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {u : (Fin d →₀ ℕ) → ℂ} {lam : (Fin d →₀ ℕ) → ℝ} {amp : Fin d → ℂ} {z : ℂ}
theorem solution (c b b' : Fin d → ℝ) (a : Fin d →₀ ℕ) :
    mixOp c b b' (hermiteCore a)
      = ((quadSymbol c a : ℝ) : ℂ) • hermiteMvLp a
        + ∑ i, ((foAmp b b' i * ((Real.sqrt ((a i : ℝ) + 1) : ℝ) : ℂ))
                  • hermiteMvLp (a + Finsupp.single i 1)
                + ((starRingEnd ℂ) (foAmp b b' i) * ((Real.sqrt ((a i : ℝ)) : ℝ) : ℂ))
                  • hermiteMvLp (a - Finsupp.single i 1)) := by
  have h : hermiteMvLp a ∈ polyGaussCore (d := d) := (hermiteCore_coe a) ▸ (hermiteCore a).2
  show quadOp c (hermiteCore a) + foOp b b' (hermiteCore a) = _
  rw [foOp_hermiteCore, ← hermiteCore_eq a h, BookProof.HyperbolicQuadratic.quadOp_hermiteMvLp c a h]

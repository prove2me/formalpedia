-- Prove2me | Definitions.hex_7c.hex_6d.Def_Prove2MePointDegreeSpectrum
-- name    : Prove2MePointDegreeSpectrum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:31:03.403755+00:00
-- url     : https://prove2.me/theorems/7c6d0596-7bb8-585c-8a21-e53cbeafd0dc
-- title:
--   Erdős–Gyárfás’s linear deficit in the point-degree spectrum — definitions
-- statement:
--   A line has at least two points and omits at least one. Every distinct pair lies on exactly one line. The degree spectrum counts distinct counts of lines through a point.
-- source:
--   András Gyárfás, Erdős Problems on Irregularities of Line Sizes and Point Degrees, §3, Problems 2 and 3, https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf

import Mathlib

namespace Prove2MePointDegreeSpectrum

def LinearSpace {n : ℕ} (lines : Finset (Finset (Fin n))) : Prop :=
  (∀ L ∈ lines, 2 ≤ L.card ∧ L.card < n) ∧
  ∀ x y : Fin n, x ≠ y → ∃! L : Finset (Fin n), L ∈ lines ∧ x ∈ L ∧ y ∈ L

def degree {n : ℕ} (lines : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (lines.filter (fun L => x ∈ L)).card

def degreeSpectrum {n : ℕ} (lines : Finset (Finset (Fin n))) : ℕ :=
  (Finset.univ.image (degree lines)).card

abbrev Point := ℝ × ℝ

def Collinear (p q x : Point) : Prop :=
  (q.1-p.1)*(x.2-p.2) = (q.2-p.2)*(x.1-p.1)

noncomputable def radialDegree (V : Finset Point) (p : Point) : ℕ := by
  classical
  exact ((V.erase p).image (fun q => V.filter (Collinear p q))).card

noncomputable def planarSpectrum (V : Finset Point) : ℕ :=
  (V.image (radialDegree V)).card

end Prove2MePointDegreeSpectrum



-- Prove2me | Definitions.hex_79.hex_b6.Def_AsymptoticSpectra_Defs
-- name    : AsymptoticSpectra_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-17T18:23:12.957574+00:00
-- url     : https://prove2.me/theorems/79b606f0-4a70-5822-9187-8aa124c036b6
-- title:
--   Asymptotic spectrum of rectangular matrix multiplication
-- statement:
--   A campaign-seed framework tying the asymptotic spectrum Xrect of rectangular matrix multiplication to the MM tensors via monotone semiring homomorphisms: a semiring S with Strassen preorder, the MM tensors, monotone homomorphisms with evaluation, Xrect defined as the triples of values at MM_{1,1,2}, MM_{1,2,1}, MM_{2,1,1}, and positivity. Also logXrect (coordinatewise-log image) and centerTriangle (conv {(1,1,0),(1,0,1),(0,1,1)}). The genuine semiring/spectrum machinery is the campaign's work.
-- source:
--   https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonZu_Final_Draft_Oct2023.pdf

import Mathlib

namespace AsymptoticSpectra

/-- The asymptotic-spectrum framework for rectangular matrix multiplication (campaign-seed
interface): the semiring of MM tensors with the Strassen preorder, monotone homomorphisms,
and the spectrum Xrect tied to the MM tensors via those homomorphisms. The genuine
semiring/spectrum machinery is the campaign's work. -/
structure RectMMSpectrum where
  S : Type
  [instSemiring : Semiring S]
  [instPreorder : Preorder S]
  MM : ℕ → ℕ → ℕ → S
  MonotoneHom : Type
  eval : MonotoneHom → S → ℝ
  /-- The asymptotic spectrum: triples of values of monotone homomorphisms at the
  three 2-dimensional matrix-multiplication tensors. -/
  Xrect : Set (ℝ × ℝ × ℝ)
  spectrum : Xrect = {x | ∃ φ : MonotoneHom,
    x = (eval φ (MM 1 1 2), eval φ (MM 1 2 1), eval φ (MM 2 1 1))}
  pos : ∀ x ∈ Xrect, 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2

/-- The coordinatewise-log image of the spectrum. -/
noncomputable def logXrect (A : RectMMSpectrum) : Set (ℝ × ℝ × ℝ) :=
  (fun x => (Real.log x.1, Real.log x.2.1, Real.log x.2.2)) '' A.Xrect

/-- The triangle of centers: conv {(1,1,0),(1,0,1),(0,1,1)}. -/
noncomputable def centerTriangle : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ {(1,1,0),(1,0,1),(0,1,1)}

end AsymptoticSpectra



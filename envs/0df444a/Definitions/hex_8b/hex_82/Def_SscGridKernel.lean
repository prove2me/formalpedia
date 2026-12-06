-- Prove2me | Definitions.hex_8b.hex_82.Def_SscGridKernel
-- name    : SscGridKernel
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:02.2989+00:00
-- url     : https://prove2.me/theorems/8b8241aa-c470-5026-8445-f7b93d14eb51
-- title:
--   Cauchy kernel on the centered residue grid
-- statement:
--   The kernel polynomial omits the displacement factor and normalizes by the derivative at the grid origin. Centering the consecutive integer representatives gives the signed interpolation parameters.

import Definitions.hex_be.hex_ed.Def_SscLocalJets

namespace Ssc.D1

/-- Use the block of consecutive representatives with the node b as origin.
Choosing b to be the middle index yields the grid from -L through L-1. -/
def centeredGridRep {a : ℕ} (b t : Grid a) : ℤ :=
  ((b+t).val:ℤ) - (b.val:ℤ)

/-- The kernel entry for the displacement represented by slot r, with origin b. -/
noncomputable def kernelPolynomial {a : ℕ} (b r : Grid a) : Polynomial ℚ :=
  Polynomial.C ((derivativeAt b:ℚ)⁻¹) * (Finset.univ.erase r).prod (fun q =>
    Polynomial.X + Polynomial.C ((b.val:ℚ)-q.val))

/-- Positions in different packets have zero interaction. Otherwise the packed positions
specify the omitted displacement in the Cauchy kernel. -/
noncomputable def portKernel {K : Type} [CommRing K] [Algebra ℚ K] {a : ℕ}
    (b : Grid a) : Option (Grid a) → Polynomial K
  | none => 0
  | some r => (kernelPolynomial b r).map (algebraMap ℚ K)

/-- The deformation polynomial of one call, with its original vertex products on the
independent left and right assignments. -/
noncomputable def callPolynomial {K : Type} [CommRing K] [Algebra ℚ K] {a n : ℕ}
    (b : Grid a) (slot : Fin n → Fin n → Option (Grid a))
    (A B : (Fin n → Bool) → K) : Polynomial K :=
  deformation (fun y => Polynomial.C (A y)) (fun x => Polynomial.C (B x))
    (fun i j => portKernel b (slot i j))

end Ssc.D1



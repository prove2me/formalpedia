-- Prove2me | Definitions.hex_e0.hex_51.Def_Prove2MeCirculantPermanents
-- name    : Prove2MeCirculantPermanents
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:52:24.224678+00:00
-- url     : https://prove2.me/theorems/e051a38f-53f8-5bff-863e-c9f62f3f8ce2
-- title:
--   Németh–Seberry–Shu distinct permanent values of binary circulants — definitions
-- statement:
--   For a support of residues modulo p, put a one in row i and column j precisely when j−i lies in the support and a zero otherwise. Take the finite image of all supports under the permanent of their matrices.
-- source:
--   Németh, Seberry and Shu (1979), p. 181, conjectured O(p) distinct permanent values at prime order, https://documents.uow.edu.au/~jennie/WEBPDF/071_1979.pdf

import Mathlib

namespace Prove2MeCirculantPermanents

def circulant (p : ℕ) (S : Finset (Fin p)) : Matrix (Fin p) (Fin p) ℕ := by
  classical
  exact fun i j => if ∃ s ∈ S, (i.val+s.val) % p = j.val then 1 else 0

noncomputable def permanentValues (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ.powerset : Finset (Finset (Fin p))).image
    (fun S => Matrix.permanent (circulant p S))

end Prove2MeCirculantPermanents



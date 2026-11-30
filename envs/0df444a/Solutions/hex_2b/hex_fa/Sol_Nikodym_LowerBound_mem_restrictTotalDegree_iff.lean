-- Prove2me | solution 1 for Nikodym.LowerBound.mem_restrictTotalDegree_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:38:44.886393+00:00
-- url     : https://prove2.me/submissions/babf3614-cbe7-440d-ab83-ab467de818b1

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {f : MvPolynomial (Fin d) K} :
    f ∈ restrictTotalDegree (Fin d) K t ↔ f.totalDegree ≤ t :=
  mem_restrictTotalDegree _ _ _
end Nikodym.LowerBound

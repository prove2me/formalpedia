-- Prove2me | solution 1 for Nikodym.LowerBound.degree_pos_of_eventually_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:52:58.851236+00:00
-- url     : https://prove2.me/submissions/665c7784-8cdc-4c10-ba8b-81f83c5abf8d

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Theorems.hex_7c.hex_8f.Thm_Nikodym_LowerBound_degree_eq_of_eventually_bounds

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ} {e : Fin Δ → ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hΔ : 0 < Δ)
    (hlow : ∀ᶠ t : ℕ in atTop, ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t)
    (hup : ∀ᶠ t : ℕ in atTop, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) :
    0 < degree I :=
  (degree_eq_of_eventually_bounds hΔ hlow hup).symm ▸ hΔ
end Nikodym.LowerBound

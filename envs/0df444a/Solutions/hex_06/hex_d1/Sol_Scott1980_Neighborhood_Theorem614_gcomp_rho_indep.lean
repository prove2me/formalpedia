-- Prove2me | solution 1 for Scott1980.Neighborhood.Theorem614.gcomp_rho_indep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:12:53.877132+00:00
-- url     : https://prove2.me/submissions/43367fc4-b0ad-484d-8d5d-b3c1e97130b7

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
import Theorems.hex_b3.hex_5a.Thm_Scott1980_Neighborhood_Theorem614_gcomp_rho_zero_indep
import Theorems.hex_55.hex_c0.Thm_Scott1980_Neighborhood_Theorem614_gcomp_rho_succ

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}
namespace Scott1980.Neighborhood.Theorem614
theorem _root_.solution (s : Setup.{w}) (hΓ : ∀ X, s.Γ.mem X → X = s.Γ.master)
    (B : TAlgebra s.T) (g g' : AlgHom (colimAlg s) B)
    (hg : IsStrict g.hom) (hg' : IsStrict g'.hom) (n : ℕ) :
    g.hom.comp (rho s n) = g'.hom.comp (rho s n) := by
  induction n with
  | zero => exact gcomp_rho_zero_indep s hΓ B hg hg'
  | succ k ih => rw [gcomp_rho_succ s B g k, gcomp_rho_succ s B g' k, ih]
end Scott1980.Neighborhood.Theorem614

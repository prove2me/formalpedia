-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.ActLattice_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:54:30.606398+00:00
-- url     : https://prove2.me/submissions/a299bf6e-c441-4847-8a9b-3e2293d3e91b

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_cf.hex_56.Thm_Formalism_CohomologicalDescent_Symmetrization_ActSpec_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (h3 : MuEquivariant) (h4 : WordSpec) : ActLattice := by
  intro O K V P R _ _ _ _ _ _ _ _ _ _ _ _ S n DelL y hy
  have hA := (ActSpec_of h3 h4 K V P R S n).1
  have hadd : S.act n (∑ m, Pi.single m (y m)) = ∑ m, S.act n (Pi.single m (y m)) := by
    unfold HidaSetting.act
    rw [map_sum, map_sum, Finset.smul_sum]
  have hy' : S.act n y = ∑ m, S.act n (Pi.single m (y m)) := by
    rw [← hadd, Finset.univ_sum_single]
  rw [hy']
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [hA]
  have hne : ((mfact m : ℕ) : K) ≠ 0 := by
    unfold mfact
    exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ => Nat.factorial_ne_zero _)
  have e : S.Fs m ((y m : S.W) : V) = (mfact m) • (((mfact m : K)⁻¹) • S.Fs m ((y m : S.W) : V)) := by
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [e]
  have hm : ((mfact m : K)⁻¹) • S.Fs m ((y m : S.W) : V) ∈ S.DeltaN n DelL :=
    Submodule.subset_span ⟨m, y m, hy m, rfl⟩
  exact nsmul_mem hm _
end Formalism.CohomologicalDescent.Symmetrization

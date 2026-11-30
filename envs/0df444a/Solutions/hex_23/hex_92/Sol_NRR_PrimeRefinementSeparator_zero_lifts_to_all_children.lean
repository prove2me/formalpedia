-- Prove2me | solution 1 for NRR.PrimeRefinementSeparator.zero_lifts_to_all_children
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:19:40.855289+00:00
-- url     : https://prove2.me/submissions/c24d2084-2e4c-41f0-8c1c-d75cae8e500a

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Theorems.hex_ce.hex_3a.Thm_NRR_PrimeRefinementSeparator_zero_toNiceMV_iff
import Theorems.hex_c3.hex_9d.Thm_NRR_NiceMV_mem_allChildrenZeroSet_iff
import Theorems.hex_4d.hex_20.Thm_NRR_PrimeConfigurationModel_mem_allChildrenZeroSet_iff
import Theorems.hex_9d.hex_57.Thm_NRR_TopBottomSeparator_zero_toNiceMV_iff


set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeRefinementSeparator
variable {M : PrimeConfigurationModel hp} {hA : 0 < A}
variable {φ : NiceMV (BodySpace K (A / (p : ℝ)))}
variable (S : PrimeRefinementSeparator (hp := hp) (K := K) (A := A)
  (M := M) (hA := hA) φ)
namespace NRR.PrimeRefinementSeparator
theorem _root_.solution
    [Nonempty (BodySpace K A)]
    {C : BodySpace K A} {y : SignedInterval}
    (hy : S.toNiceMV.Zero C y) :
    ∃ x : M.Point,
      ∀ i : Fin p,
        φ.Zero (EMP.VariableBody.child M.sites hA hp.pos (C, x) i) y := by
  have hcarrier : (C, y) ∈ S.separator.carrier :=
    (S.zero_toNiceMV_iff C y).mp hy
  obtain ⟨x, hx⟩ := S.lifts C y hcarrier
  refine ⟨x, ?_⟩
  exact (M.mem_allChildrenZeroSet_iff hA φ ((C, x), y)).mp hx
end NRR.PrimeRefinementSeparator

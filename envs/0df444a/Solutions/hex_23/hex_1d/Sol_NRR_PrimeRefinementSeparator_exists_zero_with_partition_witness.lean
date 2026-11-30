-- Prove2me | solution 1 for NRR.PrimeRefinementSeparator.exists_zero_with_partition_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:32:17.55456+00:00
-- url     : https://prove2.me/submissions/eae7768a-b824-4ff2-941a-18583ac6c17c

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Theorems.hex_ce.hex_3a.Thm_NRR_PrimeRefinementSeparator_zero_toNiceMV_iff
import Theorems.hex_cc.hex_d4.Thm_NRR_PrimeRefinementSeparator_zero_lifts_to_partition_witness
import Theorems.hex_62.hex_83.Thm_NRR_TopBottomSeparator_exists_mem_fiber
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
    (C : BodySpace K A) :
    ∃ y : SignedInterval,
      S.toNiceMV.Zero C y ∧
        ∃ x : M.Point,
          ∃ W : EMP.VariableBody.Witness M.sites hA hp.pos (C, x),
            ∀ i : Fin p, φ.Zero (W.child i) y := by
  obtain ⟨y, hy⟩ := S.separator.exists_mem_fiber C
  have hzero : S.toNiceMV.Zero C y :=
    (S.zero_toNiceMV_iff C y).mpr hy
  exact ⟨y, hzero, S.zero_lifts_to_partition_witness hzero⟩
end NRR.PrimeRefinementSeparator

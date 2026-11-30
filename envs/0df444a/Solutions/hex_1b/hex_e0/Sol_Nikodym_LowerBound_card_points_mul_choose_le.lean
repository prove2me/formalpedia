-- Prove2me | solution 1 for Nikodym.LowerBound.card_points_mul_choose_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:38:00.238133+00:00
-- url     : https://prove2.me/submissions/21725cea-3485-4c64-81eb-2535aaedc0ff

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Theorems.hex_b0.hex_d5.Thm_Nikodym_LowerBound_sum_jetDim_le_hilbert


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime)
variable [DecidablePred fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)]
include H hI
namespace Nikodym.LowerBound
theorem _root_.solution {r : ℕ} (hr : 1 ≤ r) :
    #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)) *
        (r + quotDim I - 1).choose (quotDim I) ≤
      degree I *
        (Fintype.card F * (r - 1) + d * (Fintype.card F - 1) + quotDim I).choose (quotDim I) :=
  calc #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)) *
        (r + quotDim I - 1).choose (quotDim I)
      = #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)) •
          (r + quotDim I - 1).choose (quotDim I) := (smul_eq_mul _ _).symm
    _ ≤ ∑ x ∈ univ.filter (fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)),
          jetDim I (liftPt x) r :=
        card_nsmul_le_sum _ _ _ fun _ hx ↦ H.choose_le_jetDim I hI _ (mem_filter.mp hx).2 r hr
    _ ≤ ∑ x : Fin d → F, jetDim I (liftPt x) r := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ hilbert I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)) :=
        sum_jetDim_le_hilbert I r
    _ ≤ _ := H.hilbert_le_degree_mul_choose I hI _
end Nikodym.LowerBound

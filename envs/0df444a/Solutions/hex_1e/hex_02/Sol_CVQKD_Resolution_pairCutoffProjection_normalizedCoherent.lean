-- Prove2me | solution 1 for CVQKD.Resolution.pairCutoffProjection_normalizedCoherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:21.28932+00:00
-- url     : https://prove2.me/submissions/4a3b0df6-2279-4fff-9bc7-9b8fc0e3ff3c

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_4b.hex_78.Thm_CVQKD_Resolution_normalizedCoherent_physicalProjection
import Theorems.hex_87.hex_d4.Thm_CVQKD_Resolution_normalizedCutoff_inner_sector
import Theorems.hex_77.hex_37.Thm_CVQKD_Resolution_pairSector_support

noncomputable section

section
open scoped BigOperators ComplexOrder
open MvPolynomial

namespace CVQKD.Resolution
open CVQKD.Fock

private theorem physicalProjection_eq_self_of_mem_pairSector (n k : ℕ) (u : PhysicalSpace n)
    (hu : u ∈ pairSector n k) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k) u = u := by
  ext d
  rw [occupationProjection_apply]
  split_ifs with hd
  · rfl
  · exact (pairSector_support n k u hu d hd).symm
end CVQKD.Resolution
end

open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 0 < n)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) (K : ℕ) :
    pairCutoffProjection n K (normalizedCoherent n A) = normalizedCutoff n K A := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (normalizedCutoff_mem_pairCutoff n K A)
  intro w hw
  obtain ⟨v, hv, hsum⟩ := pairCutoff_decomposition n K w hw
  rw [← hsum, inner_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [inner_sub_left, normalizedCutoff_inner_sector n K k A
    (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) _ (hv k),
    ← normalizedCoherent_physicalProjection n hn A hA k,
    occupationProjection_selfAdjoint, physicalProjection_eq_self_of_mem_pairSector n k _ (hv k),
    sub_self]

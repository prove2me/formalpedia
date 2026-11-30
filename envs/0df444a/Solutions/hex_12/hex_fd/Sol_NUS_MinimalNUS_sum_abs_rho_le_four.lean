-- Prove2me | solution 1 for NUS.MinimalNUS.sum_abs_rho_le_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:43:01.166612+00:00
-- url     : https://prove2.me/submissions/e87640ad-f0a8-46cc-877f-f3ddebcddaea

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_6a.hex_3c.Thm_NUS_sum_abs_uvec_le_two

set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
namespace MinimalNUS
theorem _root_.solution {p n : ℕ} (S : MinimalNUS p n)
    (P : S.Pairing) (t : Sym2 (Fin n)) : ∑ i, |S.rho P t i| ≤ 4 := by
  have ht := sum_abs_uvec_le_two t
  have hmu := sum_abs_uvec_le_two (P.μ t)
  calc
    ∑ i, |S.rho P t i| ≤ ∑ i, (|uvec t i| + |uvec (P.μ t) i|) := by
      apply Finset.sum_le_sum
      intro i hi
      exact abs_sub _ _
    _ = (∑ i, |uvec t i|) + ∑ i, |uvec (P.μ t) i| := Finset.sum_add_distrib
    _ ≤ 4 := by omega
end MinimalNUS
end NUS

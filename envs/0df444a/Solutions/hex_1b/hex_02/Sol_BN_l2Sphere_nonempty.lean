-- Prove2me | solution 1 for BN.l2Sphere_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:29.247097+00:00
-- url     : https://prove2.me/submissions/3880a91c-3a06-423f-9377-bdb19974a2f6

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Theorems.hex_e1.hex_b9.Thm_BN_mem_l2Sphere
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
namespace BN
theorem _root_.solution [Nonempty n] : (l2Sphere : Set (n → ℝ)).Nonempty := by
  let i0 : n := Classical.arbitrary n
  refine ⟨Pi.single i0 (1 : ℝ), ?_⟩
  rw [mem_l2Sphere, Fintype.sum_eq_single i0]
  · simp
  · intro j hj
    simp [hj]
end BN

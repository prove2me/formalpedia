-- Prove2me | solution 1 for DiskNice.fderiv_add_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:34.474463+00:00
-- url     : https://prove2.me/submissions/127405e0-a9d9-4641-a93e-529e35906f58

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (hw : DiskNice w) (hv : DiskNice v) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (c : ℝ) :
    fderiv ℝ (fun y => w y + c * v y) z = fderiv ℝ w z + c • fderiv ℝ v z := by
  have h1 := ((hw.contDiffAt hz).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hv.contDiffAt hz).differentiableAt (by norm_num)).hasFDerivAt
  exact (h1.add (h2.const_mul c)).fderiv
end DiskNice

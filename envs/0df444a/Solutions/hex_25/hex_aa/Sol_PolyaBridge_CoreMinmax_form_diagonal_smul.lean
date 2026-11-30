-- Prove2me | solution 1 for PolyaBridge.CoreMinmax.form_diagonal_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:18.202901+00:00
-- url     : https://prove2.me/submissions/47dbc673-8c16-42d2-901b-92310147bbc7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CoreMinmax
theorem _root_.solution (B : V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ) (v : V) :
    B (r • v) (r • v) = r ^ 2 * B v v := by
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
end PolyaBridge.CoreMinmax

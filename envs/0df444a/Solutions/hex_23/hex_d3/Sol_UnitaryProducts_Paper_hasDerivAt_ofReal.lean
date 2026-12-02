-- Prove2me | solution 1 for UnitaryProducts.Paper.hasDerivAt_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:08:05.967386+00:00
-- url     : https://prove2.me/submissions/5b2a182f-ceb4-4fa0-8ec2-fe2458612fdc

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions

set_option autoImplicit true
@[expose] public section
public section
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution (τ : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 τ := by
  simpa using (hasDerivAt_id' τ).ofReal_comp
end UnitaryProducts.Paper

-- Prove2me | solution 1 for DirichletBridge.complexCoreFunction_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:13.163361+00:00
-- url     : https://prove2.me/submissions/bc55ebf5-c60b-4208-86ce-220e1515bdb7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (complexCoreFunction Ω p) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z => ((p.1 : ℂ → ℝ) z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp p.1.property.1
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun z => ((p.2 : ℂ → ℝ) z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp p.2.property.1
  exact hu.add (contDiff_const.mul hv)
end DirichletBridge

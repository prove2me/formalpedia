-- Prove2me | solution 1 for DirichletBridge.complexCoreFunction_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:20.443877+00:00
-- url     : https://prove2.me/submissions/680db4d0-f315-424f-8243-0ce146614c58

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
    HasCompactSupport (complexCoreFunction Ω p) := by
  have hu : HasCompactSupport (fun z => ((p.1 : ℂ → ℝ) z : ℂ)) :=
    p.1.property.2.1.comp_left Complex.ofReal_zero
  have hv : HasCompactSupport (fun z => Complex.I * ((p.2 : ℂ → ℝ) z : ℂ)) :=
    p.2.property.2.1.comp_left (g := fun x : ℝ => Complex.I * (x : ℂ)) (by simp)
  exact hu.add hv
end DirichletBridge

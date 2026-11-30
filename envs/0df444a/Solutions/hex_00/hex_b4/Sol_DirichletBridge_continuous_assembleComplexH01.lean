-- Prove2me | solution 1 for DirichletBridge.continuous_assembleComplexH01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:19.852251+00:00
-- url     : https://prove2.me/submissions/5e7da96c-c8f1-4072-9fc8-45bcac7dcfeb

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_f6.hex_f8.Thm_DiskNice_smul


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
theorem _root_.solution (Ω : Set ℂ) :
    Continuous (fun p : H01 Ω × H01 Ω => assembleComplexH01 Ω p.1 p.2) := by
  apply Continuous.subtype_mk
  have hc : Continuous (fun _ : H01 Ω × H01 Ω => (Complex.I : ℂ)) := continuous_const
  convert (((ofRealJet Ω).continuous.comp
      ((realDomainJet Ω).continuous.comp continuous_fst)).add
    (hc.smul ((ofRealJet Ω).continuous.comp
      ((realDomainJet Ω).continuous.comp continuous_snd)))) using 1 <;>
    funext x <;> rfl
end DirichletBridge

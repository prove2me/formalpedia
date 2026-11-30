-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonLSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:09:24.21746+00:00
-- url     : https://prove2.me/submissions/200b5d39-ec4b-42ff-9432-4cb00ed14a4c

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Theorems.hex_6b.hex_ae.Thm_DirichletTransform_analyticAt_regCarlsonLSlit_comp

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonLSlit t b) carlsonRSlitDomain :=
  fun _ hz => analyticAt_regCarlsonLSlit_comp analyticAt_const analyticAt_const analyticAt_id hz
end DirichletTransform

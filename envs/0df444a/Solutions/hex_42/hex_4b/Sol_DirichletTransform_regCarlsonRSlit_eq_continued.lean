-- Prove2me | solution 1 for DirichletTransform.regCarlsonRSlit_eq_continued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:40:42.069157+00:00
-- url     : https://prove2.me/submissions/1692771a-fd7b-4ae0-b5ff-529cc68b9206

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_88.hex_3e.Thm_DirichletTransform_isCarlsonRSlitContinuation_regCarlsonRSlit

set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRSlit t b z = regCarlsonRContinued t z hz b :=
  (isCarlsonRSlitContinuation_regCarlsonRSlit t b).2 z hz
end DirichletTransform

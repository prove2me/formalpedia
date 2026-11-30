-- Prove2me | solution 1 for DirichletTransform.IsCarlsonRSlitContinuation.eqOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:07:35.777185+00:00
-- url     : https://prove2.me/submissions/fe8f6d92-38f4-4fc8-8af9-74ad21139be1

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Theorems.hex_88.hex_ba.Thm_DirichletTransform_eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane

set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsCarlsonRSlitContinuation
theorem _root_.solution {t : ℂ} {b : ι → ℂ} {F G : (ι → ℂ) → ℂ}
    (hF : IsCarlsonRSlitContinuation t b F) (hG : IsCarlsonRSlitContinuation t b G) :
    Set.EqOn F G carlsonRSlitDomain :=
  eqOn_carlsonRSlitDomain_of_eqOn_rightHalfPlane hF.1 hG.1
    (fun z hz => (hF.2 z hz).trans (hG.2 z hz).symm)
end IsCarlsonRSlitContinuation
end DirichletTransform

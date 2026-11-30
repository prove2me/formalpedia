-- Prove2me | solution 1 for DirichletTransform.analyticAt_carlsonPartialDeriv_regCarlsonLSlit_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:03:51.429372+00:00
-- url     : https://prove2.me/submissions/be320396-ed7f-453e-8307-bafb1d5e5e55

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
public import Theorems.hex_a3.hex_fd.Thm_DirichletTransform_analyticOnNhd_carlsonPartialDeriv_regCarlsonLSlit_joint

set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {t : E → ℂ} {b z : E → ι → ℂ} {p : E}
    (ht : AnalyticAt ℂ t p) (hb : AnalyticAt ℂ b p) (hz : AnalyticAt ℂ z p)
    (hslit : z p ∈ carlsonRSlitDomain) (i : ι) :
    AnalyticAt ℂ (fun q => carlsonPartialDeriv i (regCarlsonLSlit (t q) (b q)) (z q)) p := by
  let f : E → Option (ι ⊕ ι) → ℂ := fun q k => k.elim (t q) (Sum.elim (b q) (z q))
  have hf : AnalyticAt ℂ f p := by
    apply analyticAt_pi_iff.mpr
    intro k
    cases k with
    | none => exact ht
    | some k =>
      cases k with
      | inl j => exact (analyticAt_pi_iff.mp hb) j
      | inr j => exact (analyticAt_pi_iff.mp hz) j
  exact (analyticOnNhd_carlsonPartialDeriv_regCarlsonLSlit_joint i (f p) hslit).comp_of_eq hf rfl
end DirichletTransform

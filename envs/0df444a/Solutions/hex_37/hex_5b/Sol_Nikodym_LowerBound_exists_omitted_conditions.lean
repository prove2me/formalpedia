-- Prove2me | solution 1 for Nikodym.LowerBound.exists_omitted_conditions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:47:18.871632+00:00
-- url     : https://prove2.me/submissions/4ed815d9-cd85-4a8d-af16-36abb5890619

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Theorems.hex_84.hex_0e.Thm_Nikodym_LowerBound_omittedJetsLinearMap_apply
import Theorems.hex_bf.hex_ec.Thm_Nikodym_LowerBound_ker_omittedJetsLinearMap_ne_bot
import Theorems.hex_0e.hex_0b.Thm_Nikodym_LowerBound_exists_notMem_of_ne_zero
import Theorems.hex_c4.hex_6c.Thm_Nikodym_LowerBound_gridJetsLinearMap_mk
import Theorems.hex_08.hex_2d.Thm_Nikodym_LowerBound_jetsLinearMap_apply
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.gridJetsLinearMap_mk
attribute [local simp] Nikodym.LowerBound.jetsLinearMap_apply
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


attribute [local simp] Nikodym.LowerBound.omittedJetsLinearMap_apply

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]
omit [DecidableEq (Fin d → F)]
namespace Nikodym.LowerBound
theorem _root_.solution
    (hlt : hilbert I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)) <
      hilbert I T + ∑ b ∈ B₀, jetDim I (liftPt b) r) :
    ∃ g ∈ restrictTotalDegree (Fin d) K T, g ∉ I ∧
      ∀ x : Fin d → F, x ∉ B₀ → g ∈ jetIdeal I (liftPt x) r := by
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (ker_omittedJetsLinearMap_ne_bot I r B₀ T hlt)
  have hv0' : (v : MvPolynomial (Fin d) K ⧸ I) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  obtain ⟨g, hg, hgI, hgv⟩ := exists_notMem_of_ne_zero v.2 hv0'
  refine ⟨g, hg, hgI, fun x hx ↦ ?_⟩
  rw [LinearMap.mem_ker] at hv
  have := congr_fun hv ⟨x, hx⟩
  rw [omittedJetsLinearMap_apply, ← hgv, gridJetsLinearMap_mk] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this
end Nikodym.LowerBound

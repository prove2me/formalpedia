-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.dirac_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:26:56.773685+00:00
-- url     : https://prove2.me/submissions/2a0f61a8-5788-4b1d-b3e4-512d8c23cbef

import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_98.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FockWeightWedgeLowerModes
import Theorems.hex_07.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dirac_block
import Theorems.hex_75.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_exists_nonzero_physical_highestWeight_vector_tensFock
import Theorems.hex_ca.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_cpT_cmT_isCAR
import Theorems.hex_f6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_eT_commutesCAR
import Theorems.hex_14.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_eT_isGlRep
import Theorems.hex_21.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_kernel_lemma
import Theorems.hex_4b.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_ssh_casimir_eT
import Theorems.hex_4b.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_tform_D
import Theorems.hex_23.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_tform_self_re_nonneg
import Theorems.hex_27.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_tform_self_re_pos
import Theorems.hex_3f.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_tform_smul_right
import Theorems.hex_11.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_two_D_sq_khw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hg : Gap3 ε lam)
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
    (hE : IsGlRep E) (hU : IsInfUnitary ε E) {Ph : Finset (Fin n × Fin n)} (hPh : IsPosNC ε Ph)
    (hne : Ph.Nonempty) {W : Submodule ℂ M} (hW : IsKIrrHW ε E (lowK ε lam - phSum Ph) W)
    (hc : ∀ v ∈ W, casimir E v = (casVal lam : ℂ) • v) : False := by
  classical
  have hb := dirac_block hg hE hPh hW
  obtain ⟨hmono, h, hh, hn⟩ := hg
  have hnc : ∀ x ∈ Ph, ε x.1 ≠ ε x.2 := fun x hx => (hPh x hx).2
  have hW' : IsKIrrHW ε E (lowK ε (lam - phSum Ph)) W := by
    have : lowK ε (lam - phSum Ph) = lowK ε lam - phSum Ph := by unfold lowK; abel
    rw [this]; exact hW
  obtain ⟨z, hzW, -, hz0, hzK⟩ := exists_nonzero_physical_highestWeight_vector_tensFock ε hE hb hW'
  have hzK' : IsKHWVec ε (diagE ε (eT E) cpT cmT) ((lam - phSum Ph - rhoC ε) + rhoHol ε) z := hzK
  have hcas : casimir (eT E) z = ((casVal lam : ℝ) : ℂ) • z := by
    obtain ⟨z0, hz0eq⟩ := LinearMap.mem_range.mp hzW
    rw [ssh_casimir_eT, ← hz0eq]
    clear hz0eq
    induction z0 using TensorProduct.induction_on with
    | zero => simp
    | tmul m f => simp [TensorProduct.map_tmul, hc _ m.2, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  have hD2 := two_D_sq_khw (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) hzK' hcas
  have hval : nsq (lam - phSum Ph - rhoC ε + rhoC ε) - nsq (rho n) - casVal lam =
      nsq (lam - phSum Ph) - nsq lam := by
    rw [sub_add_cancel]
    unfold casVal
    ring
  obtain ⟨x0, hx0⟩ := hne
  have hx0' := (hPh x0 hx0).1
  have hn2 : (2 : ℝ) ≤ n := by
    have := x0.2.2
    have := Fin.lt_def.mp hx0'
    exact_mod_cast (show 2 ≤ n by omega)
  have hpos : ∀ x ∈ Ph, h ≤ lam x.1 - lam x.2 := by
    intro x hx
    have := hh x.1 x.2 (hnc x hx)
    rwa [abs_of_pos (sub_pos.mpr (hmono (hPh x hx).1))] at this
  have hker := kernel_lemma ε lam (h := h) (by linarith) Ph hnc hpos
  have hcard : (1 : ℝ) ≤ Ph.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨x0, hx0⟩
  have hneg : nsq (lam - phSum Ph) - nsq lam < 0 := by
    have h2n : 0 < 2 * h - n := by linarith
    have : 0 < (2 * h - n) * Ph.card := by positivity
    unfold phSum
    linarith
  set D := dOp ε (eT E) cpT + dOp' ε (eT E) cmT with hDdef
  have key : tform z ((2 : ℂ) • (D * D) z) = ((nsq (lam - phSum Ph) - nsq lam : ℝ) : ℂ) * tform z z := by
    rw [hD2, tform_smul_right, ← hval]
    push_cast
    ring
  rw [tform_smul_right, Module.End.mul_apply, ← tform_D hU] at key
  have hre := congrArg Complex.re key
  rw [Complex.re_ofReal_mul] at hre
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  have p1 := tform_self_re_nonneg (D z)
  have p2 := tform_self_re_pos hz0
  nlinarith
end ReciprocityTheory.ChartRestriction.DS.TRGap

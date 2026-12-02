-- Prove2me | solution 1 for GlobalTheory.SW.Lev.coeff_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:37:31.972401+00:00
-- url     : https://prove2.me/submissions/c847b85c-244d-421a-875a-d38e36b262ad

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_SW_Lev_cop_ne_zero
import Theorems.hex_c0.hex_0c.Thm_GlobalTheory_SW_Lev_nakayama
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
import Theorems.hex_9d.hex_5c.Thm_GlobalTheory_SW_Lev_O_smul
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)
namespace GlobalTheory.SW.Lev
theorem _root_.solution {c d : Fin r → 𝓞 E} (h : Cong X D.𝔪 (∑ j, c j • D.β j) (∑ j, d j • D.β j)) (j) :
    c j - d j ∈ D.𝔪 := by
  obtain ⟨s, hs, hN⟩ := nakayama X.Λ_fg D.β_span
  have hs0 : (s : E) ≠ 0 := by simpa using cop_ne_zero D.proper hs
  have hli : LinearIndependent E D.β := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    rw [← X.Λ_span, Submodule.span_le]
    intro v hv
    have := Submodule.span_le_restrictScalars (𝓞 E) E _ (hN v hv)
    exact (Submodule.smul_mem_iff _ hs0).1 this
  obtain ⟨t, ht, h⟩ := h
  have h1 := smul_map_mem LinearMap.id hN h
  obtain ⟨a, ha, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 h1
  rw [Finsupp.sum_fintype _ _ (by simp)] at e
  have h2 : (a j : E) = ((s * t * (c j - d j) : 𝓞 E) : E) := by
    refine (Fintype.linearIndependent_iffₛ.1 hli) (fun j => (a j : E))
      (fun j => ((s * t * (c j - d j) : 𝓞 E) : E)) ?_ j
    simp only [← O_smul]
    rw [e]
    simp only [LinearMap.id_apply, mul_smul, sub_smul, ← Finset.smul_sum, Finset.sum_sub_distrib]
  obtain ⟨b, m, hm, e'⟩ := cop_iff.1 (cop_mul hs ht)
  have h3 : c j - d j = b * a j + (c j - d j) * m := by
    rw [RingOfIntegers.ext h2]; linear_combination -(c j - d j) * e'
  rw [h3]
  exact add_mem (Ideal.mul_mem_left _ _ (ha j)) (Ideal.mul_mem_left _ _ hm)
end GlobalTheory.SW.Lev

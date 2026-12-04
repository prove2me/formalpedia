-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_mul_mem_chartRingQ_cd31b2d1c8db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:13:48.406274+00:00
-- url     : https://prove2.me/submissions/f8bb9f1e-902f-450f-b983-f71164d59444

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
import Theorems.hex_06.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_homog_cmq_a915c8af2514
import Theorems.hex_d4.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cmq_ne_zero_21877032215f
import Theorems.hex_78.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_cellMon_chartQ_d85b85e2ce0d
import Theorems.hex_d8.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_aeval_cmq_07debb564a12
import Theorems.hex_ba.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cellMon_aevalQ_ne_2e20492a0007
import Theorems.hex_f8.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_aeval_div_memQ_d5fc8ae03640
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_12.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_chartCell_good_3e91037a10cd
import Theorems.hex_d9.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_locPart_eq_mk_b59ce0c99bf2
import Theorems.hex_07.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_eq_mk_930bf9424cec
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
theorem _root_.solution {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {b : K → ℤ}
    {x : LocalizedModule (KH.cellMon ℚ (chartCell c).1) (MRingOver ℚ ι ⧸ idealOver y ℚ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) (KH.cellMon ℚ (chartCell c).1) b) :
    val y _ x * ∏ k, y ⟨k, c k⟩ ^ (-b k) ∈ chartRingQ y c := by
  have hT := cellMon_aevalQ_ne (y := y) (chartCell_good hc)
  obtain ⟨m, t, β, ht, hm, rfl⟩ := locPart_eq_mk hx
  by_cases hm0 : m = 0
  · rw [hm0, val_mk hT, map_zero, zero_div, zero_mul]
    exact zero_mem _
  · obtain ⟨hnn, p, hp, rfl⟩ := quotPart_eq_mk hm hm0
    obtain ⟨e, he⟩ := mem_cellMon_chartQ t.2
    have hβ : β = e := by
      obtain ⟨μ, hμ⟩ : (cmq c e).support.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp (cmq_ne_zero c e))
      rw [he] at ht
      exact funext fun k => (ht μ hμ k).symm.trans (homog_cmq c e μ hμ k)
    subst hβ
    rw [val_mk hT, evQ_mk, he, aeval_cmq]
    have hprod : ∏ k, y ⟨k, c k⟩ ^ ((b + fun k => (β k : ℤ)) k).toNat =
        (∏ k, y ⟨k, c k⟩ ^ β k) * ∏ k, y ⟨k, c k⟩ ^ b k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hc k)]
      congr 1
      have := hnn k
      simp only [Pi.add_apply] at this ⊢
      omega
    have h1 : ∏ k, y ⟨k, c k⟩ ^ β k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
    have h2 : ∏ k, y ⟨k, c k⟩ ^ b k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k)
    have key : aeval y p / (∏ k, y ⟨k, c k⟩ ^ β k) * ∏ k, y ⟨k, c k⟩ ^ (-b k) =
        aeval y p / ∏ k, y ⟨k, c k⟩ ^ ((b + fun k => (β k : ℤ)) k).toNat := by
      rw [hprod]
      simp only [zpow_neg, Finset.prod_inv_distrib]
      field_simp
    rw [key]
    exact aeval_div_memQ c hp
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech

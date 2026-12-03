-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_exists_isRep_25befb31c260
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:08.880068+00:00
-- url     : https://prove2.me/submissions/e1e6bf3b-81d4-4930-830d-79a4ee77e2b7

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Theorems.hex_07.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_quotPart_eq_mk_930bf9424cec
import Theorems.hex_d9.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_locPart_eq_mk_b59ce0c99bf2
import Theorems.hex_2a.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_map_int_d73e59de5497
import Theorems.hex_4b.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_mem_cellMon_chart_c8dfe3b82d02
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_56.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_2a2df3a9625f
import Theorems.hex_bb.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_cmon_50792c0939e4
import Theorems.hex_03.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_zero_f7377cb624d7
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
theorem _root_.solution {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {a : K → ℤ}
    {x : LocalizedModule (KH.cellMon ℤ (chartCell c).1) (MRing ι ⧸ idealOver y ℤ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℤ (idealOver y ℤ)) (KH.cellMon ℤ (chartCell c).1) a) :
    ∃ s, IsRep y ℤ (KH.cellMon ℤ (chartCell c).1) x c s a := by
  obtain ⟨m, t, β, ht, hm, rfl⟩ := locPart_eq_mk hx
  obtain ⟨e, he⟩ := mem_cellMon_chart t.2
  have hβ : β = e := by
    have hne : cmon c e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (X_ne_zero _)
    obtain ⟨μ, hμ⟩ : (cmon c e).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
    rw [he] at ht
    exact funext fun k => (ht μ hμ k).symm.trans (homog_cmon c e μ hμ k)
  rw [hβ] at hm
  have hmem : ∀ f : K → ℕ, MvPolynomial.map (Int.castRingHom ℤ) (cmon c f) ∈ KH.cellMon ℤ (chartCell c).1 :=
    fun f => cmon_mem ℤ (I := (chartCell c).1) (fun k => Finset.mem_singleton_self (c k)) f
  by_cases h0 : m = 0
  · subst h0
    refine ⟨0, fun k => (-a k).toNat, 0, ⟨fun k => (a k).toNat, homog_zero _, fun k => by dsimp only; omega,
      by simp⟩, hmem _, ?_⟩
    rw [map_zero, map_zero, LocalizedModule.zero_mk, LocalizedModule.zero_mk]
  · obtain ⟨hnn, p, hp, rfl⟩ := quotPart_eq_mk hm h0
    have hpe : ∏ k, y ⟨k, c k⟩ ^ e k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
    refine ⟨aeval y p / ∏ k, y ⟨k, c k⟩ ^ e k, e, p, ⟨_, hp, fun k => ?_, (div_mul_cancel₀ _ hpe).symm⟩,
      hmem e, ?_⟩
    · have := hnn k
      simp only [Pi.add_apply] at this ⊢
      omega
    · congr 1
      · rw [map_int]
      · exact Subtype.ext (he.trans (map_int _).symm)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection

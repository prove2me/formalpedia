-- Prove2me | solution 1 for GlobalTheory.DetIdeal.exists_detIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:04:01.430132+00:00
-- url     : https://prove2.me/submissions/4d9b0274-0648-4a0b-a12a-4c01f7a1a5e9

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Theorems.hex_2c.hex_82.Thm_GlobalTheory_DetIdeal_exists_index_ideal_pair
import Theorems.hex_3c.hex_e8.Thm_GlobalTheory_DetIdeal_fg_of_bdd
import Theorems.hex_52.hex_6a.Thm_GlobalTheory_DetIdeal_detSpan_std
import Theorems.hex_ed.hex_76.Thm_GlobalTheory_DetIdeal_detSpan_bdual
import Theorems.hex_33.hex_7c.Thm_GlobalTheory_DetIdeal_conj_mem_detSpan
import Theorems.hex_34.hex_94.Thm_GlobalTheory_DetIdeal_mem_Ln_iff
import Theorems.hex_e8.hex_27.Thm_GlobalTheory_DetIdeal_mem_map_conjI
import Theorems.hex_bf.hex_9c.Thm_GlobalTheory_BetaEx_bdd_of_unimod
import Theorems.hex_37.hex_57.Thm_GlobalTheory_BetaEx_exists_smul_std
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetIdeal
open NumberField Formalism.L2.Pj GlobalTheory.BetaEx
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
namespace GlobalTheory.DetIdeal
theorem _root_.solution (Λ : GenLat E n) (hΛ : Λ.Unimod) :
    ∃ J : Ideal (𝓞 E), J ≠ ⊥ ∧
      Ideal.absNorm J = (Λ.Ln.toAddSubgroup.addSubgroupOf Λ.La.toAddSubgroup).index ∧
      detSpan Λ.Ln = J • detSpan Λ.La ∧
      detSpan Λ.Ln = Submodule.map (Algebra.linearMap (𝓞 E) E) (GlobalTheory.SW.conjI J) := by
  have hb := bdd_of_unimod Λ hΛ
  have hb' : Bdd (stdLat E n ⊔ Λ.La) := by
    obtain ⟨k, hk, h⟩ := hb
    refine ⟨k, hk, fun v hv => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [smul_add]
    exact add_mem (Submodule.smul_mem _ k ha) (h b hb)
  obtain ⟨J, h0, h1, h2, h3⟩ :=
    exists_index_ideal_pair Λ.La (stdLat E n) (fg_of_bdd hb) hb' fun m _ => exists_smul_std m
  refine ⟨J, h0, h3, h1, ?_⟩
  have h4 := detSpan_bdual _ J (h2.symm.trans detSpan_std)
  ext x
  rw [mem_map_conjI, ← h4]
  refine ⟨conj_mem_detSpan fun v hv => (mem_Ln_iff Λ hΛ v).1 hv, fun hx => ?_⟩
  rw [← IsCMField.complexConj_apply_apply E x]
  refine conj_mem_detSpan (fun v hv => (mem_Ln_iff Λ hΛ _).2 ?_) hx
  simpa only [IsCMField.complexConj_apply_apply] using hv
end GlobalTheory.DetIdeal

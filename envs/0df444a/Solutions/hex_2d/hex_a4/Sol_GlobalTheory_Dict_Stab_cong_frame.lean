-- Prove2me | solution 1 for GlobalTheory.Dict.Stab.cong_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:01:00.830262+00:00
-- url     : https://prove2.me/submissions/187610a3-c693-4ed5-82f7-622fab85a928

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
import Theorems.hex_40.hex_b3.Thm_GlobalTheory_Dict_Stab_cop_mono
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_SW_Lev_le_loc
import Theorems.hex_db.hex_14.Thm_GlobalTheory_SW_Lev_mem_grp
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Stab
open Matrix NumberField GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {D : SW.Level X} {𝔐 : Ideal (𝓞 E)}
namespace GlobalTheory.Dict.Stab
theorem _root_.solution (hle : D.𝔪 ≤ 𝔐)
    (hJ : ∀ k ∈ D.J, ∀ i j, ∃ a ∈ 𝔐, ((k : GL (Fin r) (𝓞 E ⧸ D.𝔪)) : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j -
      (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j = Ideal.Quotient.mk D.𝔪 a)
    {ga : GL (Fin r) E} (hga : ga ∈ D.grp) (i : Fin r) : Cong X 𝔐 (lin ga (D.β i)) (D.β i) := by
  obtain ⟨-, k, hk, a, ha, h⟩ := (mem_grp ga).1 hga
  obtain ⟨s, hs, h⟩ := h i
  refine cong_trans ⟨s, cop_mono hle hs, Submodule.smul_mono_left hle h⟩ ?_
  have e : D.β i = ∑ j, (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i • D.β j := by
    simp [Matrix.one_apply]
  rw [cong_iff, e, ← Finset.sum_sub_distrib]
  refine le_loc _ (Submodule.sum_mem _ fun j _ => ?_)
  rw [← sub_smul]
  refine Submodule.smul_mem_smul ?_ (D.β_mem j)
  obtain ⟨c, hc, e'⟩ := hJ k hk j i
  have e1 : (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) j i =
      Ideal.Quotient.mk D.𝔪 ((1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i) := by
    simp only [Matrix.one_apply]; split_ifs <;> simp
  rw [← ha, e1, Matrix.map_apply, ← map_sub] at e'
  have := add_mem (hle (Ideal.Quotient.eq.1 e')) hc
  rwa [sub_add_cancel] at this
end GlobalTheory.Dict.Stab

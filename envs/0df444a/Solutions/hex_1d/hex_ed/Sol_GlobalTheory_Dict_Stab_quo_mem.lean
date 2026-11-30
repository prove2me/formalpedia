-- Prove2me | solution 1 for GlobalTheory.Dict.Stab.quo_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:40:11.679328+00:00
-- url     : https://prove2.me/submissions/38b09cc8-0905-456d-8685-6cbc5044e55d

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
import Theorems.hex_c2.hex_5d.Thm_GlobalTheory_Dict_Stab_quo_apply
import Theorems.hex_db.hex_3d.Thm_GlobalTheory_Dict_Stab_div_mem
import Theorems.hex_7f.hex_10.Thm_GlobalTheory_SW_Lev_EF_add_left
import Theorems.hex_0e.hex_f3.Thm_GlobalTheory_SW_Lev_EF_add_right
import Theorems.hex_74.hex_ab.Thm_GlobalTheory_SW_Lev_EF_lin
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_SW_Lev_EF_smul
import Theorems.hex_b6.hex_ca.Thm_GlobalTheory_SW_Lev_EF_smulE
import Theorems.hex_9d.hex_5c.Thm_GlobalTheory_SW_Lev_O_smul
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar
import Theorems.hex_c5.hex_28.Thm_GlobalTheory_SW_Lev_lin_apply
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_SW_Lev_mem_conjI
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution {M : ℕ} (hM : M ≠ 0) (hn : 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)})
    (hc : IsCoprime 𝔐 (conjI 𝔐)) {L : Lt E r} (hL : SelfD X L) {ga : GL (Fin r) E} (hu : IsUn X ga)
    (h : ∀ u ∈ L, lin ga u - u ∈ 𝔐 • L) (h' : ∀ u ∈ L, lin ga⁻¹ u - u ∈ 𝔐 • L)
    {u : Fin r → E} (hmem : u ∈ L) : quo ga M u ∈ L := by
  obtain ⟨m, hm, m', hm', e⟩ := Ideal.isCoprime_iff_exists.1 hc
  rw [← one_smul (𝓞 E) (quo ga M u), ← e, add_smul]
  refine add_mem ((hL.2 _).2 fun y hy => ?_) (div_mem hM hn hm' (h u hmem))
  have hb : bar m ∈ conjI 𝔐 := mem_conjI.2 (by rwa [bar_bar])
  have hcc : cc ((M : E)⁻¹) = (M : E)⁻¹ := by simp [cc]
  have key (w : Fin r → E) : EF X (lin ga u - u) w = EF X u (lin ga⁻¹ w - w) := by
    have h1 := EF_add_left (X := X) (lin ga u - u) u w
    have h2 := EF_add_right (X := X) u (lin ga⁻¹ w - w) w
    rw [sub_add_cancel] at h1 h2
    rw [EF_lin hu, h2] at h1
    exact (add_right_cancel h1).symm
  obtain ⟨k, hk⟩ := (hL.2 u).1 hmem _ (div_mem hM hn hb (h' y hy))
  refine ⟨k, ?_⟩
  rw [EF_smul, quo_apply, EF_smulE, hcc, key, ← hk]
  congr 1
  simp only [lin_apply, O_smul, Matrix.mulVec_smul, smul_sub]
  rw [smul_comm, smul_comm ((M : E)⁻¹)]
end GlobalTheory.Dict.Stab

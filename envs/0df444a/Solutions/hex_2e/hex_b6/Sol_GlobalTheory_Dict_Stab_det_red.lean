-- Prove2me | solution 1 for GlobalTheory.Dict.Stab.det_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:27.814034+00:00
-- url     : https://prove2.me/submissions/64aec870-318e-4800-94cc-92f4c8ebc7bd

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
import Theorems.hex_7c.hex_3f.Thm_GlobalTheory_Dict_Stab_det_frame_ne_zero
import Theorems.hex_40.hex_17.Thm_GlobalTheory_SW_Lev_coeff_cong
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_f1.hex_48.Thm_GlobalTheory_SW_Lev_keeps
import Theorems.hex_c0.hex_0c.Thm_GlobalTheory_SW_Lev_nakayama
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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Stab
open Matrix NumberField GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {D : SW.Level X} {𝔐 : Ideal (𝓞 E)}
namespace GlobalTheory.Dict.Stab
theorem _root_.solution {ga : GL (Fin r) E} {k : GL (Fin r) (𝓞 E ⧸ D.𝔪)}
    (h : D.Red (fun i => lin ga (D.β i)) k) (hd : (ga : Matrix (Fin r) (Fin r) E).det = 1) :
    (k : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)).det = 1 := by
  obtain ⟨s₁, hs₁, h1, -⟩ := keeps h
  obtain ⟨s₂, hs₂, hN⟩ := nakayama X.Λ_fg D.β_span
  obtain ⟨a, ha, h⟩ := h
  have hs := cop_mul hs₂ hs₁
  set s := s₂ * s₁ with hsdef
  have h2 (i) : ∃ c : Fin r → 𝓞 E, ∑ j, c j • D.β j = s • lin ga (D.β i) := by
    rw [hsdef, mul_smul]
    exact (Submodule.mem_span_range_iff_exists_fun _).1 (hN _ (h1 _ (D.β_mem i)))
  choose c hc using h2
  have h3 (i j) : c i j - s * a j i ∈ D.𝔪 := by
    refine coeff_cong D (c := c i) (d := fun j => s * a j i) ?_ j
    rw [hc, cong_iff]
    simp only [mul_smul, ← Finset.smul_sum, ← smul_sub]
    exact Submodule.smul_mem _ _ (cong_iff.1 (h i))
  have h4 : (Matrix.of c).map (algebraMap (𝓞 E) E) * Matrix.of D.β =
      (s : E) • (Matrix.of D.β * (ga : Matrix (Fin r) (Fin r) E)ᵀ) := by
    ext i l
    have := congrFun (hc i) l
    rw [Finset.sum_apply] at this
    refine Eq.trans this ?_
    change (s : E) * ∑ j, (ga : Matrix (Fin r) (Fin r) E) l j * D.β i j =
      (s : E) * ∑ j, D.β i j * (ga : Matrix (Fin r) (Fin r) E) l j
    simp only [mul_comm]
  have h5 : (Matrix.of c).det = s ^ r := by
    have := congrArg Matrix.det h4
    rw [det_mul, det_smul, det_mul, det_transpose, hd, mul_one, Fintype.card_fin,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
    apply IsFractionRing.injective (𝓞 E) E
    rw [map_pow]
    exact mul_right_cancel₀ (det_frame_ne_zero D) this
  have h6 : (Matrix.of c).map (Ideal.Quotient.mk D.𝔪) =
      Ideal.Quotient.mk D.𝔪 s • (k : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪))ᵀ := by
    ext i j
    rw [← ha]
    exact (Ideal.Quotient.eq.2 (h3 i j)).trans (map_mul _ _ _)
  have h7 := congrArg Matrix.det h6
  rw [det_smul, det_transpose, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h5,
    map_pow] at h7
  obtain ⟨b, m, hm, e⟩ := cop_iff.1 hs
  have hu : IsUnit (Ideal.Quotient.mk D.𝔪 s) := by
    refine IsUnit.of_mul_eq_one_right (Ideal.Quotient.mk D.𝔪 b) ?_
    have := congrArg (Ideal.Quotient.mk D.𝔪) e
    rwa [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hm, add_zero, map_one] at this
  exact ((hu.pow r).mul_left_cancel (h7.symm.trans (mul_one _).symm))
end GlobalTheory.Dict.Stab

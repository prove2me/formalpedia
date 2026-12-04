-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.exists_majorant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:51.824185+00:00
-- url     : https://prove2.me/submissions/f63c7dc9-cd5c-46ae-a549-095cb5b7b712

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
import Theorems.hex_ca.hex_d7.Thm_GlobalTheory_SW_KernSum_Tame_of_le_max
import Theorems.hex_36.hex_a7.Thm_GlobalTheory_SW_KernSum_Tame_add
import Theorems.hex_e6.hex_61.Thm_GlobalTheory_SW_KernSum_Tame_abs
import Theorems.hex_c1.hex_01.Thm_GlobalTheory_SW_KernSum_Tame_sum
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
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
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
namespace GlobalTheory.SW.KernSum
theorem _root_.solution {ι : Type} (A : ι → ℂ) (B : ι → W →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (h : ∀ v, Summable fun i => A i * cexp (B i v v)) (R : ℝ) :
    ∃ u : ι → ℝ, Summable u ∧ ∀ i v, ‖v‖ ≤ R → ‖A i * cexp (B i v v)‖ ≤ u i := by
  have ha : ∀ i, 0 ≤ ‖A i‖ := fun i => norm_nonneg _
  have h0 : Summable fun i => ‖A i‖ := by simpa using (h 0).norm
  have h1 (ζ : ℂ) (t : W) : Tame (fun i => ‖A i‖) fun i => (ζ * B i t t).re := by
    intro c _
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℂ) * ζ) two_pos
    refine (h (s • t)).norm.congr fun i => ?_
    rw [norm_mul, norm_exp]
    congr 2
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← sq, hs, mul_assoc, re_ofReal_mul]
  have h2 (t : W) : Tame (fun i => ‖A i‖) fun i => ‖B i t t‖ := by
    have e1 := Tame.abs ha (h1 1 t) (by simpa using h1 (-1) t)
    have e2 := Tame.abs ha (h1 I t) (by simpa using h1 (-I) t)
    refine (e1.add ha e2).of_le_max ha e1 zero_le_one fun i => Or.inl ?_
    simpa using norm_le_abs_re_add_abs_im (B i t t)
  let b := Module.finBasis ℂ W
  let K : ℝ := ‖b.equivFunL.toContinuousLinearMap‖ * |R|
  have h3 := Tame.sum ha h0 Finset.univ fun j => Tame.sum ha h0 Finset.univ fun k =>
    (h2 (b j + b k)).add ha (h2 (b j - b k))
  refine ⟨_, h3 (K * K) (mul_self_nonneg K), fun i v hv => ?_⟩
  rw [norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((re_le_norm _).trans ?_)) (ha i)
  have hK (j) : ‖b.repr v j‖ ≤ K :=
    ((norm_le_pi_norm (b.equivFunL v) j).trans (b.equivFunL.toContinuousLinearMap.le_opNorm v)).trans
      (mul_le_mul_of_nonneg_left (hv.trans (le_abs_self R)) (norm_nonneg _))
  have e : B i v v = ∑ j, ∑ k, b.repr v j * b.repr v k * B i (b j) (b k) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have e' : B i v v = ∑ j, ∑ k, b.repr v j * b.repr v k *
      ((B i (b j + b k) (b j + b k) - B i (b j - b k) (b j - b k)) / 4) := by
    have e2 := e
    rw [Finset.sum_comm] at e2
    rw [← add_self_div_two (B i v v), congrArg₂ (· + ·) e e2, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  rw [e', Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_mul, norm_mul]
  refine mul_le_mul (mul_le_mul (hK j) (hK k) (norm_nonneg _) ((norm_nonneg _).trans (hK j))) ?_
    (norm_nonneg _) (mul_self_nonneg K)
  rw [norm_div]
  have := norm_sub_le (B i (b j + b k) (b j + b k)) (B i (b j - b k) (b j - b k))
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4]
  linarith [norm_nonneg (B i (b j + b k) (b j + b k) - B i (b j - b k) (b j - b k))]
end GlobalTheory.SW.KernSum

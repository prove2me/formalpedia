-- Prove2me | solution 1 for GlobalTheory.Ex.Arch.Dict.tx_wQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:48:31.584404+00:00
-- url     : https://prove2.me/submissions/6271f300-752c-4aa4-981a-f84b24f9ec33

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_af.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistTerms
import Definitions.hex_bf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxStOfPtSt
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Ex_Arch_Dict_tx_cubN_div
import Theorems.hex_d0.hex_3f.Thm_GlobalTheory_Ex_Arch_Dict_tx_mulq
import Theorems.hex_c5.hex_4b.Thm_GlobalTheory_AnArc_H_smul_left
import Theorems.hex_ba.hex_27.Thm_GlobalTheory_AnArc_ah_add
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O}
namespace GlobalTheory.Ex.Arch
namespace Dict
theorem _root_.solution (d : Dict N B) {k t : ℕ} (hk : k = 2 * t + 1) {la : B.La} {p : N.QT k} (hp : d.Rep k la p) :
    (N.wQ p : ℂ) * d.fr ((k : ℂ)⁻¹ • B.P0 la).2 ^ k * B.ah la.l (B.ct la.y) =
      B.psi la.y * Complex.exp (lin B la (B.P0 la) / k) ^ t := by
  obtain ⟨hy, hb, hs⟩ := hp
  have k0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  replace hs := hs la.y
  have hx : (k : ℂ) • ((k : ℂ)⁻¹ • B.P0 la).2 = B.ct la.y + la.l := by
    rw [Prod.smul_snd, smul_inv_smul₀ k0, AnArc.degeneratingTori_basePeriodMap_snd]
  have hE : Complex.exp (lin B la (B.P0 la) / k) * eTwoPi (((k : ℂ)⁻¹ • B.P0 la).1 la.y) =
      Complex.exp (Real.pi * B.H ((k : ℂ)⁻¹ • B.P0 la).2 la.l) := by
    rw [eTwoPi, ← Complex.exp_add, lin, Prod.smul_snd, B.H_smul_left, Prod.smul_fst, AddMonoidHom.smul_apply,
      smul_eq_mul]
    congr 1
    ring
  generalize ((k : ℂ)⁻¹ • B.P0 la).2 = x at *
  generalize Complex.exp (lin B la (B.P0 la) / k) = E at *
  generalize eTwoPi (((k : ℂ)⁻¹ • B.P0 la).1 la.y) = e at *
  have f1 := d.ab.2.2.2.2.1 la.l (B.ct la.y)
  have f2 := d.ab.2.2.2.2.1 la.l (B.ct la.y + x)
  rw [B.ah_add, ← hE, add_right_comm] at f2
  have a := congrArg Units.val (d.tx_mulq x k)
  have b := congrArg Units.val (d.tx_cubN_div x k)
  have c := congrArg Units.val (d.ψ_eq la.y)
  rw [hx] at a b
  have ht : (k - 1) / 2 = t := by omega
  rw [NumD.wQ, NumB.wS, hy, hb, ht, mul_div_assoc (p.1.2.s _)]
  generalize cubN N.θ k 1 (d.ex x) (d.ex x) / dbl N.θ N.σ (d.ex x) ^ k = D at *
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val] at a b c ⊢
  have hD : (p.1.2.s (d.eX la.y) : ℂ) * D * (d.fr x ^ (2 * k) * E) = 1 := by
    refine mul_right_cancel₀ (b := (d.fr (B.ct la.y) : ℂ) * d.fr x * e) ?_ ?_
    · refine mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) ?_
      rintro rfl
      exact Complex.exp_ne_zero _ (hE.symm.trans (mul_zero _))
    · linear_combination hs - (p.1.2.s (d.eX la.y) : ℂ) * f2 +
        (p.1.2.s (d.eX la.y) : ℂ) * B.ah la.l (B.ct la.y) * E * e * b +
        (p.1.2.s (d.eX la.y) : ℂ) * D * (d.fr x ^ (2 * k) * E) * d.fr x * e * f1
  have hD' := (mul_eq_one_iff_inv_eq₀ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))).1 hD
  rw [div_eq_mul_inv, ← inv_pow, hD', mul_pow, ← pow_mul, ← c, f1, ← a,
    show k ^ 2 = 2 * k * t + k by rw [sq]; nth_rw 2 [hk]; ring, pow_add]
  ring
end Dict
end GlobalTheory.Ex.Arch

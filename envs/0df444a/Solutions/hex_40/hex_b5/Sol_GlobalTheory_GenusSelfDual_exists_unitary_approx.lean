-- Prove2me | solution 1 for GlobalTheory.GenusSelfDual.exists_unitary_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:32.076045+00:00
-- url     : https://prove2.me/submissions/65ae6a31-3487-428b-bb59-4f09c52eeffd

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Theorems.hex_4f.hex_ee.Thm_GlobalTheory_GenusSelfDual_cayley_skew
import Theorems.hex_dd.hex_53.Thm_GlobalTheory_GenusSelfDual_cayley_unitary
import Theorems.hex_9a.hex_6b.Thm_GlobalTheory_GenusSelfDual_cayley_perturb
import Theorems.hex_b8.hex_8b.Thm_GlobalTheory_GenusSelfDual_exists_inv_one_add_smul
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.GenusSelfDual
theorem _root_.solution {E : Type*} [Field E] [CharZero E] [StarRing E] {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, StarRing (A i)] (φ : ∀ i, E →+* A i) (hφ : ∀ i x, φ i (star x) = star (φ i x))
    (O : ∀ i, Subring (A i)) (hO : ∀ i, ∀ z ∈ O i, star z ∈ O i) {p : ℕ} (hp : p ≠ 0)
    (hJ : ∀ i, ∀ z ∈ O i, ∃ w ∈ O i, (1 + p • z) * w = 1)
    (happ : ∀ z : ∀ i, A i, ∃ x : E, ∀ i, φ i x - z i ∈ O i)
    (hden : ∀ x : E, ∃ k : ℕ, k ≠ 0 ∧ ∀ i, k • φ i x ∈ O i)
    (hdef : ∀ S : Matrix n n E, star S = -S → IsUnit (1 + S))
    (u : ∀ i, Matrix n n (A i)) (hu : ∀ i, star (u i) * u i = 1) (hu1 : ∀ i, IsUnit (1 + u i)) :
    ∃ γ : Matrix n n E, star γ * γ = 1 ∧ ∀ i, star (u i) * γ.map (φ i) ∈ (O i).matrix := by
  have hO' : ∀ i, ∀ Z ∈ ((O i).matrix : Subring (Matrix n n (A i))), star Z ∈ (O i).matrix :=
    fun i Z hZ a b => hO i _ (hZ b a)
  have happ' : ∀ Z : ∀ i, Matrix n n (A i), ∃ X : Matrix n n E, ∀ i, (φ i).mapMatrix X - Z i ∈ (O i).matrix := by
    intro Z
    choose X hX using fun a b => happ fun i => Z i a b
    exact ⟨Matrix.of X, fun i a b => hX a b i⟩
  have hφ' : ∀ i (X : Matrix n n E), (φ i).mapMatrix (star X) = star ((φ i).mapMatrix X) :=
    fun i X => Matrix.ext fun a b => hφ i _
  obtain ⟨k, hk, hku⟩ : ∃ k : ℕ, k ≠ 0 ∧ ∀ i, k • u i ∈ (O i).matrix := by
    obtain ⟨X, hX⟩ := happ' u
    choose d hd hdX using fun ab : n × n => hden (X ab.1 ab.2)
    refine ⟨∏ ab, d ab, Finset.prod_ne_zero_iff.2 fun ab _ => hd ab, fun i => ?_⟩
    rw [← sub_sub_cancel ((φ i).mapMatrix X) (u i), smul_sub]
    refine sub_mem (fun a b => ?_) (nsmul_mem (hX i) _)
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ (a, b))
    rw [hc, mul_comm, mul_smul]
    exact nsmul_mem (hdX (a, b) i) c
  choose w hw using fun i => (hu1 i).exists_right_inv
  have hc := fun i => cayley_skew (hu i) (hw i) (mul_eq_one_comm.1 (hw i))
  set m := 2 * p * k * k with hm
  have hm0 : ((2 * m : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  obtain ⟨Y, hY⟩ := happ' fun i => φ i ((2 * m : ℕ) : E)⁻¹ • ((1 - u i) * w i)
  have hS : star (m • (Y - star Y)) = -(m • (Y - star Y)) := by
    rw [star_nsmul, star_sub, star_star, ← smul_neg, neg_sub]
  obtain ⟨t, ht⟩ := (hdef _ hS).exists_right_inv
  refine ⟨2 * t - 1, cayley_unitary hS ht, fun i => ?_⟩
  have h2 : ∀ x : Matrix n n (A i), 2 • x = 0 → x = 0 := fun x hx => by
    have : φ i 2⁻¹ • 2 • x = x := by
      rw [← Nat.cast_smul_eq_nsmul (A i), smul_smul, ← map_natCast (φ i), ← map_mul]
      simp
    rw [← this, hx, smul_zero]
  refine cayley_perturb (O i).matrix (p := p) (k := k) h2 (hu i) (hc i).2 ?_
    (sub_mem (hY i) (hO' i _ (hY i))) (by rw [smul_add]; exact add_mem (nsmul_mem (one_mem _) _) (hku i))
    (by rw [smul_add, ← star_nsmul]; exact add_mem (nsmul_mem (one_mem _) _) (hO' i _ (hku i)))
    (exists_inv_one_add_smul (O i) (hJ i))
  have e : (1 + (2 * t - 1)) * (1 + m • (Y - star Y)) = 2 := by
    rw [add_sub_cancel, mul_assoc, mul_eq_one_comm.1 ht, mul_one]
  have e' := congrArg (φ i).mapMatrix e
  rw [map_mul, map_add, map_add, map_one, map_ofNat, map_nsmul, map_sub _ Y, hφ'] at e'
  rw [← e']
  congr 2
  rw [star_sub, star_smul, (hc i).1, ← hφ, star_inv₀, star_natCast, ← hm]
  generalize (1 - u i) * w i = S
  have : (2 * m) • φ i ((2 * m : ℕ) : E)⁻¹ • S = S := by
    rw [← Nat.cast_smul_eq_nsmul (A i), smul_smul, ← map_natCast (φ i), ← map_mul, mul_inv_cancel₀ hm0, map_one,
      one_smul]
  rw [← this, this, smul_neg]
  nth_rw 1 [← this]
  generalize φ i ((2 * m : ℕ) : E)⁻¹ • S = T
  rw [two_mul, add_smul]
  simp only [smul_sub, smul_neg]
  abel
end GlobalTheory.GenusSelfDual

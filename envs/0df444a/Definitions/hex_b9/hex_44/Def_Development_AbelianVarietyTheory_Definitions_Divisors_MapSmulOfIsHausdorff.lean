-- Prove2me | Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:30:38.834251+00:00
-- url     : https://prove2.me/theorems/b944e905-9b21-522c-9d4b-0d1b06435106
-- title:
--   Map Smul Of Is Hausdorff
-- statement:
--   Definitions and structural lemmas for Map Smul Of Is Hausdorff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapSmulOfIsHausdorff.lean

import Mathlib
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerIdealCompOfSurjective
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsWeilFunction
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_77.hex_67.Thm_GlobalTheory_ChTor_exists_weil_function
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_10.hex_1d.Thm_GlobalTheory_PDiv_cast_digit
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_63.hex_9c.Thm_GlobalTheory_PDiv_pow_digit_add
import Theorems.hex_2d.hex_ed.Thm_GlobalTheory_PDiv_pow_digit_eq
import Theorems.hex_18.hex_d4.Thm_GlobalTheory_PDiv_pow_digit_mul
import Theorems.hex_bb.hex_7f.Thm_GlobalTheory_PDiv_pow_digit_one
import Theorems.hex_20.hex_f3.Thm_GlobalTheory_PDiv_pow_digit_succ
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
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
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HTLat
section Tate
variable (p : ℕ) (M : Type) [CommGroup M]
def tateSeq : Subgroup (ℕ → M) where
  carrier := {s | ∀ n, s n ^ p ^ n = 1 ∧ s (n + 1) ^ p = s n}
  mul_mem' := fun {s t} hs ht n => ⟨by rw [Pi.mul_apply, mul_pow, (hs n).1, (ht n).1, _root_.mul_one],
    by rw [Pi.mul_apply, mul_pow, (hs n).2, (ht n).2, Pi.mul_apply]⟩
  one_mem' := fun _ => ⟨one_pow _, one_pow _⟩
  inv_mem' := fun {s} hs n => ⟨by rw [Pi.inv_apply, inv_pow, (hs n).1, inv_one],
    by rw [Pi.inv_apply, inv_pow, (hs n).2, Pi.inv_apply]⟩
def Tate : Type := Additive (tateSeq p M)
instance : AddCommGroup (Tate p M) := inferInstanceAs (AddCommGroup (Additive (tateSeq p M)))
variable {p M}
namespace Tate
def lev (t : Tate p M) (n : ℕ) : M := (Additive.toMul (α := tateSeq p M) t).1 n
def mk (s : ℕ → M) (h : ∀ n, s n ^ p ^ n = 1 ∧ s (n + 1) ^ p = s n) : Tate p M :=
  Additive.ofMul (α := tateSeq p M) ⟨s, h⟩
@[simp] theorem lev_mk (s : ℕ → M) (h : ∀ n, s n ^ p ^ n = 1 ∧ s (n + 1) ^ p = s n) (n : ℕ) :
    (mk s h).lev n = s n := rfl
theorem lev_pow (t : Tate p M) (n : ℕ) : t.lev n ^ p ^ n = 1 := ((Additive.toMul (α := tateSeq p M) t).2 n).1
theorem lev_succ (t : Tate p M) (n : ℕ) : t.lev (n + 1) ^ p = t.lev n := ((Additive.toMul (α := tateSeq p M) t).2 n).2
@[ext] theorem ext {s t : Tate p M} (h : ∀ n, s.lev n = t.lev n) : s = t := Additive.toMul.injective (Subtype.ext (funext h))
@[simp] theorem lev_add (s t : Tate p M) (n : ℕ) : (s + t).lev n = s.lev n * t.lev n := rfl
@[simp] theorem lev_zero (n : ℕ) : (0 : Tate p M).lev n = 1 := rfl
theorem lev_add_pow (t : Tate p M) (n k : ℕ) : t.lev (n + k) ^ p ^ k = t.lev n := by
  induction k with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ k ih =>
    show t.lev (n + k + 1) ^ p ^ (k + 1) = t.lev n
    rw [pow_succ', pow_mul, t.lev_succ, ih]
variable [Fact p.Prime]
instance : SMul ℤ_[p] (Tate p M) where
  smul a t := mk (fun n => t.lev n ^ digit n a) fun n =>
    ⟨by rw [← pow_mul, mul_comm, pow_mul, lev_pow, one_pow],
      by rw [← pow_mul, mul_comm, pow_mul, lev_succ, pow_digit_succ (t.lev_pow n)]⟩
theorem lev_smul (a : ℤ_[p]) (t : Tate p M) (n : ℕ) : (a • t).lev n = t.lev n ^ digit n a := rfl
instance : Module ℤ_[p] (Tate p M) where
  one_smul t := ext fun n => pow_digit_one (t.lev_pow n)
  mul_smul a b t := ext fun n => pow_digit_mul (t.lev_pow n) a b
  smul_zero _ := ext fun _ => one_pow _
  smul_add _ _ _ := ext fun _ => mul_pow _ _ _
  add_smul a b t := ext fun n => pow_digit_add (t.lev_pow n) a b
  zero_smul t := ext fun n => by rw [lev_smul, digit_zero, pow_zero, lev_zero]
variable (p) in

def map {M' : Type} [CommGroup M'] (f : M →* M') : Tate p M →ₗ[ℤ_[p]] Tate p M' where
  toFun t := mk (fun n => f (t.lev n)) fun n =>
    ⟨by rw [← map_pow, lev_pow, map_one], by rw [← map_pow, lev_succ]⟩
  map_add' _ _ := ext fun _ => map_mul f _ _
  map_smul' _ _ := ext fun _ => map_pow f _ _
@[simp] theorem lev_map {M' : Type} [CommGroup M'] (f : M →* M') (t : Tate p M) (n : ℕ) :
    (map p f t).lev n = f (t.lev n) := rfl
end Tate
end Tate
section Cyclotomic
variable (p : ℕ) [Fact p.Prime] (C : Type) [Field C]
def Eps : Type := {ε : Tate p Cˣ // IsPrimitiveRoot (ε.lev 1) p}
variable {p C}
theorem Eps.isPrimitiveRoot (ε : Eps p C) (n : ℕ) : IsPrimitiveRoot (ε.1.lev n) (p ^ n) := by
  have hp : p.Prime := Fact.out
  cases n with
  | zero => simpa [IsPrimitiveRoot.one_right_iff] using ε.1.lev_pow 0
  | succ n =>
    have hord : orderOf (ε.1.lev (n + 1)) = p ^ (n + 1) := by
      apply orderOf_eq_prime_pow
      · intro h
        have h1 := ε.1.lev_add_pow 1 n
        rw [Nat.add_comm 1 n, h] at h1
        exact ε.2.ne_one hp.one_lt h1.symm
      · exact ε.1.lev_pow (n + 1)
    rw [← hord]
    exact IsPrimitiveRoot.orderOf _
theorem Eps.bijective (ε : Eps p C) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ_[p] (Tate p Cˣ) ε.1) := by
  have hp : p.Prime := Fact.out
  have hε := ε.isPrimitiveRoot
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    have h1 : ε.1.lev n ^ digit n a = 1 := by
      have h2 := congrArg (fun u => Tate.lev u n) ha
      simpa only [LinearMap.toSpanSingleton_apply, Tate.lev_smul, Tate.lev_zero] using h2
    rw [map_zero, ← cast_digit, CharP.cast_eq_zero_iff (ZMod (p ^ n)) (p ^ n)]
    exact ((hε n).pow_eq_one_iff_dvd _).1 h1
  · intro t
    have hex : ∀ n, ∃ i : ℕ, ε.1.lev n ^ i = t.lev n := fun n => by
      have hC : IsPrimitiveRoot ((ε.1.lev n : Cˣ) : C) (p ^ n) := IsPrimitiveRoot.coe_units_iff.2 (hε n)
      obtain ⟨i, -, hi⟩ := hC.eq_pow_of_pow_eq_one (ξ := ((t.lev n : Cˣ) : C))
        (by rw [← Units.val_pow_eq_pow_val, t.lev_pow, Units.val_one])
      exact ⟨i, Units.ext (by rw [Units.val_pow_eq_pow_val, hi])⟩
    choose k hk using hex
    have hstep : ∀ n, ((k (n + 1) : ℕ) : ZMod (p ^ n)) = k n := fun n => by
      have h3 : ε.1.lev n ^ k (n + 1) = ε.1.lev n ^ k n := by
        rw [hk n, ← ε.1.lev_succ n, ← pow_mul, mul_comm, pow_mul, hk (n + 1), t.lev_succ]
      have h9 := pow_eq_pow_iff_modEq.1 h3
      rw [← (hε n).eq_orderOf] at h9
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h9
    have hcomp : ∀ n m, n ≤ m → ((k m : ℕ) : ZMod (p ^ n)) = k n := fun n m hnm => by
      induction m, hnm using Nat.le_induction with
      | base => rfl
      | succ m hnm ih =>
        rw [← ih]
        have h4 := congrArg (ZMod.castHom (pow_dvd_pow p hnm) (ZMod (p ^ n))) (hstep m)
        simpa only [map_natCast] using h4
    set x : ℕ → ℤ_[p] := fun m => (k m : ℤ_[p]) with hx
    have hmem : ∀ n m, n ≤ m → x m - x n ∈ Ideal.span {(p : ℤ_[p]) ^ n} := fun n m hnm => by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hx]
      simp only [map_natCast]
      rw [hcomp n m hnm, sub_self]
    have hnorm : ∀ n m, n ≤ m → ‖x m - x n‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := fun n m hnm =>
      (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (hmem n m hnm)
    have hlim : Filter.Tendsto (fun N : ℕ => (p : ℝ) ^ (-(N : ℤ))) Filter.atTop (nhds 0) := by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have h5 := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (zero_le_one.trans hp1.le)) (inv_lt_one_of_one_lt₀ hp1)
      refine h5.congr fun N => ?_
      rw [zpow_neg, zpow_natCast, inv_pow]
    have hcau : CauchySeq x := by
      refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => (p : ℝ) ^ (-(N : ℤ))) (fun m m' N hm hm' => ?_) hlim
      rw [dist_eq_norm]
      have h6 : x m - x m' = (x m - x N) - (x m' - x N) := by ring
      rw [h6]
      exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.sub_mem _ (hmem N m hm) (hmem N m' hm'))
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcau
    have hA : ∀ n, PadicInt.toZModPow n a = (k n : ZMod (p ^ n)) := fun n => by
      have h7 : ‖a - x n‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
        le_of_tendsto ((ha.sub_const (x n)).norm) (Filter.eventually_atTop.2 ⟨n, fun m hm => hnorm n m hm⟩)
      have h8 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h7
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at h8
      rw [h8, hx]
      simp only [map_natCast]
    exact ⟨a, Tate.ext fun n => by
      rw [LinearMap.toSpanSingleton_apply, Tate.lev_smul, pow_digit_eq (ε.1.lev_pow n) (hA n).symm, hk]⟩
def Eps.equiv (ε : Eps p C) : ℤ_[p] ≃ₗ[ℤ_[p]] Tate p Cˣ :=
  LinearEquiv.ofBijective _ ε.bijective
instance [IsAlgClosed C] [CharZero C] : Nonempty (Eps p C) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p : C) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C p
  have h1 : ∀ u : Cˣ, ∃ w : Cˣ, w ^ p = u := fun u => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : C) hp.pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero] at hz
      exact u.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext hz⟩
  choose r hr using h1
  let u : Cˣ := (hζ.isUnit hp.ne_zero).unit
  have hu : IsPrimitiveRoot u p := IsPrimitiveRoot.coe_units_iff.1 hζ
  let s : ℕ → Cˣ := fun n => Nat.casesOn n 1 fun m => r^[m] u
  have h2 : ∀ n, s (n + 1) ^ p = s n := by
    rintro (_ | n)
    · exact hu.pow_eq_one
    · change r^[n + 1] u ^ p = r^[n] u
      rw [Function.iterate_succ_apply', hr]
  have h3 : ∀ n, s n ^ p ^ n = 1 := fun n => by
    induction n with
    | zero => exact one_pow _
    | succ n ih => rw [pow_succ', pow_mul, h2, ih]
  exact ⟨⟨Tate.mk s fun n => ⟨h3 n, h2 n⟩, hu⟩⟩
end Cyclotomic
section Abelian
variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] (A : Out.PolAV (Sp C))
def weil : ℕ → Pts A.A → Pts A.A → Cˣ := (exists_weil_function C A).choose
variable {A} {k : ℕ}
theorem weil_mul_left (hk : 1 ≤ k) {z z' s : Pts A.A} (hz : z ^ k = 1) (hz' : z' ^ k = 1)
    (hs : s ^ k = 1) : weil A k (z * z') s = weil A k z s * weil A k z' s := (((exists_weil_function C A).choose_spec k hk).2.1 z z' s hz hz' hs).1
theorem weil_mul_right (hk : 1 ≤ k) {z z' s : Pts A.A} (hz : z ^ k = 1) (hz' : z' ^ k = 1)
    (hs : s ^ k = 1) : weil A k s (z * z') = weil A k s z * weil A k s z' := (((exists_weil_function C A).choose_spec k hk).2.1 z z' s hz hz' hs).2
theorem weil_level (hk : 1 ≤ k) {l : ℕ} (hl : 1 ≤ l) {z s : Pts A.A} (hz : z ^ k = 1)
    (hs : s ^ (k * l) = 1) : weil A (k * l) z s = weil A k z (s ^ l) := ((exists_weil_function C A).choose_spec k hk).2.2.1 l z s hl hz hs
theorem weil_pow_left (hk : 1 ≤ k) {z s : Pts A.A} (hz : z ^ k = 1) (hs : s ^ k = 1) (m : ℕ) :
    weil A k (z ^ m) s = weil A k z s ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero]
    have h := weil_mul_left (A := A) hk (one_pow k) (one_pow k) hs
    rw [_root_.mul_one] at h
    exact mul_left_cancel (h.symm.trans (_root_.mul_one _).symm)
  | succ m ih =>
    rw [pow_succ, pow_succ, weil_mul_left hk (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) hz hs, ih]
theorem weil_pow_right (hk : 1 ≤ k) {z s : Pts A.A} (hz : z ^ k = 1) (hs : s ^ k = 1) (m : ℕ) :
    weil A k s (z ^ m) = weil A k s z ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero]
    have h := weil_mul_right (A := A) hk (one_pow k) (one_pow k) hs
    rw [_root_.mul_one] at h
    exact mul_left_cancel (h.symm.trans (_root_.mul_one _).symm)
  | succ m ih =>
    rw [pow_succ, pow_succ, weil_mul_right hk (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) hz hs, ih]
variable (p : ℕ) [Fact p.Prime]
omit [IsAlgClosed C] [CharZero C] in
theorem one_le_ppow (n : ℕ) : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
variable (A)
abbrev TateA : Type := Tate p (Pts A.A)
def weilT : TateA A p →ₗ[ℤ_[p]] TateA A p →ₗ[ℤ_[p]] Tate p Cˣ :=
  LinearMap.mk₂ ℤ_[p]
    (fun s t => Tate.mk (fun n => weil A (p ^ n) (s.lev n) (t.lev n)) fun n =>
      ⟨by
        rw [← weil_pow_left (one_le_ppow p n) (s.lev_pow n) (t.lev_pow n), s.lev_pow]
        simpa using weil_pow_left (one_le_ppow p n) (s.lev_pow n) (t.lev_pow n) 0, by
        rw [← weil_pow_left (one_le_ppow p _) (s.lev_pow _) (t.lev_pow _), s.lev_succ, pow_succ,
          weil_level (one_le_ppow p n) (Fact.out : p.Prime).pos (s.lev_pow n) (t.lev_pow (n + 1)),
          t.lev_succ]⟩)
    (fun s s' t => Tate.ext fun n =>
      weil_mul_left (one_le_ppow p n) (s.lev_pow n) (s'.lev_pow n) (t.lev_pow n))
    (fun _ s t => Tate.ext fun n => weil_pow_left (one_le_ppow p n) (s.lev_pow n) (t.lev_pow n) _)
    (fun s t t' => Tate.ext fun n =>
      weil_mul_right (one_le_ppow p n) (t.lev_pow n) (t'.lev_pow n) (s.lev_pow n))
    (fun _ s t => Tate.ext fun n => weil_pow_right (one_le_ppow p n) (t.lev_pow n) (s.lev_pow n) _)
variable {p}
def pairT (ε : Eps p C) : LinearMap.BilinForm ℤ_[p] (TateA A p) :=
  (weilT A p).compr₂ ε.equiv.symm.toLinearMap
end Abelian
section Action
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {Λ : Type} [CommRing Λ]
  (α : Out.RingAct G Λ)
def actPts (T : Over S) (a : Λ) : (T ⟶ G) →* (T ⟶ G) :=
  haveI := α.hom a
  MonoidHom.mk' (fun x => x ≫ α.act a) fun x y => MonObj.mul_comp x y _
theorem actPts_add (T : Over S) (a b : Λ) (x : T ⟶ G) :
    x ≫ α.act (a + b) = (x ≫ α.act a) * (x ≫ α.act b) := by rw [α.map_add]; exact MonObj.comp_mul _ _ _
def actTate (p : ℕ) [Fact p.Prime] (T : Over S) : Λ →+* Module.End ℤ_[p] (Tate p (T ⟶ G)) :=
  RingHom.mk' (MonoidHom.mk (OneHom.mk (fun a => Tate.map p (actPts α T a))
      (LinearMap.ext fun t => Tate.ext fun n => by
        change t.lev n ≫ α.act 1 = t.lev n
        rw [α.map_one, Category.comp_id]))
      (fun a b => LinearMap.ext fun t => Tate.ext fun n => by
        change t.lev n ≫ α.act (a * b) = (t.lev n ≫ α.act b) ≫ α.act a
        rw [α.map_mul, Category.assoc]))
    fun a b => LinearMap.ext fun t => Tate.ext fun n => actPts_add α T a b (t.lev n)
end Action
section Rosati
variable {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {A : Out.PolAV (Sp C)}
  {Λ : Type} [CommRing Λ] [StarRing Λ] (o : A.OAct Λ)
end Rosati
end GlobalTheory.HTLat



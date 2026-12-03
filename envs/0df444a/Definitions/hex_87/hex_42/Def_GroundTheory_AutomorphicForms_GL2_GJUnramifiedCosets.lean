-- Prove2me | Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
-- name    : GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T05:36:16.26276+00:00
-- url     : https://prove2.me/theorems/874212bd-b045-5788-abad-a26af0972f51
-- title:
--   GJUnramified Cosets
-- statement:
--   Definitions and structural lemmas for GJUnramified Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJUnramifiedCosets.lean

import Mathlib
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_41.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_mul
import Theorems.hex_19.hex_4b.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_of_mem_integralGL
import Theorems.hex_09.hex_ea.Thm_GroundTheory_Automorphic_GodementJacquet_ord_prod
import Theorems.hex_39.hex_71.Thm_GroundTheory_Automorphic_GodementJacquet_ord_zpow_uniformizer
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_31.hex_7f.Thm_GroundTheory_Automorphic_Iwasawa_coe_torusPow
import Theorems.hex_dd.hex_2f.Thm_GroundTheory_Automorphic_Iwasawa_exists_eq_mul_torusPow_iwasawaExponent
import Theorems.hex_80.hex_3e.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent
import Theorems.hex_2e.hex_8d.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent_inf_integralGL_iff
import Theorems.hex_96.hex_59.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_mem_borel
import Theorems.hex_c2.hex_d1.Thm_GroundTheory_Automorphic_Iwasawa_unipotent_le_borel
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Automorphic_Spherical_bdd_of_mem
import Theorems.hex_bf.hex_d1.Thm_GroundTheory_Automorphic_Spherical_bdd_one_of_mem_maximalIdeal
import Theorems.hex_0d.hex_6f.Thm_GroundTheory_Automorphic_Spherical_bdd_zpow
import Theorems.hex_e7.hex_e6.Thm_GroundTheory_Automorphic_Spherical_le_of_bdd_zpow
import Theorems.hex_b3.hex_72.Thm_GroundTheory_Automorphic_Spherical_mem_of_bdd
import Theorems.hex_fe.hex_80.Thm_GroundTheory_Automorphic_Spherical_mul_mem_of_forall_mem
import Theorems.hex_ca.hex_e0.Thm_GroundTheory_Automorphic_Spherical_residueLift_sub_mem
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
namespace Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "ϖ" => (GLnLocal.uniformizer F : F)
variable (F) in

def digitSum (m : ℕ) (a : Fin m → 𝓀[F]) : F :=
  ∑ t : Fin m, (residueLift F (a t) : F) * ϖ ^ (t : ℕ)
theorem digitSum_succ (m : ℕ) (a : Fin (m + 1) → 𝓀[F]) :
    digitSum F (m + 1) a = residueLift F (a 0) + ϖ * digitSum F m (Fin.tail a) := by
  rw [digitSum, Fin.sum_univ_succ, digitSum, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Fin.tail]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring
theorem digitSum_mem (m : ℕ) (a : Fin m → 𝓀[F]) : digitSum F m a ∈ 𝒪[F] :=
  Subring.sum_mem _ fun t _ =>
    Subring.mul_mem _ (residueLift F (a t)).2 (Subring.pow_mem _ (GLnLocal.uniformizer F).2 _)
theorem exists_eq_uniformizer_pow_mul {m : ℕ} {x : F} (hx : Bdd F m x) :
    ∃ y ∈ 𝒪[F], x = ϖ ^ m * y := by
  have hϖ : ϖ ≠ 0 := Cartan.uniformizer_ne_zero F
  refine ⟨(ϖ ^ m)⁻¹ * x, ?_, by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hϖ), one_mul]⟩
  apply mem_of_bdd
  have := (bdd_zpow (F := F) (-(m : ℤ))).mul hx
  rwa [neg_add_cancel, _root_.zpow_neg, zpow_natCast] at this
theorem exists_digitSum (m : ℕ) {x : F} (hx : x ∈ 𝒪[F]) :
    ∃ a : Fin m → 𝓀[F], Bdd F m (x - digitSum F m a) := by
  induction m generalizing x with
  | zero => exact ⟨Fin.elim0, by simpa [digitSum] using bdd_of_mem hx⟩
  | succ m ih =>
    set a₀ := IsLocalRing.residue 𝒪[F] ⟨x, hx⟩
    have h1 : Bdd F 1 (x - residueLift F a₀) := by
      have := (bdd_one_of_mem_maximalIdeal (residueLift_sub_mem (F := F) ⟨x, hx⟩)).neg
      convert this using 1
      push_cast
      ring
    obtain ⟨y, hy, hxy⟩ := exists_eq_uniformizer_pow_mul (m := 1) (by simpa using h1)
    obtain ⟨a', ha'⟩ := ih hy
    refine ⟨Fin.cons a₀ a', ?_⟩
    rw [digitSum_succ, Fin.cons_zero, Fin.tail_cons]
    have heq : x - ((residueLift F a₀ : F) + ϖ * digitSum F m a') = ϖ * (y - digitSum F m a') := by
      rw [mul_sub, ← pow_one ϖ, ← hxy]
      ring
    rw [heq]
    have := (bdd_zpow (F := F) 1).mul ha'
    rw [zpow_one] at this
    convert this using 1
    push_cast
    ring
abbrev UpperPairs (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
variable (F) in

abbrev NormalData (l : Fin n → ℕ) : Type _ := ∀ p : UpperPairs n, Fin (l p.1.1) → 𝓀[F]
variable (F) in

def normalMat (l : Fin n → ℕ) (c : NormalData F l) : Matrix (Fin n) (Fin n) F :=
  fun i j => if h : i < j then digitSum F (l i) (c ⟨(i, j), h⟩) else if i = j then ϖ ^ l i else 0
theorem normalMat_of_lt (l : Fin n → ℕ) (c : NormalData F l) {i j : Fin n} (h : i < j) :
    normalMat F l c i j = digitSum F (l i) (c ⟨(i, j), h⟩) := by
  simp [normalMat, h]
theorem normalMat_self (l : Fin n → ℕ) (c : NormalData F l) (i : Fin n) :
    normalMat F l c i i = ϖ ^ l i := by
  simp [normalMat]
theorem normalMat_of_gt (l : Fin n → ℕ) (c : NormalData F l) {i j : Fin n} (h : j < i) :
    normalMat F l c i j = 0 := by
  simp [normalMat, not_lt.2 h.le, (ne_of_lt h).symm]
theorem normalMat_isUpperTriangular (l : Fin n → ℕ) (c : NormalData F l) :
    (normalMat F l c).IsUpperTriangular := fun _ _ h => normalMat_of_gt l c h
theorem det_normalMat (l : Fin n → ℕ) (c : NormalData F l) :
    (normalMat F l c).det = ∏ i, ϖ ^ l i := by
  rw [det_of_isUpperTriangular (normalMat_isUpperTriangular l c)]
  exact Finset.prod_congr rfl fun i _ => normalMat_self l c i
theorem det_normalMat_ne_zero (l : Fin n → ℕ) (c : NormalData F l) : (normalMat F l c).det ≠ 0 := by
  rw [det_normalMat]
  exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Cartan.uniformizer_ne_zero F)
variable (F) in

def normalGL (l : Fin n → ℕ) (c : NormalData F l) : GL (Fin n) F :=
  ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_normalMat_ne_zero l c))).unit
theorem coe_normalGL (l : Fin n → ℕ) (c : NormalData F l) :
    (normalGL F l c : Matrix (Fin n) (Fin n) F) = normalMat F l c :=
  IsUnit.unit_spec _
theorem diag_mul_torusPow' {u : GL (Fin n) F} (hu : u ∈ unipotent F n) (l : Fin n → ℤ) (i j : Fin n) :
    ((u * torusPow F n l : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = u i j * ϖ ^ l j := by
  rw [Units.val_mul, coe_torusPow, mul_diagonal]
theorem exists_reduce_row (l : Fin n → ℕ) {h : GL (Fin n) F} (hB : h ∈ Iwasawa.borel F n)
    (hd : ∀ a, h a a = ϖ ^ l a) (hO : ∀ a b, h a b ∈ 𝒪[F]) (i : Fin n) :
    ∃ k ∈ integralGL F n, h * k ∈ Iwasawa.borel F n ∧ (∀ a, (h * k) a a = ϖ ^ l a) ∧
      (∀ a b, (h * k) a b ∈ 𝒪[F]) ∧ (∀ a b, i < a → (h * k) a b = h a b) ∧
      ∀ j, i < j → ∃ e : Fin (l i) → 𝓀[F], (h * k) i j = digitSum F (l i) e := by
  classical
  have hBU : (h : Matrix (Fin n) (Fin n) F).IsUpperTriangular := (Iwasawa.mem_borel F n).1 hB
  have hy : ∀ j, ∃ e : Fin (l i) → 𝓀[F], ∃ y ∈ 𝒪[F], h i j - digitSum F (l i) e = ϖ ^ l i * y :=
    fun j => by
      obtain ⟨e, he⟩ := exists_digitSum (l i) (hO i j)
      obtain ⟨y, hy, hxy⟩ := exists_eq_uniformizer_pow_mul he
      exact ⟨e, y, hy, hxy⟩
  choose e y hyO hxy using hy
  set A : Matrix (Fin n) (Fin n) F := Matrix.of fun a b => if a = i ∧ i < b then -y b else 0
    with hA
  set E : Matrix (Fin n) (Fin n) F := 1 + A with hE
  have hEU : E.IsUpperTriangular := by
    intro a b hab
    have hab' : b < a := hab
    simp only [hE, hA, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_ne (ne_of_gt hab')]
    split_ifs with h1
    · exact absurd (h1.1 ▸ h1.2) (not_lt.2 hab'.le)
    · simp
  have hEd : ∀ a, E a a = 1 := fun a => by
    simp only [hE, hA, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [if_neg (fun h => by obtain ⟨rfl, h2⟩ := h; exact lt_irrefl _ h2), add_zero]
  have hEO : ∀ a b, E a b ∈ 𝒪[F] := fun a b => by
    simp only [hE, hA, Matrix.add_apply, Matrix.of_apply]
    refine Subring.add_mem _ ?_ ?_
    · rw [Matrix.one_apply]
      split_ifs
      · exact (𝒪[F]).one_mem
      · exact (𝒪[F]).zero_mem
    · split_ifs
      · exact Subring.neg_mem _ (hyO b)
      · exact (𝒪[F]).zero_mem
  have hdet : E.det = 1 := by
    rw [det_of_isUpperTriangular hEU]
    simp [hEd]
  set Eg : GL (Fin n) F :=
    ((Matrix.isUnit_iff_isUnit_det E).2 (by rw [hdet]; exact isUnit_one)).unit with hEgdef
  have hEg : (Eg : Matrix (Fin n) (Fin n) F) = E := IsUnit.unit_spec _
  have hEgN : Eg ∈ unipotent F n :=
    (mem_unipotent F n).2 ⟨by rw [hEg]; exact hEU, fun a => by
      rw [hEg]; exact hEd a⟩
  have hEgK : Eg ∈ integralGL F n :=
    ((mem_unipotent_inf_integralGL_iff F n).2 ⟨hEgN, fun a b => by
      rw [hEg]; exact hEO a b⟩).2
  have hmul : ∀ a b, (h * Eg : GL (Fin n) F) a b = h a b + if i < b then h a i * -y b else 0 := by
    intro a b
    rw [Units.val_mul, hEg, hE, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    by_cases hib : i < b
    · rw [if_pos hib, Finset.sum_eq_single i]
      · simp [hA, hib]
      · intro m _ hm
        simp [hA, hm]
      · simp
    · rw [if_neg hib]
      exact Finset.sum_eq_zero fun m _ => by simp [hA, hib]
  refine ⟨Eg, hEgK, (Iwasawa.borel F n).mul_mem hB (unipotent_le_borel F n hEgN), fun a => ?_,
    fun a b => ?_, fun a b hia => ?_, fun j hij => ⟨e j, ?_⟩⟩
  · rw [mul_apply_self_of_mem_borel F n hB (unipotent_le_borel F n hEgN), hd, hEgN.2, mul_one]
  · rw [hmul]
    refine Subring.add_mem _ (hO a b) ?_
    split_ifs
    · exact Subring.mul_mem _ (hO a i) (Subring.neg_mem _ (hyO b))
    · exact (𝒪[F]).zero_mem
  · rw [hmul, hBU hia, zero_mul, ite_self, add_zero]
  · rw [hmul, if_pos hij, hd]
    linear_combination hxy j
theorem exists_normalGL {g : GL (Fin n) F} (hg : ∀ i j, g i j ∈ 𝒪[F]) :
    ∃ l : Fin n → ℕ, ∃ c : NormalData F l,
      (QuotientGroup.mk (normalGL F l c) : GL (Fin n) F ⧸ integralGL F n) = QuotientGroup.mk g := by
  classical
  obtain ⟨u, hu, k₀, hk₀, he⟩ := exists_eq_mul_torusPow_iwasawaExponent F n g
  set L := iwasawaExponent F n g
  set h := u * torusPow F n L with hh
  have hhg : h = g * k₀⁻¹ := by rw [he, mul_inv_cancel_right]
  have hO : ∀ i j, h i j ∈ 𝒪[F] := fun i j => by
    rw [hhg]
    rw [Units.val_mul]
    exact mul_mem_of_forall_mem hg
      ((mem_integralGL_iff F n).1 ((integralGL F n).inv_mem hk₀)).1 i j
  have hdiag : ∀ i, h i i = ϖ ^ L i := fun i => by
    change ((u * torusPow F n L : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i = _
    rw [diag_mul_torusPow' hu, hu.2 i, one_mul]
  have hL : ∀ i, 0 ≤ L i := fun i => by
    have := bdd_of_mem (hO i i)
    rw [hdiag] at this
    exact le_of_bdd_zpow this
  set l : Fin n → ℕ := fun i => (L i).toNat with hldef
  have hdl : ∀ i, h i i = ϖ ^ l i := fun i => by
    rw [hdiag, hldef, ← zpow_natCast, Int.toNat_of_nonneg (hL i)]
  have hB : h ∈ Iwasawa.borel F n :=
    (Iwasawa.borel F n).mul_mem (unipotent_le_borel F n hu) (torusPow_mem_borel F n L)
  have red : ∀ r : ℕ, ∃ k ∈ integralGL F n, h * k ∈ Iwasawa.borel F n ∧ (∀ a, (h * k) a a = ϖ ^ l a) ∧
      (∀ a b, (h * k) a b ∈ 𝒪[F]) ∧ ∀ i j : Fin n, i < j → n ≤ r + i →
        ∃ e : Fin (l i) → 𝓀[F], (h * k) i j = digitSum F (l i) e := by
    intro r
    induction r with
    | zero =>
      refine ⟨1, one_mem _, by simpa using hB, by simpa using hdl, by simpa using hO,
        fun i j _ hi => absurd hi ?_⟩
      have := i.2
      omega
    | succ r ih =>
      obtain ⟨k, hk, hB', hd', hO', hred⟩ := ih
      by_cases hr : r < n
      · set i₀ : Fin n := ⟨n - 1 - r, by omega⟩ with hi₀
        obtain ⟨k', hk', hB'', hd'', hO'', hrows, hrow⟩ := exists_reduce_row l hB' hd' hO' i₀
        refine ⟨k * k', mul_mem hk hk', by rwa [← mul_assoc], by rwa [← mul_assoc],
          by rwa [← mul_assoc], fun i j hij hi => ?_⟩
        rw [← mul_assoc]
        by_cases hii : i = i₀
        · subst hii
          exact hrow j hij
        · have hne : (i : ℕ) ≠ n - 1 - r := fun h' => hii (Fin.ext h')
          have hi' : i₀ < i := by
            rw [Fin.lt_def]
            show n - 1 - r < (i : ℕ)
            omega
          rw [hrows i j hi']
          exact hred i j hij (by omega)
      · exact ⟨k, hk, hB', hd', hO', fun i j hij hi => hred i j hij (by omega)⟩
  obtain ⟨k, hk, hB', hd', hO', hred⟩ := red n
  set c : NormalData F l := fun p => (hred p.1.1 p.1.2 p.2 (Nat.le_add_right _ _)).choose
    with hcdef
  have hc : ∀ p : UpperPairs n, (h * k) p.1.1 p.1.2 = digitSum F (l p.1.1) (c p) := fun p =>
    (hred p.1.1 p.1.2 p.2 (Nat.le_add_right _ _)).choose_spec
  have hBU : ((h * k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).IsUpperTriangular :=
    (Iwasawa.mem_borel F n).1 hB'
  refine ⟨l, c, ?_⟩
  have heq : normalGL F l c = h * k := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [coe_normalGL]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [normalMat_of_lt l c hij]
      exact (hc ⟨(i, j), hij⟩).symm
    · rw [normalMat_self]
      exact (hd' i).symm
    · rw [normalMat_of_gt l c hij]
      exact (hBU hij).symm
  rw [heq, hhg, mul_assoc]
  exact QuotientGroup.mk_mul_of_mem g ((integralGL F n).mul_mem ((integralGL F n).inv_mem hk₀) hk)
theorem ordDet_normalGL (l : Fin n → ℕ) (c : NormalData F l) :
    GodementJacquet.ordDet (normalGL F l c) = ∑ i, (l i : ℤ) := by
  rw [GodementJacquet.ordDet, coe_normalGL, det_normalMat,
    GodementJacquet.ord_prod _ (fun i _ => pow_ne_zero _ (Cartan.uniformizer_ne_zero F))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zpow_natCast, GodementJacquet.ord_zpow_uniformizer]
theorem normalGL_apply_mem (l : Fin n → ℕ) (c : NormalData F l) (i j : Fin n) :
    (normalGL F l c) i j ∈ 𝒪[F] := by
  rw [coe_normalGL]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [normalMat_of_lt l c hij]
    exact digitSum_mem _ _
  · rw [normalMat_self]
    exact Subring.pow_mem _ (GLnLocal.uniformizer F).2 _
  · rw [normalMat_of_gt l c hij]
    exact (𝒪[F]).zero_mem
variable (F n) in

def integralShell (k : ℕ) : Set (GL (Fin n) F) :=
  {g | (∀ i j, g i j ∈ 𝒪[F]) ∧ GodementJacquet.ordDet g = k}
theorem normalGL_mem_integralShell (l : Fin n → ℕ) (c : NormalData F l) :
    normalGL F l c ∈ integralShell F n (∑ i, l i) :=
  ⟨normalGL_apply_mem l c, by rw [ordDet_normalGL]; push_cast; rfl⟩
theorem mul_mem_integralShell {k : ℕ} {g a b : GL (Fin n) F} (hg : g ∈ integralShell F n k)
    (ha : a ∈ integralGL F n) (hb : b ∈ integralGL F n) : a * g * b ∈ integralShell F n k := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨fun i j => ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact mul_mem_of_forall_mem (mul_mem_of_forall_mem ((mem_integralGL_iff F n).1 ha).1 h1)
      ((mem_integralGL_iff F n).1 hb).1 i j
  · rw [GodementJacquet.ordDet_mul, GodementJacquet.ordDet_mul,
      GodementJacquet.ordDet_of_mem_integralGL ha, GodementJacquet.ordDet_of_mem_integralGL hb, h2]
    ring
theorem mul_mem_integralShell_iff {k : ℕ} {a g b : GL (Fin n) F} (ha : a ∈ integralGL F n)
    (hb : b ∈ integralGL F n) : a * g * b ∈ integralShell F n k ↔ g ∈ integralShell F n k := by
  refine ⟨fun h => ?_, fun h => mul_mem_integralShell h ha hb⟩
  have := mul_mem_integralShell h ((integralGL F n).inv_mem ha) ((integralGL F n).inv_mem hb)
  simpa [mul_assoc] using this
theorem exists_normalGL_of_mem {k : ℕ} {g : GL (Fin n) F} (hg : g ∈ integralShell F n k) :
    ∃ l ∈ Finset.Nat.antidiagonalTuple n k, ∃ c : NormalData F l,
      (QuotientGroup.mk (normalGL F l c) : GL (Fin n) F ⧸ integralGL F n) = QuotientGroup.mk g := by
  obtain ⟨l, c, hc⟩ := exists_normalGL hg.1
  have hk : (normalGL F l c)⁻¹ * g ∈ integralGL F n := QuotientGroup.eq.1 hc
  have h1 := GodementJacquet.ordDet_mul (normalGL F l c) ((normalGL F l c)⁻¹ * g)
  rw [mul_inv_cancel_left, GodementJacquet.ordDet_of_mem_integralGL hk, add_zero, hg.2,
    ordDet_normalGL] at h1
  refine ⟨l, Finset.Nat.mem_antidiagonalTuple.2 ?_, c, hc⟩
  exact_mod_cast h1.symm
theorem integralShell_eq (k : ℕ) :
    integralShell F n k = ⋃ (l : Finset.Nat.antidiagonalTuple n k) (c : NormalData F l.1),
      normalGL F l.1 c • (integralGL F n : Set (GL (Fin n) F)) := by
  ext g
  simp only [Set.mem_iUnion]
  constructor
  · intro hg
    obtain ⟨l, hl, c, hc⟩ := exists_normalGL_of_mem hg
    have hk : (normalGL F l c)⁻¹ * g ∈ integralGL F n := QuotientGroup.eq.1 hc
    exact ⟨⟨l, hl⟩, c, _, hk, by simp [smul_eq_mul]⟩
  · rintro ⟨⟨l, hl⟩, c, k', hk', rfl⟩
    have := mul_mem_integralShell (normalGL_mem_integralShell l c) (integralGL F n).one_mem hk'
    rw [one_mul, Finset.Nat.mem_antidiagonalTuple.1 hl] at this
    exact this
theorem isCompact_integralShell (k : ℕ) : IsCompact (integralShell F n k) := by
  rw [integralShell_eq]
  exact isCompact_iUnion fun l => isCompact_iUnion fun c => (isCompact_integralGL F n).smul _
theorem isOpen_integralShell (k : ℕ) : IsOpen (integralShell F n k) := by
  rw [integralShell_eq]
  exact isOpen_iUnion fun l => isOpen_iUnion fun c => (isOpen_integralGL F n).smul _
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
variable (μ) in

def integralHecke (k : ℕ) : SphericalHecke μ (F := F) (n := n) :=
  indicatorHecke μ (integralShell F n k) (isCompact_integralShell k) (isOpen_integralShell k)
    fun a ha x => ⟨by simpa using mul_mem_integralShell_iff (g := x) (k := k) ha (integralGL F n).one_mem,
      by simpa using mul_mem_integralShell_iff (g := x) (k := k) (integralGL F n).one_mem ha⟩
end Spherical
end GroundTheory.Automorphic



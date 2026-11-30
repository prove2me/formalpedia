-- Prove2me | Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:45:30.088755+00:00
-- url     : https://prove2.me/theorems/820bd97f-d485-578e-83f1-ff8340ed922f
-- title:
--   Dual Isogeny Exists
-- statement:
--   Definitions and structural lemmas for Dual Isogeny Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Theorems.hex_fd.hex_6b.Thm_GroundTheory_Arith_Abelian_Isogeny_app_add_constMap
import Theorems.hex_aa.hex_cc.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_eq_insepDeg_mul
import Theorems.hex_85.hex_56.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_comap_eq_pow
import Theorems.hex_2b.hex_23.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_insepDeg_eq_pow
import Theorems.hex_be.hex_80.Thm_GroundTheory_Arith_Abelian_Isogeny_genEval_app
import Theorems.hex_06.hex_ce.Thm_GroundTheory_Arith_Abelian_Isogeny_homComp_toHom
import Theorems.hex_b9.hex_5b.Thm_GroundTheory_Arith_Abelian_Isogeny_insepDeg_pos
import Theorems.hex_9d.hex_15.Thm_GroundTheory_Arith_Abelian_Isogeny_mem_fixedKer_of_forall
import Theorems.hex_91.hex_da.Thm_GroundTheory_Arith_Abelian_Isogeny_mulIsogeny_val
import Theorems.hex_49.hex_99.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_mulIsogeny
import Theorems.hex_c2.hex_dd.Thm_GroundTheory_Arith_Abelian_card_torsion_lt
import Theorems.hex_ba.hex_11.Thm_GroundTheory_Arith_Abelian_degree_mulIsogeny
import Theorems.hex_e7.hex_73.Thm_GroundTheory_Arith_Abelian_le_powField_of_finSepDegree_lt
import Theorems.hex_fd.hex_59.Thm_GroundTheory_Arith_Abelian_mem_powField_iff
import Theorems.hex_5c.hex_b5.Thm_GroundTheory_Arith_Abelian_translate_zero
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_a6.hex_14.Thm_P2M_GroundTheory_Arith_Abelian_algHom_eq_of_map_genericPoint__d74ac6c6f0e7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some


set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
section Prelim
variable [DecidableEq F] {E : WeierstrassCurve F} [E.IsElliptic]
theorem Isogeny.mulIsogeny_comap_mul (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (mulIsogeny E (m * n) (mul_ne_zero hm hn)).comap =
      (mulIsogeny E m hm).comap.comp (mulIsogeny E n hn).comap := by
  apply algHom_eq_of_map_genericPoint' E
  rw [Isogeny.map_comap_genericPoint, ← Point.map_map, Isogeny.map_comap_genericPoint, mulIsogeny_val,
    mulIsogeny_val, map_zsmul, Isogeny.map_comap_genericPoint, mulIsogeny_val, mul_comm, mul_zsmul]
theorem Isogeny.comap_mulIsogeny_one (f : E.toAffine.FunctionField) :
    (mulIsogeny E 1 one_ne_zero).comap f = f := by
  have : (mulIsogeny E 1 one_ne_zero).comap = AlgHom.id F _ := by
    apply algHom_eq_of_map_genericPoint' E
    rw [Isogeny.map_comap_genericPoint, mulIsogeny_val, one_zsmul]
    cases genericPoint E <;> rfl
  rw [this]; rfl
end Prelim
theorem not_isGenPt_constMap [DecidableEq F] (E : WeierstrassCurve F) {L : Type*} [Field L]
    [Algebra F L] [DecidableEq L] (c : E.toAffine.Point) : ¬ IsGenPt E (constMap E L c) := by
  cases c with
  | zero => exact fun h => h
  | some x y h => exact fun ht => ht (isAlgebraic_algebraMap x)
section Frobenius
variable [IsAlgClosed F] [DecidableEq F] {E : WeierstrassCurve F} [E.IsElliptic]
theorem mulIsogeny_congr {m n : ℤ} (h : m = n) (hm : m ≠ 0) (hn : n ≠ 0) :
    mulIsogeny E m hm = mulIsogeny E n hn := by
  subst h; rfl
theorem exists_mulIsogeny_comap_eq_pow_char (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (f : E.toAffine.FunctionField) :
    ∃ g, (mulIsogeny E p (by exact_mod_cast hp.out.ne_zero)).comap f = g ^ p := by
  set φ := mulIsogeny E p (by exact_mod_cast hp.out.ne_zero)
  have := φ.finiteDimensional
  have hker : Nat.card φ.pointHom.ker = Nat.card {P : E.toAffine.Point // (p : ℤ) • P = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P => by
      rw [AddMonoidHom.mem_ker, Isogeny.pointHom_apply, Isogeny.pointMap_mulIsogeny])
  have hdeg : Module.finrank φ.comap.fieldRange E.toAffine.FunctionField = p ^ 2 := by
    have := degree_mulIsogeny E (n := (p : ℤ)) (by exact_mod_cast hp.out.ne_zero)
    rw [Int.natAbs_natCast] at this
    exact this
  have hlt : Field.finSepDegree φ.comap.fieldRange E.toAffine.FunctionField <
      Module.finrank φ.comap.fieldRange E.toAffine.FunctionField := by
    have h1 := φ.finSepDegree_le_card_ker
    have h2 := card_torsion_lt E p
    omega
  have hle := le_powField_of_finSepDegree_lt E p φ.comap.fieldRange hlt
  obtain ⟨g, hg⟩ := (mem_powField_iff E p _).mp (hle ⟨f, rfl⟩)
  exact ⟨g, hg.symm⟩
theorem exists_mulIsogeny_comap_eq_pow (q : ℕ) (hq : ∃ n, q = ringExpChar F ^ n)
    (hq0 : (q : ℤ) ≠ 0) (f : E.toAffine.FunctionField) :
    ∃ g, (mulIsogeny E q hq0).comap f = g ^ q := by
  obtain ⟨n, rfl⟩ := hq
  revert hq0
  induction n generalizing f with
  | zero =>
    intro hq0
    refine ⟨f, ?_⟩
    rw [mulIsogeny_congr (by simp) hq0 one_ne_zero, Isogeny.comap_mulIsogeny_one, pow_zero,
      pow_one]
  | succ n ih =>
    intro hq0
    have he0 : ((ringExpChar F : ℕ) : ℤ) ≠ 0 := by
      have := (expChar_pos F (ringExpChar F)).ne'
      exact_mod_cast this
    have hn0 : ((ringExpChar F ^ n : ℕ) : ℤ) ≠ 0 := by
      push_cast; exact pow_ne_zero _ he0
    obtain ⟨g, hg⟩ : ∃ g, (mulIsogeny E (ringExpChar F) he0).comap f = g ^ ringExpChar F := by
      rcases expChar_is_prime_or_one F (ringExpChar F) with hpr | h1
      · have : Fact (ringExpChar F).Prime := ⟨hpr⟩
        have : CharP F (ringExpChar F) := by
          have hc : ringChar F = ringExpChar F := by
            have := hpr.two_le
            simp only [ringExpChar] at this ⊢
            omega
          rw [← hc]; exact ringChar.charP F
        exact exists_mulIsogeny_comap_eq_pow_char (ringExpChar F) f
      · refine ⟨f, ?_⟩
        rw [mulIsogeny_congr (by rw [h1]; rfl) he0 one_ne_zero, Isogeny.comap_mulIsogeny_one, h1,
          pow_one]
    obtain ⟨h, hh⟩ := ih g hn0
    refine ⟨h, ?_⟩
    have hmul : ((ringExpChar F ^ (n + 1) : ℕ) : ℤ) =
        ((ringExpChar F ^ n : ℕ) : ℤ) * ((ringExpChar F : ℕ) : ℤ) := by push_cast; ring
    rw [mulIsogeny_congr hmul hq0 (mul_ne_zero hn0 he0), Isogeny.mulIsogeny_comap_mul _ _ hn0 he0,
      AlgHom.comp_apply, hg, map_pow, hh, ← pow_mul, pow_succ]
end Frobenius
section Dual
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
namespace Isogeny
theorem toHom_injective : Function.Injective (toHom : Isogeny E E' → isogHom E E') :=
  fun a b h => Subtype.ext (show a.1 = b.1 from congrArg (fun Q : isogHom E E' => Q.1) h)
theorem comp_assoc {E''' : WeierstrassCurve F} [E'''.IsElliptic] (χ : Isogeny E'' E''')
    (ψ : Isogeny E' E'') (φ : Isogeny E E') : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  apply toHom_injective
  rw [← homComp_toHom, ← homComp_toHom, ← homComp_toHom, ← homComp_toHom, homComp_assoc]
set_option synthInstance.maxHeartbeats 400000 in

theorem exists_lift (φ : Isogeny E E') {L : Type u} [Field L] [Algebra F L]
    (P : (E'.baseChange L).toAffine.Point) (hP : IsGenPt E' P) :
    ∃ τ : E.toAffine.FunctionField →ₐ[F] AlgebraicClosure L,
      τ.comp φ.comap = (IsScalarTower.toAlgHom F L (AlgebraicClosure L)).comp (genEval E' P hP) := by
  have := φ.finiteDimensional
  set M := φ.comap.fieldRange
  set Ω := AlgebraicClosure L
  set ι := IsScalarTower.toAlgHom F L Ω
  set j : M →ₐ[F] Ω := (ι.comp (genEval E' P hP)).comp φ.comap.equivFieldRange.symm.toAlgHom
  letI : Algebra M Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let τ₀ : E.toAffine.FunctionField →ₐ[M] Ω := IsAlgClosed.lift
  refine ⟨τ₀.restrictScalars F, AlgHom.ext fun f => ?_⟩
  have h1 := τ₀.commutes ⟨φ.comap f, f, rfl⟩
  have h2 : φ.comap.equivFieldRange.symm ⟨φ.comap f, f, rfl⟩ = f := by
    rw [AlgEquiv.symm_apply_eq]; exact Subtype.ext (by simp)
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  rw [show φ.comap f = algebraMap M E.toAffine.FunctionField ⟨φ.comap f, f, rfl⟩ from rfl, h1]
  show ι (genEval E' P hP (φ.comap.equivFieldRange.symm ⟨φ.comap f, f, rfl⟩)) = _
  rw [h2]
variable (φ : Isogeny E E')
theorem exists_comap_eq_mulIsogeny_comap (f : E.toAffine.FunctionField) :
    ∃ g : E'.toAffine.FunctionField, φ.comap g =
      (mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne')).comap f := by
  set q := φ.insepDeg
  set k := Nat.card φ.pointHom.ker
  have hk : (k : ℤ) ≠ 0 := by
    have : 0 < k := Nat.card_pos
    exact_mod_cast this.ne'
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast φ.insepDeg_pos.ne'
  have hdeg : ((φ.degree : ℕ) : ℤ) = (k : ℤ) * (q : ℤ) := by
    rw [degree_eq_insepDeg_mul]; push_cast; ring
  obtain ⟨g, hg⟩ := exists_mulIsogeny_comap_eq_pow q φ.exists_insepDeg_eq_pow hq f
  have hfix : (mulIsogeny E k hk).comap g ∈ φ.fixedKer := by
    apply mem_fixedKer_of_forall
    intro T hT
    have hkT : (k : ℤ) • T = 0 := by
      have := card_nsmul_eq_zero' (G := φ.pointHom.ker) (x := ⟨T, hT⟩)
      have := congrArg Subtype.val this
      simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at this
      rw [natCast_zsmul]; exact this
    have := DFunLike.congr_fun ((mulIsogeny E k hk).comap_comp_translate T) g
    rw [pointMap_mulIsogeny, hkT, translate_zero] at this
    exact this.symm
  obtain ⟨g', hg'⟩ := φ.exists_comap_eq_pow hfix
  refine ⟨g', ?_⟩
  rw [mulIsogeny_congr hdeg _ (mul_ne_zero hk hq), mulIsogeny_comap_mul _ _ hk hq, AlgHom.comp_apply,
    hg, map_pow, hg']
noncomputable def dualComap : E.toAffine.FunctionField →ₐ[F] E'.toAffine.FunctionField :=
  φ.comap.equivFieldRange.symm.toAlgHom.comp
    ((mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne')).comap.codRestrict
      φ.comap.fieldRange.toSubalgebra (fun f => by
        obtain ⟨g, hg⟩ := φ.exists_comap_eq_mulIsogeny_comap f
        exact ⟨g, hg⟩))
theorem comap_dualComap (f : E.toAffine.FunctionField) :
    φ.comap (φ.dualComap f) =
      (mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne')).comap f := by
  have := φ.comap.equivFieldRange.apply_symm_apply
    ((mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne')).comap.codRestrict
      φ.comap.fieldRange.toSubalgebra (fun f => by
        obtain ⟨g, hg⟩ := φ.exists_comap_eq_mulIsogeny_comap f
        exact ⟨g, hg⟩) f)
  exact congrArg Subtype.val this
noncomputable def dualPt : (E.baseChange E'.toAffine.FunctionField).toAffine.Point :=
  Point.map φ.dualComap (genericPoint E)
theorem isGenPt_dualPt : IsGenPt E φ.dualPt := isGenPt_map_genericPoint E _
theorem map_dualPt_of_lift {L : Type u} [Field L] [Algebra F L] [DecidableEq L]
    (P : (E'.baseChange L).toAffine.Point) (hP : IsGenPt E' P)
    (τ : E.toAffine.FunctionField →ₐ[F] AlgebraicClosure L)
    (hτ : τ.comp φ.comap = (IsScalarTower.toAlgHom F L (AlgebraicClosure L)).comp (genEval E' P hP)) :
    haveI := Classical.decEq (AlgebraicClosure L)
    Point.map (IsScalarTower.toAlgHom F L (AlgebraicClosure L))
        (Point.map (genEval E' P hP) φ.dualPt) =
      (φ.degree : ℤ) • Point.map τ (genericPoint E) := by
  classical
  have : φ.comap.comp φ.dualComap =
      (mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne')).comap :=
    AlgHom.ext φ.comap_dualComap
  rw [dualPt, Point.map_map, Point.map_map, ← hτ, AlgHom.comp_assoc, this, ← Point.map_map,
    map_comap_genericPoint, mulIsogeny_val, map_zsmul]
theorem respectsAdd_dualPt : RespectsAdd E' E φ.dualPt := by
  classical
  rw [respectsAdd_iff]
  intro L _ _ _ P₁ P₂ h₁ h₂ h₃
  set Ω := AlgebraicClosure L
  set ι := IsScalarTower.toAlgHom F L Ω
  obtain ⟨τ₁, hτ₁⟩ := φ.exists_lift P₁ h₁
  obtain ⟨τ₂, hτ₂⟩ := φ.exists_lift P₂ h₂
  set R₁ := Point.map τ₁ (genericPoint E)
  set R₂ := Point.map τ₂ (genericPoint E)
  have hR₁ : IsGenPt E R₁ := isGenPt_map_genericPoint E τ₁
  have hR₂ : IsGenPt E R₂ := isGenPt_map_genericPoint E τ₂
  have happ : ∀ (P : (E'.baseChange L).toAffine.Point) (hP : IsGenPt E' P)
      (τ : E.toAffine.FunctionField →ₐ[F] Ω) (hτ : τ.comp φ.comap = ι.comp (genEval E' P hP)),
      φ.app (Point.map τ (genericPoint E)) (isGenPt_map_genericPoint E τ) = Point.map ι P := by
    intro P hP τ hτ
    rw [φ.app_eq_map_comp, ← eq_genEval E τ rfl, hτ, ← Point.map_map, map_genEval_genericPoint]
  have hR₃ : IsGenPt E (R₁ + R₂) := by
    by_contra hn
    obtain ⟨c, hc⟩ := exists_map_eq_of_not_isGenPt E _ hn
    have hR₂' : R₂ = -R₁ + constMap E Ω c := by rw [hc]; abel
    have e := φ.app_congr hR₂' hR₂ (hR₂' ▸ hR₂)
    have eneg : φ.app (-R₁) (isGenPt_neg hR₁) = -φ.app R₁ hR₁ := map_genEval_neg φ.respectsAdd hR₁
    rw [φ.app_add_constMap (isGenPt_neg hR₁) c, eneg] at e
    have e₁ := happ P₁ h₁ τ₁ hτ₁
    have e₂ := happ P₂ h₂ τ₂ hτ₂
    rw [e₂, e₁] at e
    have : Point.map ι (P₁ + P₂) = constMap E' Ω (φ.pointMap c) := by
      rw [map_add, e]; abel
    have hg := isGenPt_map E' ι h₃
    rw [this] at hg
    exact not_isGenPt_constMap E' (φ.pointMap c) hg
  have hτ₃ : (genEval E (R₁ + R₂) hR₃).comp φ.comap = ι.comp (genEval E' (P₁ + P₂) h₃) := by
    rw [← genEval_app, ← genEval_map]
    apply genEval_congr
    rw [φ.app_add hR₁ hR₂ hR₃, happ P₁ h₁ τ₁ hτ₁, happ P₂ h₂ τ₂ hτ₂, map_add]
  apply Point.map_injective (W' := E) ι
  rw [map_add, φ.map_dualPt_of_lift _ h₁ τ₁ hτ₁, φ.map_dualPt_of_lift _ h₂ τ₂ hτ₂,
    φ.map_dualPt_of_lift _ h₃ _ hτ₃, map_genEval_genericPoint, zsmul_add]
noncomputable def dual : Isogeny E' E :=
  ⟨φ.dualPt, (isIsogeny_iff _).mpr ⟨φ.isGenPt_dualPt, φ.respectsAdd_dualPt⟩⟩
end Isogeny
end Dual
end GroundTheory.Arith.Abelian



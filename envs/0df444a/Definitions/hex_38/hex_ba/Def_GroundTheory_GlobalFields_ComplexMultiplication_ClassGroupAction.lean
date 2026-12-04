-- Prove2me | Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:27:02.491098+00:00
-- url     : https://prove2.me/theorems/38ba3d94-5cfa-5f32-8ff7-b1b85aed94df
-- title:
--   Class Group Action
-- statement:
--   Definitions and structural lemmas for Class Group Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_3a.hex_53.Thm_GroundTheory_Global_Elliptic_classGroup_mk_eq_iff
import Theorems.hex_fb.hex_80.Thm_GroundTheory_Global_Elliptic_exists_idealLattice_of_latticeEnd_eq
import Theorems.hex_a0.hex_04.Thm_GroundTheory_Global_Elliptic_exists_variableChange_eq_weierstrassCurve
import Theorems.hex_09.hex_b1.Thm_GroundTheory_Global_Elliptic_latticeEnd_eq_cmRing_of_ringEquiv
import Theorems.hex_69.hex_60.Thm_GroundTheory_Global_Elliptic_latticeEnd_idealPeriodPair
import Theorems.hex_1b.hex_c7.Thm_GroundTheory_Global_Elliptic_lattice_idealPeriodPair
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_88.hex_96.Thm_GroundTheory_Global_Elliptic_weierstrassCurve_j_eq_iff
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_6f.hex_51.Thm_P2M_GroundTheory_Global_Elliptic_g__g__of_variableChange_2adc7180d0a8
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
import Theorems.hex_d6.hex_3d.Thm_P2M_GroundTheory_Global_Elliptic_weierstrassCurve_j_eq_of_g__g__d45f84b81f0e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620


set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
namespace GroundTheory.Global
namespace Elliptic
theorem exists_variableChange_iff_homothetic (L L' : PeriodPair) :
    (∃ C : VariableChange ℂ, C • weierstrassCurve L = weierstrassCurve L') ↔
      ∃ c : ℂ, c ≠ 0 ∧ (L'.lattice : Set ℂ) = (c * ·) '' L.lattice := by
  rw [← weierstrassCurve_j_eq_iff]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨h₂, h₃⟩ := g₂_g₃_of_variableChange hC
    exact weierstrassCurve_j_eq_of_g₂_g₃ (C.u⁻¹).ne_zero h₂ h₃
  · intro h
    exact exists_variableChange_of_j_eq _ _ h
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (K)
structure CMCurve where

  curve : WeierstrassCurve ℂ
  [isElliptic : curve.IsElliptic]

  endIso : Nonempty (isogEnd curve ≃+* 𝓞 K)
attribute [instance] CMCurve.isElliptic
def CMCurve.setoid : Setoid (CMCurve K) where
  r E E' := ∃ C : VariableChange ℂ, C • E.curve = E'.curve
  iseqv :=
    { refl := fun E ↦ ⟨1, one_smul _ _⟩
      symm := fun ⟨C, h⟩ ↦ ⟨C⁻¹, inv_smul_eq_of_smul_eq C h⟩
      trans := fun ⟨C, h⟩ ⟨C', h'⟩ ↦ ⟨C' * C, by rw [mul_smul, h, h']⟩ }
def ELL : Type _ := Quotient (CMCurve.setoid K)
variable {K}
def CMCurve.toEll (E : CMCurve K) : ELL K := Quotient.mk (CMCurve.setoid K) E
theorem CMCurve.toEll_eq_iff (E E' : CMCurve K) :
    E.toEll = E'.toEll ↔ ∃ C : VariableChange ℂ, C • E.curve = E'.curve :=
  Quotient.eq (r := CMCurve.setoid K)
theorem ELL.exists_eq (x : ELL K) : ∃ E : CMCurve K, E.toEll = x :=
  Quotient.exists_rep x
def CMCurve.ofLattice (L : PeriodPair) (hL : latticeEnd L = cmRing σ) : CMCurve K where
  curve := weierstrassCurve L
  endIso := ⟨(latticeEndEquiv L).symm.trans ((RingEquiv.subringCongr hL).trans (cmRingEquiv σ).symm)⟩
def ellOf (L : PeriodPair) (hL : latticeEnd L = cmRing σ) : ELL K := (CMCurve.ofLattice σ L hL).toEll
theorem ellOf_eq_ellOf_iff {L L' : PeriodPair} (hL : latticeEnd L = cmRing σ)
    (hL' : latticeEnd L' = cmRing σ) :
    ellOf σ L hL = ellOf σ L' hL' ↔ ∃ c : ℂ, c ≠ 0 ∧ (L'.lattice : Set ℂ) = (c * ·) '' L.lattice := by
  rw [ellOf, ellOf, CMCurve.toEll_eq_iff]
  exact exists_variableChange_iff_homothetic L L'
section Quadratic
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
theorem CMCurve.exists_lattice (E : CMCurve K) :
    ∃ (L : PeriodPair) (C : VariableChange ℂ) (hL : latticeEnd L = cmRing σ),
      C • E.curve = weierstrassCurve L ∧ (CMCurve.ofLattice σ L hL).toEll = E.toEll := by
  obtain ⟨L, C, hC⟩ := exists_variableChange_eq_weierstrassCurve E.curve
  have hL : latticeEnd L = cmRing σ := latticeEnd_eq_cmRing_of_ringEquiv σ hK L
    ((latticeEndEquiv L).trans ((vcEndEquiv C hC).symm.trans E.endIso.some))
  refine ⟨L, C, hL, hC, ?_⟩
  rw [CMCurve.toEll_eq_iff]
  exact ⟨C⁻¹, inv_smul_eq_of_smul_eq C hC⟩
theorem latticeEnd_ideal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    latticeEnd (idealPeriodPair σ hK I) = cmRing σ :=
  latticeEnd_idealPeriodPair σ hK I
def ellOfIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ELL K :=
  ellOf σ (idealPeriodPair σ hK I⁻¹) (latticeEnd_ideal σ hK I⁻¹)
theorem ellOfIdeal_eq_iff (I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ellOfIdeal σ hK I = ellOfIdeal σ hK J ↔ ClassGroup.mk K I = ClassGroup.mk K J := by
  rw [ellOfIdeal, ellOfIdeal, ellOf_eq_ellOf_iff, lattice_idealPeriodPair, lattice_idealPeriodPair,
    ← classGroup_mk_eq_iff σ hK, map_inv, map_inv, inv_inj]
theorem ellOf_eq_ellOfIdeal {L : PeriodPair} (hL : latticeEnd L = cmRing σ)
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {c : ℂ} (hc : c ≠ 0)
    (h : (L.lattice : Set ℂ) = (c * ·) '' idealLattice σ I) :
    ellOf σ L hL = ellOfIdeal σ hK I⁻¹ := by
  rw [ellOfIdeal, ellOf_eq_ellOf_iff, inv_inv, lattice_idealPeriodPair]
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [h, Set.image_image]
  simp [inv_mul_cancel_left₀ hc]
theorem ellOfIdeal_surjective (x : ELL K) : ∃ I, ellOfIdeal σ hK I = x := by
  obtain ⟨E, rfl⟩ := ELL.exists_eq x
  obtain ⟨L, C, hL, -, hE⟩ := E.exists_lattice σ hK
  obtain ⟨I, c, hc, h⟩ := exists_idealLattice_of_latticeEnd_eq σ hK L hL
  exact ⟨I⁻¹, by rw [← hE, ← ellOf, ellOf_eq_ellOfIdeal σ hK hL hc h]⟩
theorem classGroup_mk_surjective (a : ClassGroup (𝓞 K)) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ClassGroup.mk K I = a :=
  ClassGroup.induction (K := K) (P := fun a ↦ ∃ I, ClassGroup.mk K I = a) (fun I ↦ ⟨I, rfl⟩) a
def classToEll (a : ClassGroup (𝓞 K)) : ELL K :=
  ellOfIdeal σ hK (classGroup_mk_surjective hK a).choose
theorem classToEll_mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    classToEll σ hK (ClassGroup.mk K I) = ellOfIdeal σ hK I :=
  (ellOfIdeal_eq_iff σ hK _ _).2 (classGroup_mk_surjective hK _).choose_spec
def ellEquiv : ClassGroup (𝓞 K) ≃ ELL K :=
  Equiv.ofBijective (classToEll σ hK)
    ⟨fun a b hab ↦ by
      obtain ⟨I, rfl⟩ := classGroup_mk_surjective hK a
      obtain ⟨J, rfl⟩ := classGroup_mk_surjective hK b
      rwa [classToEll_mk, classToEll_mk, ellOfIdeal_eq_iff] at hab,
    fun x ↦ by
      obtain ⟨I, rfl⟩ := ellOfIdeal_surjective σ hK x
      exact ⟨ClassGroup.mk K I, classToEll_mk σ hK I⟩⟩
def ellMulAction : MulAction (ClassGroup (𝓞 K)) (ELL K) :=
  (ellEquiv σ hK).symm.mulAction (ClassGroup (𝓞 K))
end Quadratic
end Elliptic
end GroundTheory.Global



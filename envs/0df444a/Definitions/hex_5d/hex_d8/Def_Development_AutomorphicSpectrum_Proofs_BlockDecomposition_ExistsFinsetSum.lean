-- Prove2me | Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:31:09.807665+00:00
-- url     : https://prove2.me/theorems/5dd8ecc6-a1d0-4910-9164-531f4275c6e2
-- title:
--   Exists Finset Sum
-- statement:
--   Definitions and structural lemmas for Exists Finset Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFinsetSum.lean

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
open DirectSum
section NSum
variable {κ : Type*} {R : Type*} [CommRing R]
  {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
  {V' : ℕ → Type*} [∀ n, AddCommGroup (V' n)] [∀ n, Module R (V' n)]
def NOpsCommute (y : κ → ∀ n, V n →ₗ[R] V (n + 1)) : Prop :=
  ∀ (i j : κ) (n : ℕ) (a : V n), y i (n + 1) (y j n a) = y j (n + 1) (y i n a)
def NSum {y : κ → ∀ n, V n →ₗ[R] V (n + 1)} (_ : NOpsCommute y) : Type _ := ⨁ n, V n
namespace NSum
variable {y : κ → ∀ n, V n →ₗ[R] V (n + 1)} (hy : NOpsCommute y)
  {y' : κ → ∀ n, V' n →ₗ[R] V' (n + 1)} (hy' : NOpsCommute y')
instance : AddCommGroup (NSum hy) := inferInstanceAs (AddCommGroup (⨁ n, V n))
instance : Module R (NSum hy) := inferInstanceAs (Module R (⨁ n, V n))
def of (n : ℕ) : V n →ₗ[R] NSum hy := DirectSum.lof R ℕ V n
def component (n : ℕ) : NSum hy →ₗ[R] V n := DirectSum.component R ℕ V n
@[simp]
theorem component_of (n : ℕ) (a : V n) : component hy n (of hy n a) = a :=
  DirectSum.component.lof_self R n a
theorem lhom_ext {N : Type*} [AddCommGroup N] [Module R N] {f g : NSum hy →ₗ[R] N}
    (h : ∀ n a, f (of hy n a) = g (of hy n a)) : f = g :=
  DirectSum.linearMap_ext R fun n => LinearMap.ext (h n)
theorem induction {C : NSum hy → Prop} (h0 : C 0) (hof : ∀ n a, C (of hy n a))
    (hadd : ∀ a b, C a → C b → C (a + b)) (m : NSum hy) : C m :=
  DirectSum.induction_on (β := V) (motive := C) m h0 hof hadd
def desc {N : Type*} [AddCommGroup N] [Module R N] (φ : ∀ n, V n →ₗ[R] N) : NSum hy →ₗ[R] N :=
  DirectSum.toModule R ℕ N φ
@[simp]
theorem desc_of {N : Type*} [AddCommGroup N] [Module R N] (φ : ∀ n, V n →ₗ[R] N) (n : ℕ)
    (a : V n) : desc hy φ (of hy n a) = φ n a :=
  DirectSum.toModule_lof R n a
def op (i : κ) : Module.End R (NSum hy) := desc hy fun n => of hy (n + 1) ∘ₗ y i n
@[simp]
theorem op_of (i : κ) (n : ℕ) (a : V n) : op hy i (of hy n a) = of hy (n + 1) (y i n a) :=
  desc_of hy _ n a
theorem commute_op (i j : κ) : Commute (op hy i) (op hy j) :=
  lhom_ext hy fun n a => by simp [hy i j n a]
instance : Module (MvPolynomial κ R) (NSum hy) :=
  Module.compHom (NSum hy) (Wick.commEval R (op hy) (commute_op hy)).toRingHom
theorem smul_def (p : MvPolynomial κ R) (m : NSum hy) :
    p • m = Wick.commEval R (op hy) (commute_op hy) p m := rfl
instance : IsScalarTower R (MvPolynomial κ R) (NSum hy) where
  smul_assoc r p m := by rw [smul_def, smul_def, map_smul]; rfl
theorem X_smul (i : κ) (m : NSum hy) : (MvPolynomial.X i : MvPolynomial κ R) • m = op hy i m := by
  rw [smul_def, Wick.commEval_X]
@[simp]
theorem X_smul_of (i : κ) (n : ℕ) (a : V n) :
    (MvPolynomial.X i : MvPolynomial κ R) • of hy n a = of hy (n + 1) (y i n a) := by
  rw [X_smul, op_of]
def lift {N : Type*} [AddCommGroup N] [Module R N] [Module (MvPolynomial κ R) N]
    [IsScalarTower R (MvPolynomial κ R) N] (φ : ∀ n, V n →ₗ[R] N)
    (hφ : ∀ i n a, φ (n + 1) (y i n a) = (MvPolynomial.X i : MvPolynomial κ R) • φ n a) :
    NSum hy →ₗ[MvPolynomial κ R] N where
  toFun := desc hy φ
  map_add' := map_add _
  map_smul' p m := by
    have hX (i : κ) (m : NSum hy) : desc hy φ ((MvPolynomial.X i : MvPolynomial κ R) • m) =
        (MvPolynomial.X i : MvPolynomial κ R) • desc hy φ m := by
      induction m using NSum.induction with
      | h0 => simp
      | hof n a => simp [hφ]
      | hadd a b ha hb => simp only [smul_add, map_add, ha, hb]
    rw [RingHom.id_apply]
    induction p using MvPolynomial.induction_on generalizing m with
    | C a => rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
    | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
    | mul_X p i hp => rw [mul_smul, mul_smul, hp, hX]
@[simp]
theorem lift_of {N : Type*} [AddCommGroup N] [Module R N] [Module (MvPolynomial κ R) N]
    [IsScalarTower R (MvPolynomial κ R) N] (φ : ∀ n, V n →ₗ[R] N) (hφ) (n : ℕ) (a : V n) :
    lift hy φ hφ (of hy n a) = φ n a := desc_of hy φ n a
def map (φ : ∀ n, V n →ₗ[R] V' n) (hφ : ∀ i n a, φ (n + 1) (y i n a) = y' i n (φ n a)) :
    NSum hy →ₗ[MvPolynomial κ R] NSum hy' :=
  lift hy (fun n => of hy' n ∘ₗ φ n) fun i n a => by simp [hφ]
@[simp]
theorem map_of (φ : ∀ n, V n →ₗ[R] V' n) (hφ) (n : ℕ) (a : V n) :
    map hy hy' φ hφ (of hy n a) = of hy' n (φ n a) := lift_of hy _ _ n a
end NSum
end NSum
section Bi
variable {ι κ : Type} {R : Type} [CommRing R]
  {W : ℕ → ℤ → Type} [∀ e t, AddCommGroup (W e t)] [∀ e t, Module R (W e t)]
  {W' : ℕ → ℤ → Type} [∀ e t, AddCommGroup (W' e t)] [∀ e t, Module R (W' e t)]
structure BiOps (W : ℕ → ℤ → Type) [∀ e t, AddCommGroup (W e t)] [∀ e t, Module R (W e t)]
    (ι κ : Type) where

  x : ι → ∀ e t, W e t →ₗ[R] W e (t + 1)

  y : κ → ∀ e t, W e t →ₗ[R] W (e + 1) t

  hx : ∀ i j e t a, x i e (t + 1) (x j e t a) = x j e (t + 1) (x i e t a)

  hy : ∀ k l e t a, y k (e + 1) t (y l e t a) = y l (e + 1) t (y k e t a)

  hxy : ∀ j l e t a, x j (e + 1) t (y l e t a) = y l e (t + 1) (x j e t a)
namespace BiOps
variable (D : BiOps (R := R) W ι κ) (D' : BiOps (R := R) W' ι κ)
theorem hyN (t : ℤ) : NOpsCommute (fun l e => D.y l e t) := fun i j e a => D.hy i j e t a
abbrev NM (t : ℤ) : Type := NSum (D.hyN t)
def xN (j : ι) (t : ℤ) : D.NM t →ₗ[MvPolynomial κ R] D.NM (t + 1) :=
  NSum.map (D.hyN t) (D.hyN (t + 1)) (fun e => D.x j e t) fun l e a => D.hxy j l e t a
@[simp]
theorem xN_of (j : ι) (t : ℤ) (e : ℕ) (a : W e t) :
    D.xN j t (NSum.of (D.hyN t) e a) = NSum.of (D.hyN (t + 1)) e (D.x j e t a) :=
  NSum.map_of (D.hyN t) (D.hyN (t + 1)) (fun e => D.x j e t) (fun l e a => D.hxy j l e t a) e a
theorem hxN : OperatorsCommute (R := MvPolynomial κ R) (A := D.NM) D.xN := fun i j t m => by
  induction m using NSum.induction with
  | h0 => simp
  | hof e a => simp [D.hx i j e t a]
  | hadd a b ha hb => simp only [map_add, ha, hb]
abbrev Tot : Type := GrSum D.hxN
abbrev grading : ℤ → Submodule (MvPolynomial κ R) D.Tot := GrSum.grading D.hxN
def of (e : ℕ) (t : ℤ) : W e t →+ D.Tot :=
  (GrSum.of D.hxN t).toAddMonoidHom.comp (NSum.of (D.hyN t) e).toAddMonoidHom
def comp (e : ℕ) (t : ℤ) : D.Tot →+ W e t :=
  (NSum.component (D.hyN t) e).toAddMonoidHom.comp
    ((GrSum.component D.hxN t).toAddMonoidHom)
@[simp]
theorem comp_of (e : ℕ) (t : ℤ) (a : W e t) : D.comp e t (D.of e t a) = a := by
  simp [comp, of]
theorem induction {C : D.Tot → Prop} (h0 : C 0) (hof : ∀ e t a, C (D.of e t a))
    (hadd : ∀ a b, C a → C b → C (a + b)) (m : D.Tot) : C m := by
  have key (t : ℤ) (n : D.NM t) : C (GrSum.of D.hxN t n) := by
    induction n using NSum.induction with
    | h0 => rw [map_zero]; exact h0
    | hof e a => exact hof e t a
    | hadd a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  exact DirectSum.induction_on (β := D.NM) (motive := C) m h0 (fun t n => key t n) hadd
def map (φ : ∀ e t, W e t →ₗ[R] W' e t)
    (hx : ∀ j e t a, φ e (t + 1) (D.x j e t a) = D'.x j e t (φ e t a))
    (hy : ∀ l e t a, φ (e + 1) t (D.y l e t a) = D'.y l e t (φ e t a)) :
    D.Tot →ₗ[MvPolynomial ι (MvPolynomial κ R)] D'.Tot :=
  GrSum.map D.hxN D'.hxN (fun t => NSum.map _ _ (fun e => φ e t) fun l e a => hy l e t a)
    fun j t m => by
      induction m using NSum.induction with
      | h0 => simp
      | hof e a => simp [hx]
      | hadd a b ha hb => simp only [map_add, ha, hb]
end BiOps
example : BiOps (R := ℤ) (fun _ _ => ℤ) Unit Unit where
  x _ _ _ := 2 • LinearMap.id
  y _ _ _ := 3 • LinearMap.id
  hx _ _ _ _ _ := rfl
  hy _ _ _ _ _ := rfl
  hxy _ _ _ _ a := by simp; ring
end Bi
end GlobalTheory.CompanionTheory.FormalAlg.Lift



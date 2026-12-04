-- Prove2me | Definitions.hex_42.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:34:24.495082+00:00
-- url     : https://prove2.me/theorems/42cc673a-9841-5627-b189-fcbb30a9c390
-- title:
--   Affine Cover Cohomology Finite
-- statement:
--   Definitions and structural lemmas for Affine Cover Cohomology Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverCohomologyFinite.lean

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_dc.hex_7a.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_succ
import Theorems.hex_af.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_succ_zero
import Theorems.hex_e3.hex_67.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_pr_zero_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_de.hex_a1.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_inter
import Theorems.hex_9c.hex_bd.Thm_GroundTheory_Arith_SchemeCoh_inter_eq_iInf
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.pr_zero_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {κ : ι → Type} [∀ α, Fintype (κ α)]
  {g : ∀ α β, κ α → κ β → Γ(X, U α ⊓ U β)}
end GlobalTheory.CompanionTheory.VBGlue
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
section Transfer
variable {O : Type} [CommRing O] {Y : TopCat.{0}} {ι : Type} {P : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{0}}
  {U : ι → Opens Y}
end Transfer
section VBpart
attribute [local instance] VB.fin
variable {X : Scheme.{0}}
theorem sum_rs_eq {C W : X.Opens} (h : W ≤ C) {n : Type} [Fintype n] (A B : n → Γ(X, C))
    (hAB : ∀ v : n → Γ(X, C), ∑ k, A k * v k = ∑ k, B k * v k) (v : n → Γ(X, W)) :
    ∑ k, rs h (A k) * v k = ∑ k, rs h (B k) * v k := by
  classical
  have : A = B := funext fun j => by
    simpa [Pi.single_apply] using hAB (Pi.single j 1)
  rw [this]
variable {O : Type} [CommRing O] {str : ∀ V : X.Opens, O →+* Γ(X, V)} {ι : Type} {U : ι → X.Opens}
  {K : Cos.{w} O} (V : VB str U K)
theorem exists_e (n : ℕ) (a : Fin (n + 1)) (i : Fin (n + 1) → ι) (v : V.κ (i a) → Γ(X, capO U i)) :
    ∃ x, V.e n a x i = v := by
  classical
  refine ⟨(V.e n a).symm (Pi.single i v), ?_⟩
  rw [AddEquiv.apply_symm_apply, Pi.single_eq_same]
theorem coc3 (i : Fin 3 → ι) (W : X.Opens) (hW : W ≤ capO U i) (h₁ : W ≤ U (i 0) ⊓ U (i 1))
    (h₂ : W ≤ U (i 1) ⊓ U (i 2)) (h₃ : W ≤ U (i 0) ⊓ U (i 2)) (v : V.κ (i 2) → Γ(X, W)) (k : V.κ (i 0)) :
    ∑ k', rs h₁ (V.g (i 0) (i 1) k k') * ∑ k'', rs h₂ (V.g (i 1) (i 2) k' k'') * v k'' =
      ∑ k'', rs h₃ (V.g (i 0) (i 2) k k'') * v k'' := by
  have a01 := le_inf (capO_le U i 0) (capO_le U i 1)
  have a12 := le_inf (capO_le U i 1) (capO_le U i 2)
  have a02 := le_inf (capO_le U i 0) (capO_le U i 2)
  have key := sum_rs_eq hW
    (fun k'' => ∑ k', rs a01 (V.g (i 0) (i 1) k k') * rs a12 (V.g (i 1) (i 2) k' k''))
    (fun k'' => rs a02 (V.g (i 0) (i 2) k k'')) (fun w => by
      obtain ⟨x, rfl⟩ := exists_e V 2 2 i w
      rw [← V.e_chg 2 0 2 x i k, V.e_chg 2 0 1 x i k]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [V.e_chg 2 1 2 x i k', Finset.mul_sum]
      exact Finset.sum_congr rfl fun k'' _ => mul_assoc _ _ _) v
  simp only [map_sum, map_mul, rs_trans, Finset.sum_mul] at key
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun k'' _ => Finset.sum_congr rfl fun k' _ => (mul_assoc _ _ _).symm) key
theorem coc_of_VB : Coc V.g := by
  classical
  constructor
  · intro α W h v k
    have hW : W ≤ capO U (fun _ : Fin 1 => α) := le_iInf fun _ => h.trans inf_le_left
    have key := sum_rs_eq hW
      (fun k' => rs (le_inf (capO_le U (fun _ : Fin 1 => α) 0) (capO_le U (fun _ : Fin 1 => α) 0)) (V.g α α k k'))
      (fun k' => if k = k' then 1 else 0) (fun w => by
        obtain ⟨x, rfl⟩ := exists_e V 0 0 (fun _ : Fin 1 => α) w
        have := V.e_chg 0 0 0 x (fun _ : Fin 1 => α) k
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        exact this.symm) v
    have e2 : ∀ k', rs hW (if k = k' then (1 : Γ(X, capO U (fun _ : Fin 1 => α))) else 0) =
        if k = k' then 1 else 0 := fun k' => by split_ifs <;> simp
    simp only [rs_trans, e2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at key
    exact key
  · intro α β γ W h₁ h₂ h₃ v k
    refine coc3 V ![α, β, γ] W (le_iInf fun a => ?_) h₁ h₂ h₃ v k
    fin_cases a
    exacts [h₁.trans inf_le_left, h₁.trans inf_le_right, h₂.trans inf_le_right]
end VBpart
end GlobalTheory.CompanionTheory.VBGlue
namespace GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
theorem inter_le_capO {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens) {n : ℕ} (i : Fin n → ι) :
    inter (X := X.toTopCat) U i ≤ capO U i := (inter_eq_iInf U i).le
theorem capO_le_inter {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens) {n : ℕ} (i : Fin n → ι) :
    capO U i ≤ inter (X := X.toTopCat) U i := (inter_eq_iInf U i).ge
theorem secRes_secRes {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {κ : ι → Type} [∀ α, Fintype (κ α)]
    (g : ∀ α β, κ α → κ β → Γ(X, U α ⊓ U β)) {A B C : X.Opens} (h : B ≤ A) (h' : C ≤ B) (h'' : C ≤ A)
    (s : secGroup g A) : secRes g h' (secRes g h s) = secRes g h'' s :=
  Subtype.ext <| funext fun α => funext fun k => rs_rs _ _ _ _
theorem secRes_self {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {κ : ι → Type} [∀ α, Fintype (κ α)]
    (g : ∀ α β, κ α → κ β → Γ(X, U α ⊓ U β)) {A : X.Opens} (h : A ≤ A) (s : secGroup g A) :
    secRes g h s = s :=
  Subtype.ext <| funext fun α => funext fun k => rs_self _ _
section Bridge
attribute [local instance] VB.fin
variable {X : Scheme.{0}} {O : Type} [CommRing O] {str : ∀ V : X.Opens, O →+* Γ(X, V)} {ι : Type}
  {U : ι → X.Opens} {K : Cos.{w} O} (V : VB str U K)
def toSec (n : ℕ) : K.X n ≃+ ∀ i : Fin (n + 1) → ι, secGroup V.g (capO U i) :=
  (V.e n 0).trans (AddEquiv.piCongrRight fun i =>
    (coordEquiv (coc_of_VB V) (i 0) (capO_le U i 0)).symm.toAddEquiv)
def toCochain (n : ℕ) : K.X n ≃+ Cochain (modulesAb (toMod V.g)).obj U n where
  toFun x i := secRes V.g (inter_le_capO U i) (toSec V n x i)
  invFun y := (toSec V n).symm fun i => secRes V.g (capO_le_inter U i) (y i)
  left_inv x := by
    refine (AddEquiv.symm_apply_eq _).2 (funext fun i => ?_)
    exact (secRes_secRes V.g (inter_le_capO U i) (capO_le_inter U i) le_rfl _).trans (secRes_self V.g le_rfl _)
  right_inv y := funext fun i => by
    have h := congrFun ((toSec V n).apply_symm_apply (fun i => secRes V.g (capO_le_inter U i) (y i))) i
    exact (congrArg (secRes V.g (inter_le_capO U i)) h).trans
      ((secRes_secRes V.g (capO_le_inter U i) (inter_le_capO U i) le_rfl _).trans (secRes_self V.g le_rfl _))
  map_add' a b := funext fun i => by
    rw [map_add]
    exact map_add (secRes V.g (inter_le_capO U i)) _ _
end Bridge
end GlobalTheory.CompanionTheory.VBGlue



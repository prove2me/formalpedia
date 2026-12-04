-- Prove2me | Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
-- name    : GroundTheory_PAdicHodge_FieldOfNormsDef
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:39:37.071152+00:00
-- url     : https://prove2.me/theorems/1e27deda-4f69-5acb-a4dc-94012a0e3979
-- title:
--   Field Of Norms Def
-- statement:
--   Definitions and structural lemmas for Field Of Norms Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_39.hex_e8.Thm_GroundTheory_PAdicHodge_NormTower_N_mem
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_45.hex_2b.Thm_GroundTheory_PAdicHodge_upperField_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
section Def
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
variable (K Ω L) in

abbrev FinSub : Type _ := {E : IntermediateField K Ω // E ≤ L ∧ FiniteDimensional K E}
abbrev inclAlgebra {E E' : IntermediateField K Ω} (h : E ≤ E') : Algebra E E' :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra
open Classical in

def relNorm {E E' : IntermediateField K Ω} (h : E ≤ E') (y : Ω) : Ω :=
  if hy : y ∈ E' then ((@Algebra.norm E E' _ _ (inclAlgebra h) ⟨y, hy⟩ : E) : Ω) else 0
variable (K Ω L) in

def FieldOfNorms : Type _ :=
  {x : FinSub K Ω L → Ω //
    (∀ E, x E ∈ E.1) ∧ ∀ E E' : FinSub K Ω L, ∀ h : E.1 ≤ E'.1, relNorm h (x E') = x E}
theorem relNorm_of_mem {E E' : IntermediateField K Ω} (h : E ≤ E') {y : Ω} (hy : y ∈ E') :
    relNorm h y = ((@Algebra.norm E E' _ _ (inclAlgebra h) ⟨y, hy⟩ : E) : Ω) := by
  rw [relNorm, dif_pos hy]
theorem relNorm_mem {E E' : IntermediateField K Ω} (h : E ≤ E') (y : Ω) : relNorm h y ∈ E := by
  unfold relNorm
  split_ifs
  · exact SetLike.coe_mem _
  · exact zero_mem _
theorem isScalarTower_inclAlgebra {E E' E'' : IntermediateField K Ω} (h : E ≤ E') (h' : E' ≤ E'') :
    @IsScalarTower E E' E'' (inclAlgebra h).toSMul (inclAlgebra h').toSMul
      (inclAlgebra (h.trans h')).toSMul := by
  letI := inclAlgebra h
  letI := inclAlgebra h'
  letI := inclAlgebra (h.trans h')
  exact IsScalarTower.of_algebraMap_eq fun x ↦ rfl
theorem relNorm_trans {E E' E'' : IntermediateField K Ω} (h : E ≤ E') (h' : E' ≤ E'') {y : Ω}
    (hy : y ∈ E'') : relNorm (h.trans h') y = relNorm h (relNorm h' y) := by
  letI := inclAlgebra h
  letI := inclAlgebra h'
  letI := inclAlgebra (h.trans h')
  haveI := isScalarTower_inclAlgebra h h'
  rw [relNorm_of_mem _ hy, relNorm_of_mem h' hy, relNorm_of_mem h (SetLike.coe_mem _)]
  congr 1
  rw [Subtype.coe_eta]
  exact Algebra.norm_norm.symm
theorem relNorm_self {E : IntermediateField K Ω} (h : E ≤ E) {y : Ω} (hy : y ∈ E) :
    relNorm h y = y := by
  rw [relNorm_of_mem _ hy]
  have hA : inclAlgebra h = Algebra.id E := Algebra.algebra_ext _ _ fun _ ↦ rfl
  have key : @Algebra.norm E E _ _ (inclAlgebra h) = @Algebra.norm E E _ _ (Algebra.id E) := by
    rw [hA]
  rw [key, Algebra.norm_self]
  rfl
end Def
section Tower
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] {p : ℕ}
namespace NormTower
variable (t : NormTower K Ω p) (L : IntermediateField K Ω)
theorem E_mono {m n : ℕ} (h : m ≤ n) : t.E m ≤ t.E n := t.mono h
structure IsTowerFor : Prop where
  le : ∀ n, t.E n ≤ L
  exists_mem : ∀ x ∈ L, ∃ n, x ∈ t.E n
  relNorm_eq : ∀ n, ∀ y ∈ t.E (n + 1), relNorm (t.E_mono (Nat.le_succ n)) y = t.N n y
variable {t L}
def IsTowerFor.finSub (ht : t.IsTowerFor L) (n : ℕ) : FinSub K Ω L :=
  ⟨t.E n, ht.le n, t.finiteDimensional n⟩
@[simp] theorem IsTowerFor.finSub_val (ht : t.IsTowerFor L) (n : ℕ) : (ht.finSub n).1 = t.E n := rfl
theorem IsTowerFor.exists_le (ht : t.IsTowerFor L) (E : FinSub K Ω L) : ∃ n, E.1 ≤ t.E n := by
  haveI := E.2.2
  let b := Module.finBasis K E.1
  have : ∀ i, ∃ n, (b i : Ω) ∈ t.E n := fun i ↦ ht.exists_mem _ (E.2.1 (b i).2)
  choose N hN using this
  refine ⟨Finset.univ.sup N, fun x hx ↦ ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z : E.1, (z : Ω) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← b.sum_repr z, IntermediateField.coe_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [IntermediateField.coe_smul]
  exact (t.E _).smul_mem (t.E_mono (Finset.le_sup (Finset.mem_univ i)) (hN i))
theorem IsTowerFor.relNorm_eq_Nto (ht : t.IsTowerFor L) (n m : ℕ) {y : Ω} (hy : y ∈ t.E (n + m)) :
    relNorm (t.E_mono (Nat.le_add_right n m)) y = t.Nto n m y := by
  induction m generalizing y with
  | zero => exact relNorm_self _ hy
  | succ m ih =>
    have hle : t.E (n + m) ≤ t.E (n + m + 1) := t.E_mono (Nat.le_succ _)
    rw [show t.E_mono (Nat.le_add_right n (m + 1)) = (t.E_mono (Nat.le_add_right n m)).trans hle
      from rfl, relNorm_trans (t.E_mono (Nat.le_add_right n m)) hle hy, ht.relNorm_eq (n + m) y hy,
      ih (t.N_mem _ hy), Nto_succ]
def IsTowerFor.toFam (ht : t.IsTowerFor L) (x : FieldOfNorms K Ω L) : t.Fam :=
  ⟨fun n ↦ x.1 (ht.finSub n), fun n ↦
    ⟨x.2.1 (ht.finSub n), by
      rw [← ht.relNorm_eq n _ (x.2.1 (ht.finSub (n + 1)))]
      exact x.2.2 (ht.finSub n) (ht.finSub (n + 1)) (t.E_mono (Nat.le_succ n))⟩⟩
theorem IsTowerFor.toFam_val (ht : t.IsTowerFor L) (x : FieldOfNorms K Ω L) (n : ℕ) :
    (ht.toFam x).1 n = x.1 (ht.finSub n) := rfl
theorem IsTowerFor.relNorm_indep (ht : t.IsTowerFor L) (z : t.Fam) {E : IntermediateField K Ω}
    {m n : ℕ} (hm : E ≤ t.E m) (hn : E ≤ t.E n) :
    relNorm hm (z.1 m) = relNorm hn (z.1 n) := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this hn hm (le_of_not_ge hmn)).symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [show hn = hm.trans (t.E_mono (Nat.le_add_right m j)) from rfl,
    relNorm_trans hm (t.E_mono (Nat.le_add_right m j)) (z.2 (m + j)).1,
    ht.relNorm_eq_Nto m j (z.2 (m + j)).1, z.2.Nto_eq]
open Classical in

def IsTowerFor.ofFamFun (ht : t.IsTowerFor L) (z : t.Fam) (E : FinSub K Ω L) : Ω :=
  relNorm (Nat.find_spec (ht.exists_le E)) (z.1 (Nat.find (ht.exists_le E)))
theorem IsTowerFor.ofFamFun_eq (ht : t.IsTowerFor L) (z : t.Fam) (E : FinSub K Ω L) {n : ℕ}
    (hn : E.1 ≤ t.E n) : ht.ofFamFun z E = relNorm hn (z.1 n) := by
  classical
  exact ht.relNorm_indep z _ hn
def IsTowerFor.ofFam (ht : t.IsTowerFor L) (z : t.Fam) : FieldOfNorms K Ω L :=
  ⟨ht.ofFamFun z, fun E ↦ by
    obtain ⟨n, hn⟩ := ht.exists_le E
    rw [ht.ofFamFun_eq z E hn]; exact relNorm_mem _ _, fun E E' h ↦ by
    obtain ⟨n, hn⟩ := ht.exists_le E'
    rw [ht.ofFamFun_eq z E' hn, ht.ofFamFun_eq z E (h.trans hn), relNorm_trans h hn (z.2 n).1]⟩
theorem IsTowerFor.ofFam_val (ht : t.IsTowerFor L) (z : t.Fam) (E : FinSub K Ω L) {n : ℕ}
    (hn : E.1 ≤ t.E n) : (ht.ofFam z).1 E = relNorm hn (z.1 n) :=
  ht.ofFamFun_eq z E hn
variable (t L) in

def IsTowerFor.equiv (ht : t.IsTowerFor L) : FieldOfNorms K Ω L ≃ t.Fam where
  toFun := ht.toFam
  invFun := ht.ofFam
  left_inv x := by
    refine Subtype.ext (funext fun E ↦ ?_)
    obtain ⟨n, hn⟩ := ht.exists_le E
    rw [ht.ofFam_val _ E hn, ht.toFam_val]
    exact x.2.2 E (ht.finSub n) hn
  right_inv z := by
    refine Subtype.ext (funext fun n ↦ ?_)
    rw [ht.toFam_val, ht.ofFam_val z _ (t.E_mono (Nat.le_succ n))]
    exact (ht.relNorm_eq n _ (z.2 (n + 1)).1).trans (z.2 n).2
end NormTower
end Tower
section GaloisNorm
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
end GaloisNorm
section APF
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
namespace APFData
variable (d : APFData L)
theorem F_le (n : ℕ) : (d.F n : IntermediateField K Ω) ≤ d.F (n + 1) :=
  upperField_mono (d.u_mono (Nat.le_succ n))
end APFData
end APF
end GroundTheory.PAdicHodge



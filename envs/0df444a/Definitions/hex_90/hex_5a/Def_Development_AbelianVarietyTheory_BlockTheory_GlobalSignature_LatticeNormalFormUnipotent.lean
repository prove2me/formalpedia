-- Prove2me | Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
-- name    : Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:04:08.372159+00:00
-- url     : https://prove2.me/theorems/905af30c-ac84-52be-b9ec-6d7b7b2960cf
-- title:
--   Lattice Normal Form Unipotent
-- statement:
--   Definitions and structural lemmas for Lattice Normal Form Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/LatticeNormalFormUnipotent.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect
section Abstract
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {c : ℕ}
def IsFrame (X : Submodule F Y) (a : Fin c → Y) : Prop :=
  LinearIndependent F a ∧ IsCompl X (Submodule.span F (Set.range a))
def flag (X : Submodule F Y) (a : Fin c → Y) (i : Fin c) : Submodule F Y :=
  X ⊔ Submodule.span F (a '' {l | l < i})
def IsUnip (X : Submodule F Y) (a : Fin c → Y) (n : Y ≃ₗ[F] Y) : Prop :=
  (∀ x ∈ X, n x = x) ∧ (∀ i : Fin c, i.1 = 0 → n (a i) = a i) ∧ ∀ i : Fin c, n (a i) - a i ∈ flag X a i
def IsExtOf (X : Submodule F Y) (a : Fin c → Y) (γ : X ≃ₗ[F] X) (g : Y ≃ₗ[F] Y) : Prop :=
  (∀ x : X, g x = (γ x : Y)) ∧ ∀ i, g (a i) = a i
def IsSemidirect (X : Submodule F Y) (a : Fin c → Y) (r : Y ≃ₗ[F] Y) : Prop :=
  ∃ (γ : X ≃ₗ[F] X) (g n : Y ≃ₗ[F] Y), IsExtOf X a γ g ∧ IsUnip X a n ∧ r = g * n
variable {O : Type} [CommRing O] [Algebra O F] [Module O Y] [IsScalarTower O F Y]
def moveBy (r : Y ≃ₗ[F] Y) (Λ : Submodule O Y) : Submodule O Y :=
  Λ.map (r.toLinearMap.restrictScalars O)
def normalForm (F : Type) [Field F] [Module F Y] [Algebra O F] (q : O) (M : Submodule O Y) (a : Fin c → Y)
    (e : Fin c → ℤ) (z : Y) : Submodule O Y :=
  M ⊔ ⨆ i : Fin c, Submodule.span O {(algebraMap O F q) ^ (e i) • (a i + if i.1 = 0 then z else 0)}
def inY (X : Submodule F Y) (L : Submodule O X) : Submodule O Y :=
  L.map (X.subtype.restrictScalars O)
end Abstract
def LatticeNormalForm : Prop :=
  ∀ (O F Y : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y]
    (q : O), Irreducible q →
    ∀ (c : ℕ) (X : Submodule F Y) (a : Fin c → Y), IsFrame X a →
    ∀ (L : Submodule O X), Submodule.IsLattice F L →
    ∀ (Λ : Submodule O Y), Submodule.IsLattice F Λ →
      ∃ (r : Y ≃ₗ[F] Y) (e : Fin c → ℤ) (z : Y), IsSemidirect X a r ∧ z ∈ X ∧
        moveBy r Λ = normalForm F q (inY X L) a e z
def LatticeNormalFormUnip : Prop :=
  ∀ (O F Y : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y]
    (q : O), Irreducible q →
    ∀ (c : ℕ) (X : Submodule F Y) (a : Fin c → Y), IsFrame X a →
    ∀ (Λ : Submodule O Y), Submodule.IsLattice F Λ →
      ∃ (n : Y ≃ₗ[F] Y) (e : Fin c → ℤ) (z : Y), IsUnip X a n ∧ z ∈ X ∧
        moveBy n Λ = normalForm F q (Λ ⊓ X.restrictScalars O) a e z
open Formalism.L2.Col in

def LatticeNormalFormCoord : Prop :=
  ∀ (O F : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    (q : O), Irreducible q →
    ∀ (n c : ℕ) (L : Submodule O (Fin n → F)), Submodule.IsLattice F L →
    ∀ (Λ : Submodule O (Fin (n + c) → F)), Submodule.IsLattice F Λ →
      ∃ r ∈ Loc.R1 F n c, ∃ (e : Fin c → ℤ) (z : Fin n → F),
        moveBy r Λ = normalForm F q (L.map ((Loc.inX F n c).restrictScalars O))
          (fun i : Fin c => Loc.eN F (n + c) (n + i.1)) e (Loc.inX F n c z)
section Basic₂
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {c : ℕ}
example {O : Type} [CommRing O] [Algebra O F] [Module O Y] (q : O) (M : Submodule O Y) (a : Fin (c + 1) → Y)
    (e : Fin (c + 1) → ℤ) (z : Y) : (algebraMap O F q) ^ (e 0) • (a 0 + z) ∈ normalForm F q M a e z := by
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem 0 (Submodule.subset_span ?_))
  simp
example : IsFrame (F := ℚ) (LinearMap.range (LinearMap.inl ℚ ℚ ℚ)) (fun _ : Fin 1 => ((0, 1) : ℚ × ℚ)) := by
  refine ⟨by simp [linearIndependent_unique_iff], ?_⟩
  have h : Submodule.span ℚ (Set.range (fun _ : Fin 1 => ((0, 1) : ℚ × ℚ))) = LinearMap.range (LinearMap.inr ℚ ℚ ℚ) := by
    ext x
    simp only [Set.range_const, Submodule.mem_span_singleton, LinearMap.mem_range, LinearMap.coe_inr]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, by simp⟩
  rw [h]
  exact LinearMap.isCompl_range_inl_inr
end Basic₂
end GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect



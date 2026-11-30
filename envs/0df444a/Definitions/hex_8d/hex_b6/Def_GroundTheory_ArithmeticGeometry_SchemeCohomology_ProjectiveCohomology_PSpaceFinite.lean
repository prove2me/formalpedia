-- Prove2me | Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:31.055642+00:00
-- url     : https://prove2.me/theorems/8db680b1-8265-5eba-b948-d7e4be4af801
-- title:
--   PSpace Finite
-- statement:
--   Definitions and structural lemmas for PSpace Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/PSpaceFinite.lean

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_64.hex_9e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_f8.hex_5f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Ordered
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_55.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_stdOpen
import Theorems.hex_70.hex_d5.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isAffineOpen_inter
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_a1.hex_63.Thm_GroundTheory_Arith_SchemeCoh_goodAcyclic_twist
import Theorems.hex_eb.hex_30.Thm_GroundTheory_Arith_SchemeCoh_inter_le
import Theorems.hex_f9.hex_9f.Thm_GroundTheory_Arith_SchemeCoh_isCoverSystem_affineUnder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
section General
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
def projValue {U : (Proj 𝒜).Opens} (s : Γ(Proj 𝒜, U)) (x : Proj 𝒜) (hx : x ∈ U) :
    ProjTwist.Loc 𝒜 x :=
  ((show (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj (op U) from s).1 ⟨x, hx⟩).val
end General
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
attribute [local instance] algebraOfOver
def smulLDeg (a : A) {s : Set (Fin (n + 1))} {k : ℤ} (ℓ : LDeg A s k) : LDeg A s k :=
  ⟨a • ℓ.1, fun m hm => ℓ.2 m fun h => hm (by rw [AddMonoidAlgebra.coeff_smul_apply, h, smul_zero])⟩
@[simp] lemma smulLDeg_val (a : A) {s : Set (Fin (n + 1))} {k : ℤ} (ℓ : LDeg A s k) :
    (smulLDeg a ℓ).1 = a • ℓ.1 := rfl
section Leray
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
def cechHLinearEquivTwist (k : ℤ) (p : ℕ) :
    cechH (twistAb A n k) (cover A n) p ≃ₗ[A]
      Sheaf.H.{w'} (modulesAb (twistingSheaf (grading A n) k)) p :=
  (cechHEquiv (isCoverSystem_affineUnder (fun j : Fin (n + 1) => (X j : MvPolynomial (Fin (n + 1)) A)))
    (cover A n) iSup_stdOpen (fun {_} i => ⟨isAffineOpen_inter i, i 0, inter_le _ i 0⟩) p _
    (goodAcyclic_twist _ (fun j => X_mem j) k)).toLinearEquiv fun a x => by
      rw [cechH.smul_def, H.smul_def]
      exact cechHEquiv_naturality _ (cover A n) iSup_stdOpen
        (fun {_} i => ⟨isAffineOpen_inter i, i 0, inter_le _ i 0⟩) p _ _
        (smulAbRingHom (twistingSheaf (grading A n) k) (algebraMap A Γ(projectiveSpace A n, ⊤) a)) x
end Leray
instance finite_negMon (m : ℕ) (k : ℤ) : Finite (NegMon m k) := by
  refine Finite.of_injective (β := Fin (m + 1) → Set.Icc k (-1))
    (fun e j => ⟨e.1 j, ?_, ?_⟩) fun e e' h => Subtype.ext (funext fun j => ?_)
  · have hsum := Finset.add_sum_erase Finset.univ e.1 (Finset.mem_univ j)
    have hle : ∑ i ∈ Finset.univ.erase j, e.1 i ≤ 0 :=
      Finset.sum_nonpos fun i _ => (e.2.1 i).le
    rw [e.2.2] at hsum
    omega
  · have := e.2.1 j
    omega
  · exact congrArg Subtype.val (congrFun h j)
def zeroL (k : ℤ) : cechH (twistAb A n k) (cover A n) 0 →+ Laurent A n :=
  QuotientAddGroup.lift _
    ((AddMonoidHom.mk' (fun σ : Cochain (twistAb A n k) (cover A n) 0 => lval σ fun _ => 0)
      fun σ τ => lval_add σ τ _).comp (cocycles _ _ 0).subtype) (by
    intro x hx
    rw [AddSubgroup.mem_addSubgroupOf, coboundaries_zero, AddSubgroup.mem_bot] at hx
    simp [hx])
end ProjSpace
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh



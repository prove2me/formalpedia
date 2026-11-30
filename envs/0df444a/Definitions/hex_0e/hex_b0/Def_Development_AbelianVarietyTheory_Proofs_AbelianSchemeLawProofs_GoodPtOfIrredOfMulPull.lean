-- Prove2me | Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:01:36.481868+00:00
-- url     : https://prove2.me/theorems/0eb0dca6-088e-425d-9e9e-cc76524be32a
-- title:
--   Good Pt Of Irred Of Mul Pull
-- statement:
--   Definitions and structural lemmas for Good Pt Of Irred Of Mul Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.GoodPoint
section General
variable {X Y W S₀ : Scheme.{0}} {L : LB W} {K : Type} [Fintype K]
theorem gs_zero (f : X ⟶ Y) (y : X) (U : Y.Opens) : gs f y U 0 = 0 := by
  by_cases h : f y ∈ U
  · rw [gs_eq f y U h, map_zero, map_zero]
  · exact dif_neg h
end General
section Translates
variable {Y S₀ : Scheme.{0}} {L : LB Y} {G : Type} [CommGroup G]
end Translates
section Group
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
def toBaseOver (Z : Over S) : Z ⟶ baseOver S := toUnit Z
theorem toBaseOver_unique {Z : Over S} (f g : Z ⟶ baseOver S) : f = g := toUnit_unique (X := Z) f g
def transl (x : baseOver S ⟶ A) : A ⟶ A := (toBaseOver A ≫ x) * 𝟙 A
def unitInv : A ⟶ baseOver S ⊗ A := lift (toBaseOver A) (𝟙 A)
omit [GrpObj A] in
theorem unitInv_snd : unitInv A ≫ snd (baseOver S) A = 𝟙 A := lift_snd _ _
omit [GrpObj A] in
instance : IsIso (unitInv A) :=
  ⟨snd (baseOver S) A, unitInv_snd A, CartesianMonoidalCategory.hom_ext _ _ (toBaseOver_unique _ _)
    (by rw [Category.assoc, unitInv_snd, Category.comp_id, Category.id_comp])⟩
variable [IsCommMonObj A]
end Group
section Values
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S} {Z : Scheme.{0}}
def powVal {a : ℤ} (s : LB.Sec (LPow A L a T)) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J : (Z ⟶ A.left) → L.ι) :
    Z.presheaf.stalk z :=
  sval (L := L) (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => a) s r z J
def vanishing (L : LB A.left) (k : ℤ) (B : Set (T ⟶ A)) : Submodule Γ(T.left, ⊤) (SecM A L k T) where
  carrier := {f | ∀ q ∈ B, ∀ z J, Good L z J →
    powVal (SecM.toSec A f) (ptSecT A q).left z J ∈ IsLocalRing.maximalIdeal _}
  add_mem' := fun {f g} hf hg q hq z J hJ =>
    (congrArg (· ∈ IsLocalRing.maximalIdeal _) (gs_add _ z _ (hJ.mem (fun _ : Fin 1 => (snd T A).left) _) _ _)).mpr
      (Ideal.add_mem _ (hf q hq z J hJ) (hg q hq z J hJ))
  zero_mem' := fun q _ z J _ =>
    (congrArg (· ∈ IsLocalRing.maximalIdeal _) (gs_zero _ z _)).mpr (Ideal.zero_mem _)
  smul_mem' := fun c f hf q hq z J hJ =>
    (congrArg (· ∈ IsLocalRing.maximalIdeal _) (gs_mul _ z _ (hJ.mem (fun _ : Fin 1 => (snd T A).left) _) _ _)).mpr
      (Ideal.mul_mem_left _ _ (hf q hq z J hJ))
end Values
section Field
variable {K : Type} [Field K]
variable [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ) [Etale (mulA P.A n).left]
  [Surjective (mulA P.A n).left]
end Field
end GlobalTheory.GoodPoint



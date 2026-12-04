-- Prove2me | Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:06:45.346096+00:00
-- url     : https://prove2.me/theorems/f7320c59-cbef-5a2b-a3f4-0680bce35416
-- title:
--   Is Translated Pull Of Is Trans Pull
-- statement:
--   Definitions and structural lemmas for Is Translated Pull Of Is Trans Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsTranslatedPullOfIsTransPull.lean

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_a7.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EndomorphismPullbackRigid
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PtTie GlobalTheory.IndefiniteRowSideFullHecke.EndomorphismPullbackRigid
namespace GlobalTheory.TransPullCompare
variable {X : Scheme.{0}} {A : Over X}
abbrev TwoGen (L : LB A.left) {T : Over X} (f : T ⊗ A ⟶ A) (a b : ℤ) : Type :=
  LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, f.left] ![a, -b])
def Rel {L : LB A.left} {T : Over X} {m f : T ⊗ A ⟶ A} {a b : ℤ} (α : TwoGen L m a b)
    (w : LB.Iso (PullPow L f b) (PowOver L a T)) : Prop :=
  m = f ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (j : Fin 2 → L.ι),
    r z ∈ LB.wchart L ![(snd T A).left, m.left] j →
    gm r z (LB.wchart L ![(snd T A).left, m.left] j) (α.s j) =
      gm r z ((LB.div (PowOver L a T) (PullPow L f b)).U (fun _ => j 0, fun _ => j 1)) (w.s (fun _ => j 0, fun _ => j 1))
section Basic
variable {L : LB A.left} {T : Over X} {m f : T ⊗ A ⟶ A} {a b : ℤ}
abbrev stU {Y Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) : (Y.presheaf.stalk (r z))ˣ →* (Z.presheaf.stalk z)ˣ :=
  Units.map (r.stalkMap z).hom.toMonoidHom
def tr (L : LB A.left) {W : Over X} (v : W ⟶ A) (z : W.left) (i : L.ι) (J : (W.left ⟶ A.left) → L.ι) :
    (W.left.presheaf.stalk z)ˣ := gm v.left z (L.U i ⊓ L.U (J v.left)) (L.g i (J v.left))
variable {α : TwoGen L m a b} {w : LB.Iso (PullPow L f b) (PowOver L a T)}
end Basic
section Compare
variable {L : LB A.left} {T : Over X} {m f : T ⊗ A ⟶ A} {a b : ℤ}
  {α : TwoGen L m a b} {w : LB.Iso (PullPow L f b) (PowOver L a T)}
end Compare
section Grp
variable [GrpObj A] [IsCommMonObj A]
variable {L : LB A.left} {T : Over X} {k : ℤ}
def SymVal (θ : ThetaGrp A L k T) (ν : TwoGen L (snd T A ≫ ι[A]) k k) : Prop :=
  ∀ (W : Over X) (t : W ⟶ T) (v : W ⟶ A) (z : W.left) (J), Good L z J →
    val (L := L) (φ := ![(snd T A).left, (translPt A θ.pt).left]) (ε := ![k, -k]) θ.φ (lift t v).left z J *
      val ν (lift t (v * (t ≫ θ.pt))).left z J *
      val (L := L) (φ := ![(snd T A).left, (translPt A θ.pt).left]) (ε := ![k, -k]) θ.φ
        (lift t (v * (t ≫ θ.pt))⁻¹).left z J = val ν (lift t v).left z J
end Grp
section Norm
variable [GrpObj A] [IsCommMonObj A] (L : RigLB A)
def rho (W : Over X) (z : W.left) (J : (W.left ⟶ A.left) → L.L.ι) : (W.left.presheaf.stalk z)ˣ :=
  val (L := L.L) (φ := fun _ : PUnit => eSec A) (ε := fun _ => 1) L.rig (toUnit W).left z J
def NormVal {T : Over X} {m : T ⊗ A ⟶ A} {a b : ℤ} (α : TwoGen L.L m a b) : Prop :=
  ∀ (W : Over X) (t : W ⟶ T) (z : W.left) (J), Good L.L z J →
    val α (lift t (1 : W ⟶ A)).left z J = rho L W z J ^ a * rho L W z J ^ (-b)
variable {L}
end Norm
section Main
variable [GrpObj A] [IsCommMonObj A] (L : RigLB A)
def ComesFrom {M : LB A.left} {φ : A ⟶ A} {a b : ℤ} {T : Over X}
    (w₀ : LB.Iso (PullPow M (snd (𝟙_ (Over X)) A ≫ φ) b) (PowOver M a (𝟙_ (Over X))))
    (w : LB.Iso (PullPow M (snd T A ≫ φ) b) (PowOver M a T)) : Prop :=
  ∀ (W : Over X) (t : W ⟶ T) (v : W ⟶ A) (i j : M.ι) (hi : Lands M v i) (hj : Lands M (v ≫ φ) j),
    isoVal w t v _ (lift_snd_assoc _ _ _) i j hi hj = isoVal w₀ (toUnit W) v _ (lift_snd_assoc _ _ _) i j hi hj
end Main
end GlobalTheory.TransPullCompare



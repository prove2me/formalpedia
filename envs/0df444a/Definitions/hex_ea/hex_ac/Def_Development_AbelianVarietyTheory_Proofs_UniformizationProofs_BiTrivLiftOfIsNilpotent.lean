-- Prove2me | Definitions.hex_ea.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivLiftOfIsNilpotent
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivLiftOfIsNilpotent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:22:30.545029+00:00
-- url     : https://prove2.me/theorems/eaaccec7-64dd-59b0-97fe-ff054b979bc5
-- title:
--   Bi Triv Lift Of Is Nilpotent
-- statement:
--   Definitions and structural lemmas for Bi Triv Lift Of Is Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/BiTrivLiftOfIsNilpotent.lean

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_2c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullLam
import Definitions.hex_66.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfGroupLike
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_06.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMemOfPoints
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.UU.BiLift
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X]
  {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
set_option hygiene false in
local notation "𝕋" => splitTorus (Spec (CommRingCat.of A)) X
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
def Reduces {Y : Over (Spec (CommRingCat.of A))} (x : Y ⟶ G)
    (s : LB.Gen (LB.LinComb L.L (lam (fst 𝕋 Y ≫ i) (snd 𝕋 Y ≫ x)) Oε)) : Prop :=
  ∀ (Z : Over (Spec (CommRingCat.of A))) (t : Z ⟶ 𝕋) (y : Z ⟶ Y) (a : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)),
    a ≫ pullback.fst _ _ = (lift t (y ≫ x)).left → ∀ (z : Z.left) (I), Good L.L z I →
      val s (lift t y).left z I = val s₀ a z I
def LawOne {Y : Over (Spec (CommRingCat.of A))} (x : Y ⟶ G)
    (s : LB.Gen (LB.LinComb L.L (lam (fst 𝕋 Y ≫ i) (snd 𝕋 Y ≫ x)) Oε)) : Prop :=
  ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (y : Z ⟶ Y) (z : Z.left) (I), Good L.L z I →
    val s (lift (t * t') y).left z I =
      cubV c z I (t ≫ i) (t' ≫ i) (y ≫ x) * val s (lift t y).left z I * val s (lift t' y).left z I
variable {c i s₀}
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
def opn {S : Scheme.{0}} (Z : Over S) (V : Z.left.Opens) : Over S := Over.mk (V.ι ≫ Z.hom)
def opnι {S : Scheme.{0}} (Z : Over S) (V : Z.left.Opens) : opn Z V ⟶ Z := Over.homMk V.ι rfl
instance {S : Scheme.{0}} (Z : Over S) (V : Z.left.Opens) : Mono (opnι Z V) :=
  haveI : Mono (opnι Z V).left := inferInstanceAs (Mono V.ι)
  Over.mono_of_mono_left _
end GlobalTheory.UU.BiLift
namespace GlobalTheory.UU
end GlobalTheory.UU
end



-- Prove2me | Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T07:07:15.697401+00:00
-- url     : https://prove2.me/theorems/67be655f-4c84-51d1-bba4-612a2d929673
-- title:
--   Integral Sections Correspond
-- statement:
--   Definitions and structural lemmas for Integral Sections Correspond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/IntegralSectionsCorrespond.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtIffStalks
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RigidSections
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
section General
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {Φ : X' ⟶ X} {K : Type} [Fintype K]
end General
section Fam
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} (hD : IsPullDeg (RingHom.id R) D D')
instance isIso_prA : IsIso (prA hD) := by
  have : IsIso (specOf (RingHom.id R)) := by rw [specOf_id]; infer_instance
  have : IsIso hD.e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map hD.e.hom))
  infer_instance
theorem prA_over : prA hD ≫ D.P.A.hom = D'.P.A.hom ≫ specOf (RingHom.id R) := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ _) (Over.w hD.e.hom)
def prO : D'.P.A ⟶ D.P.A := Over.homMk (prA hD) (by rw [prA_over, specOf_id]; exact Category.comp_id _)
instance isIso_prO : IsIso (prO hD) := by
  have : IsIso ((Over.forget _).map (prO hD)) := isIso_prA hD
  exact isIso_of_reflects_iso _ (Over.forget _)
variable (F : Type) [Field F] [Algebra (FractionRing R) F]
def prF : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left := (TF (R := R) F ◁ prO hD).left
instance isIso_prF : IsIso (prF hD F) := inferInstanceAs (IsIso ((Over.forget _).map (TF (R := R) F ◁ prO hD)))
def FamRel {k : ℕ} (s' : ∀ x : D'.X, LB.Sec (LB.LinComb D'.P.L (DegPre.famφ D' F x) (DegPre.famε k)))
    (s : ∀ x : D.X, LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F x) (DegPre.famε k))) : Prop :=
  ∀ x, IsSecPull hD.w (DegPre.famφ D' F x) (DegPre.famφ D F (hD.xe x)) (DegPre.famε k) (prF hD F) (s' x)
    (s (hD.xe x))
end Fam
section Level
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G G' : Over (Spec (CommRingCat.of R))}
  [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] (U : UnifPre I D A G) (U' : UnifPre I D' A' G')
  (hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre)
def Agree (e k : ℕ) (j : (thickObj R I e G').left ⟶ (thickObj R I e G).left) (σ : H0 U.LG.L k) (σ' : H0 U'.LG.L k) :
    Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G').left) (z : Z) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι)
    (jL : U.LG.L.ι) (jL' : U'.LG.L.ι), prA hD (pGl U' e (r z)) ∈ D.toPre.P.L.U jM → pGl U' e (r z) ∈ D'.toPre.P.L.U jM' →
    fGl I G e (j (r z)) ∈ U.LG.L.U jL → fGl I G' e (r z) ∈ U'.LG.L.U jL' →
    (wv U e (r ≫ j) z jM jL ^ k).val * sv U k σ (r ≫ j ≫ fGl I G e) z jL =
      ((Geo.Tor.gw hD.w (r ≫ pGl U' e) z jM jM' * wv U' e r z jM' jL') ^ k).val * sv U' k σ' (r ≫ fGl I G' e) z jL'
end Level
end GlobalTheory.RigidSections
namespace GlobalTheory
end GlobalTheory



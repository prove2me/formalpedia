-- Prove2me | Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:20:21.115309+00:00
-- url     : https://prove2.me/theorems/06e7bfe1-dcd6-45c0-881c-de45692b835d
-- title:
--   Exists Nonvanishing
-- statement:
--   Definitions and structural lemmas for Exists Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsNonvanishing.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.PushInv
open LBGerm
section Open
variable {X Y Z : Scheme.{0}}
end Open
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left)
def IsBasisOn (V : S.Opens) (θ : ∀ i, Γ(A.left, A.hom ⁻¹ᵁ V ⊓ L.U i)) : Prop :=
  ∀ (R : Type) [CommRing R] (q : Spec (CommRingCat.of R) ⟶ S), Set.range q ⊆ V →
    (∀ s : LB.Sec (LPow A L (1 : ℕ) (Over.mk q)), ∃ r : Γ(Spec (CommRingCat.of R), ⊤),
      ∀ (z : (Over.mk q ⊗ A).left) i, (snd (Over.mk q) A).left z ∈ L.U i →
        gs (𝟙 _) z _ (s.f (fun _ => i)) =
          gs (fst (Over.mk q) A).left z ⊤ r * gs (snd (Over.mk q) A).left z _ (θ i)) ∧
    ∀ r : Γ(Spec (CommRingCat.of R), ⊤),
      (∀ (z : (Over.mk q ⊗ A).left) i, (snd (Over.mk q) A).left z ∈ L.U i →
        gs (fst (Over.mk q) A).left z ⊤ r * gs (snd (Over.mk q) A).left z _ (θ i) = 0) → r = 0
variable {A L} {V : S.Opens} {θ : ∀ i, Γ(A.left, A.hom ⁻¹ᵁ V ⊓ L.U i)}
theorem fromSpec_le {W : S.Opens} (hW : IsAffineOpen W) : ⊤ ≤ hW.fromSpec ⁻¹ᵁ W := hW.fromSpec_preimage_self.ge
end GlobalTheory.PushInv



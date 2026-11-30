-- Prove2me | Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
-- name    : Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:35:08.53013+00:00
-- url     : https://prove2.me/theorems/ec46ba78-c1e9-51df-b7ab-4046f4350831
-- title:
--   Comb Comb
-- statement:
--   Definitions and structural lemmas for Comb Comb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/CombComb.lean

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
def GT (G : Over X) [GrpObj G] (x : Sp R ⟶ X) (w : Sp (DualNumber R) ⟶ G.left) : Prop :=
  w ≫ G.hom = spMap (algebraMap R (DualNumber R)) ≫ x ∧
    spMap (TrivSqZeroExt.fstHom R R R).toRingHom ≫ w = (1 : Over.mk x ⟶ G).left
def GC (G : Over X) [GrpObj G] (x : Sp R ⟶ X) {m : ℕ} (v : Fin m → (Sp (DualNumber R) ⟶ G.left)) (cf : Fin m → R)
    (w : Sp (DualNumber R) ⟶ G.left) : Prop :=
  ∃ u : Fin m → (Over.mk (spMap (algebraMap R (DualNumber R)) ≫ x) ⟶ G),
    (∀ i, (u i).left = spMap (epsScaleR (cf i)) ≫ v i) ∧ (List.ofFn u).prod.left = w
variable {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
section Ring
open GlobalTheory.Reg.VecEig GlobalTheory.GrpTangent
variable {A : Over (Sp R)} [GrpObj A] [IsCommMonObj A]
end Ring
section Coord
variable [IsCommMonObj G] {x : Sp R ⟶ X} {n : ℕ} {V : Fin n → (Sp (DualNumber R) ⟶ G.left)}
def IsBas (G : Over X) [GrpObj G] (x : Sp R ⟶ X) {n : ℕ} (V : Fin n → (Sp (DualNumber R) ⟶ G.left)) : Prop :=
  ∃ (A : Over (Sp R)) (_ : GrpObj A) (_ : IsCommMonObj A) (φ : A.left ⟶ G.left) (_ : IsGrpPullback A G x φ)
    (v : Fin n → (epsR R ⟶ A)), (∀ j, (v j).left ≫ φ = V j) ∧ IsLieBasis v
omit [IsCommMonObj G]
end Coord
end ModelDimension.Near



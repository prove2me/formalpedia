-- Prove2me | Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:33:08.131133+00:00
-- url     : https://prove2.me/theorems/ad00acf1-679c-4a04-9ba1-5c9f2c60c5e9
-- title:
--   Exists Thick Iso Of Is Pull Deg
-- statement:
--   Definitions and structural lemmas for Exists Thick Iso Of Is Pull Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsThickIsoOfIsPullDeg.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
abbrev abMap : D'.P.A.left ⟶ D.P.A.left := hD.e.hom.left ≫ pullback.fst D.P.A.hom (specOf (RingHom.id R))
omit [IsDomain R] in
theorem specOf_id : specOf (RingHom.id R) = 𝟙 _ := by
  rw [specOf, CommRingCat.ofHom_id, Spec.map_id]
def abHom : D'.P.A ⟶ D.P.A :=
  Over.homMk (abMap hD) ((pull_grp hD).1.w.trans ((congrArg (_ ≫ ·) specOf_id).trans (Category.comp_id _)))
theorem abHom_left : (abHom hD).left = abMap hD := rfl
instance isIso_abMap : IsIso (abMap hD) := by
  have : IsIso (specOf (RingHom.id R)) := by rw [specOf_id]; infer_instance
  have : IsIso hD.e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map hD.e.hom))
  infer_instance
instance isIso_abHom : IsIso (abHom hD) := by
  have : IsIso ((Over.forget _).map (abHom hD)) := isIso_abMap hD
  exact isIso_of_reflects_iso _ (Over.forget _)
def lam {T : Over (Spec (CommRingCat.of R))} (z : T.left) (J : (T.left ⟶ D.P.A.left) → D.P.L.ι)
    (J' : (T.left ⟶ D'.P.A.left) → D'.P.L.ι) (a c : T ⟶ D'.P.A) : (T.left.presheaf.stalk z)ˣ :=
  (om hD.w z J J' (a * c).left)⁻¹ * om hD.w z J J' c.left * om hD.w z J J' a.left *
    (om hD.w z J J' (1 : T ⟶ D'.P.A).left)⁻¹
section Level
variable {e : ℕ} {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I D' e G')
def Rel {W : Scheme.{0}} (x' : W ⟶ (thickObj R I e G').left) (x : W ⟶ (thickObj R I e G).left) : Prop :=
  (x' ≫ g'.pG.left) ≫ abMap hD = x ≫ g.pG.left ∧ ∀ (χ : D'.X) (w : W) J J', Good D.P.L w J → Good D'.P.L w J' →
    val (g.t (hD.xe χ)) x w J =
      (∏ k, om hD.w w J J' (x' ≫ D'.Oφ g'.pG χ k) ^ Oinvε k) * val (g'.t χ) x' w J'
variable {hD g g'}
theorem Rel.im {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} {x' : T ⟶ thickObj R I e G'}
    {x : T ⟶ thickObj R I e G} (h : Rel hD g g' x'.left x.left) : im g' x' ≫ abHom hD = im g x := by
  ext
  have := h.1
  simp only [Category.assoc] at this
  simpa [im, abHom_left] using this
variable (hD g g')
variable {hD g g'}
end Level
end GlobalTheory.ThickIso
namespace GlobalTheory
open NumberField ThickIso TorusCoordPull
end GlobalTheory



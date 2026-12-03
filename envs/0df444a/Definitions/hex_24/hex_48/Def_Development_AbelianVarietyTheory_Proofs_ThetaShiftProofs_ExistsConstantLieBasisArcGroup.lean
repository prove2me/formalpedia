-- Prove2me | Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:14:51.179946+00:00
-- url     : https://prove2.me/theorems/24489e5c-7953-50f0-8675-9946240cbb3f
-- title:
--   Exists Constant Lie Basis Arc Group
-- statement:
--   Definitions and structural lemmas for Exists Constant Lie Basis Arc Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsConstantLieBasisArcGroup.lean

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConstLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
section Points
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' : Over (Sp R)}
end Points
section Transport
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel GlobalTheory.ConstFam
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {f : R₀ →+* R} {φ : D.P.A.left ⟶ D₀.P.A.left}
def Tr (w : LB.Iso D.P.L (D₀.P.L.pull φ)) (e : D₀.X → D.X) {T : Over (Sp R)} {T₀ : Over (Sp R₀)}
    (h : T.left ⟶ T₀.left) (g : GtPt D T) (g₀ : GtPt D₀ T₀) : Prop :=
  ∀ x, (∀ k, DegPre.gtφT D T g.b (e x) k ≫ φ = h ≫ DegPre.gtφT D₀ T₀ g₀.b x k) ∧
    ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J', Good D₀.P.L z J → Good D.P.L z J' →
      val (g₀.s x) (r ≫ h) z J =
        (∏ k, wVal w z J J' (r ≫ DegPre.gtφT D T g.b (e x) k) ^ DegPre.gtε k) * val (g.s (e x)) r z J'
variable {w : LB.Iso D.P.L (D₀.P.L.pull φ)}
variable {e : D₀.X → D.X}
end Transport
section Lie
open ReciprocityTheory.ChartRestriction.G.Chart hiding spMap spMap_comp
variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
end Lie
section ThetaShiftProofs
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ArcQ GlobalTheory.FormalPoint GlobalTheory.ConstTan
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A]
  [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] {b : O →+* A} {a : ArcIn Dw l β A b}
  {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
abbrev cstE (A : Type) [CommRing A] : (epsR (PowerSeries A)).left ⟶ (epsR A).left :=
  spMap (dualMapR (PowerSeries.C (R := A)))
abbrev redE (A : Type) [CommRing A] : (epsR A).left ⟶ (epsR (PowerSeries A)).left :=
  spMap (dualMapR (PowerSeries.constantCoeff (R := A)))
variable (hG : GlobalFnsSt)
include hG
end ThetaShiftProofs
end GlobalTheory.ConstLie
namespace GlobalTheory.ConstLie
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped MonObj
end GlobalTheory.ConstLie



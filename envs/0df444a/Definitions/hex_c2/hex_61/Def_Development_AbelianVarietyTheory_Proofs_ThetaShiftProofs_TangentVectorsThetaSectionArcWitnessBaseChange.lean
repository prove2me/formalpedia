-- Prove2me | Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:13:56.061307+00:00
-- url     : https://prove2.me/theorems/c261287c-45e2-5a44-8881-cdd53fcaa925
-- title:
--   Tangent Vectors Theta Section Arc Witness Base Change
-- statement:
--   Definitions and structural lemmas for Tangent Vectors Theta Section Arc Witness Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentVectorsThetaSectionArcWitnessBaseChange.lean

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
namespace GlobalTheory.ArcBaseChange
section Square
variable {B B' B₀ B₀' : Scheme.{0}} {M : LB B} {M' : LB B'} {M₀ : LB B₀} {M₀' : LB B₀'}
  {φ : B ⟶ B₀} {φ' : B' ⟶ B₀'} {Φ : B' ⟶ B} {π : B₀' ⟶ B₀}
def Sq (w : LB.Iso M (M₀.pull φ)) (wD : LB.Iso M' (M.pull Φ)) (wp : LB.Iso M₀' (M₀.pull π))
    (w' : LB.Iso M' (M₀'.pull φ')) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ B') (z : Z) (j : M₀.ι) (i : M.ι) (i' : M₀'.ι) (k : M'.ι), φ (Φ (r z)) ∈ M₀.U j →
    Φ (r z) ∈ M.U i → φ' (r z) ∈ M₀'.U i' → r z ∈ M'.U k →
    gw w (r ≫ Φ) z j i * gw wD r z i k = gw wp (r ≫ φ') z j i' * gw w' r z i' k
variable {w : LB.Iso M (M₀.pull φ)} {wD : LB.Iso M' (M.pull Φ)} {wp : LB.Iso M₀' (M₀.pull π)}
  {w' : LB.Iso M' (M₀'.pull φ')}
end Square
section Sections
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
def SRel (w : LB.Iso L' (L.pull F)) (s : L.Sec) (s' : L'.Sec) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (j : L.ι) (k : L'.ι), F (r z) ∈ L.U j → r z ∈ L'.U k →
    gs (r ≫ F) z (L.U j) (s.f j) = (gw w r z j k).val * gs r z (L'.U k) (s'.f k)
end Sections
section Term
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : Out.DegPre R} {D' : Out.DegPre R'}
  {B₀ B₀' : Scheme.{0}} {M₀ : LB B₀} {M₀' : LB B₀'} {φ : D.P.A.left ⟶ B₀} {φ' : D'.P.A.left ⟶ B₀'}
  {Φ : D'.P.A.left ⟶ D.P.A.left} {π : B₀' ⟶ B₀} {w : LB.Iso D.P.L (M₀.pull φ)} {wD : LB.Iso D'.P.L (D.P.L.pull Φ)}
  {wp : LB.Iso M₀' (M₀.pull π)} {w' : LB.Iso D'.P.L (M₀'.pull φ')} {th : M₀.Sec} {th' : M₀'.Sec}
end Term
section Dual
variable {R R' : Type} [CommRing R] [CommRing R']
def truncMap (f : R →+* R') (n : ℕ) : PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)} ^ (n + 1) →+*
    PowerSeries R' ⧸ Ideal.span {(PowerSeries.X : PowerSeries R')} ^ (n + 1) :=
  Ideal.quotientMap _ (PowerSeries.map f) (Ideal.map_le_iff_le_comap.1 (by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, PowerSeries.map_X]))
end Dual
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {A : Type} [CommRing A] [IsDomain A] {b : O →+* A} {a : ArcIn Dw l β A b} {χ : Sp (PowerSeries A) ⟶ Y.X}
  {W : Wit Y a χ} {A' : Type} [CommRing A'] [IsDomain A'] {b' : O →+* A'} {a' : ArcIn Dw l β A' b'} {f : A →+* A'}
  {p : Out.IsPullDeg f a.D₀ a'.D₀} {W' : Wit Y a' (spMap (PowerSeries.map f) ≫ χ)}
  {hD : Out.IsPullDeg (PowerSeries.map f) W.P.D.toPre W'.P.D.toPre}
  {bc : W'.t.G ≅ (Over.pullback (Out.specOf (PowerSeries.map f))).obj W.t.G}
end GlobalTheory.ArcBaseChange



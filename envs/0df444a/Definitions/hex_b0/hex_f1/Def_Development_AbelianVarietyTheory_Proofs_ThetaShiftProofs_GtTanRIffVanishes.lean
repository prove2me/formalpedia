-- Prove2me | Definitions.hex_b0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtTanRIffVanishes
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtTanRIffVanishes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:56:52.041164+00:00
-- url     : https://prove2.me/theorems/b0f1a640-9943-5c3c-acba-059e1af7503e
-- title:
--   Gt Tan RIff Vanishes
-- statement:
--   Definitions and structural lemmas for Gt Tan RIff Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GtTanRIffVanishes.lean

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_46.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullDegOfVal
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
namespace GlobalTheory.ConstModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
  Formalism.L2.Pj.QAt
open GlobalTheory.ArcPull GlobalTheory.ArcQ
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
section Bundles
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {Φ : X' ⟶ X} {K : Type} [Fintype K]
def SecThrough (w : LB.Iso L' (L.pull Φ)) (s : LB.Sec L) (s' : LB.Sec L') : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) j k, Φ (r z) ∈ L.U j → r z ∈ L'.U k →
    gs (r ≫ Φ) z _ (s.f j) = (Geo.Tor.gw w r z j k).val * gs r z _ (s'.f k)
end Bundles
section Points
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T T' T'' : Over (Sp R)}
def Vanishes (k : T' ⟶ T) (g : GtPt D T) : Prop :=
  k ≫ g.b = 1 ∧ ∀ χ (Z : Scheme.{0}) (r : Z ⟶ T'.left) (z : Z) J, Good D.P.L z J → val (g.s χ) (r ≫ k.left) z J = 1
theorem Vanishes.comp {k : T' ⟶ T} {g : GtPt D T} (h : Vanishes k g) (k' : T'' ⟶ T') : Vanishes (k' ≫ k) g :=
  ⟨by rw [Category.assoc, h.1, MonObj.comp_one], fun χ Z r z J hJ => by
    rw [Over.comp_left, ← Category.assoc]; exact h.2 χ Z _ z J hJ⟩
def epsZero (R : Type) [CommRing R] : Over.mk (𝟙 (Sp R)) ⟶ epsR R :=
  Over.homMk (spMap (TrivSqZeroExt.fstHom R R R).toRingHom)
    ((spMap_comp _ _).symm.trans ((congrArg spMap (RingHom.ext fun _ => rfl)).trans (Spec.map_id (CommRingCat.of R))))
end Points
section Through
variable {R R' R'' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [CommRing R''] [IsDomain R'']
  {f : R →+* R'} {f' : R' →+* R''} {D : DegPre R} {D' : DegPre R'} {D'' : DegPre R''}
def Through (p : IsPullDeg f D D') {T : Over (Sp R)} {T' : Over (Sp R')} (h : T'.left ⟶ T.left) (g : GtPt D T)
    (g' : GtPt D' T') : Prop :=
  ∀ y, (∀ k, DegPre.gtφT D' T' g'.b y k ≫ proj p = h ≫ DegPre.gtφT D T g.b (p.xe y) k) ∧
    ∀ (Z : Scheme.{0}) (r : Z ⟶ T'.left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
      val (g.s (p.xe y)) (r ≫ h) z J =
        (∏ k, om p.w z J J' (r ≫ DegPre.gtφT D' T' g'.b y k) ^ DegPre.gtε k) * val (g'.s y) r z J'
structure IsComp (p : IsPullDeg f D D') (q : IsPullDeg f' D' D'') (r : IsPullDeg (f'.comp f) D D'') : Prop where
  proj_eq : proj r = proj q ≫ proj p
  xe_eq : ∀ x, r.xe x = p.xe (q.xe x)
  tri : ∀ (Y : Scheme.{0}) (x : Y ⟶ D''.P.A.left) (y : Y) j i k, proj p (proj q (x y)) ∈ D.P.L.U j →
    proj q (x y) ∈ D'.P.L.U i → x y ∈ D''.P.L.U k →
    Geo.Tor.gw r.w x y j k = Geo.Tor.gw p.w (x ≫ proj q) y j i * Geo.Tor.gw q.w x y i k
namespace IsComp
variable {p : IsPullDeg f D D'} {q : IsPullDeg f' D' D''} {r : IsPullDeg (f'.comp f) D D''} (C : IsComp p q r)
include C
end IsComp
end Through
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra c.F K₁] [Algebra c.F (ArcS Dw K₁)]
def powerSeriesCDVR (K : Type) [Field K] [CharZero K] : Formalism.L2.Pj.CDVR :=
  haveI : CharZero (PowerSeries K) := algebraRat.charZero _
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  ⟨PowerSeries K⟩
def powerSeriesConst (K : Type) [Field K] [CharZero K] : K →+* (powerSeriesCDVR K).V := PowerSeries.C (R := K)
end GlobalTheory.ConstModel



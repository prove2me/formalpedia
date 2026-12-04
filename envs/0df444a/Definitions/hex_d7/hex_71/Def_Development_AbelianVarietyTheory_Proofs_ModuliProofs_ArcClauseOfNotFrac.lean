-- Prove2me | Definitions.hex_d7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ArcClauseOfNotFrac
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ArcClauseOfNotFrac
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:53:51.333095+00:00
-- url     : https://prove2.me/theorems/d77192ab-a221-549d-84d9-d38228799acc
-- title:
--   Arc Clause Of Not Frac
-- statement:
--   Definitions and structural lemmas for Arc Clause Of Not Frac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ArcClauseOfNotFrac.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_2f.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FractionLevelCorrespondence
import Definitions.hex_74.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsoIffAt
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_69.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsShiftGen
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ArcClauseCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.TorusExt GlobalTheory.ArcInputCompare GlobalTheory.ArcDataDescent GlobalTheory.LN
open scoped CategoryTheory.Obj
section Bundles
variable {X X' T : Scheme.{0}} {K : Type} [Fintype K] {L' : LB X'} {L : LB X} {φ : X' ⟶ X}
  {w : LB.Iso L' (L.pull φ)} {a : K → (T ⟶ X')} {b : K → (T ⟶ X)} {ε : K → ℤ}
  {t' : LB.Gen (LB.LinComb L' a ε)} {t : LB.Gen (LB.LinComb L b ε)} {z : Γ(T, ⊤)ˣ}
end Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
  {R : Type} [CommRing R] [IsDomain R] {f : O' →+* R} {u : R}
section Transport
open ArcTransport
variable {a : ArcIn D l β O' b} {P : DegPre R} [Module (𝓞 E) P.X] {φ : P.P.A.left ⟶ a.D₀.P.A.left}
  {w : LB.Iso P.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.X}
  {F F' : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing O') F]
  [Field F'] [Algebra (FractionRing R) F'] [Algebra (FractionRing O') F'] (σ : F →+* F')
  (h₁ : σ.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
  (h₂ : σ.comp (algebraMap (FractionRing O') F) = algebraMap (FractionRing O') F')
variable {oP : letI := H.starRing; P.OAct (𝓞 E)} {he : eSec P.P.A ≫ φ = spMap f ≫ eSec a.D₀.P.A}
  (hW : Match a f u P oP φ he w e)
  (hF : ∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) = algebraMap (FractionRing R) F (algebraMap R _ (f x)))
end Transport
section Twist
variable (x : TateUniformizationInput.ArcInput D c β O' b) (hf : Function.Injective f) (hu : u ≠ 0) {I : Ideal R}
  (Δ : UniformTorsionIsomorphism.OData H I) (φ : Δ.D.toPre.P.A.left ⟶ x.P.P.A.left) (w : LB.Iso Δ.D.toPre.P.L (x.P.P.L.pull φ))
  (e : x.P.X ≃ₗ[𝓞 E] Δ.D.toPre.X)
@[reducible] def fracAlg (hf : Function.Injective f) : Algebra (FractionRing O') (FractionRing R) :=
  (FractionLevelCorrespondence.fracMap f hf).toAlgebra
end Twist
variable {Xo : Moduli D l} (Y : Model Xo c β)
section Level
variable {I : Ideal R} {χ : Sp R ⟶ Y.X} {t : SAB H (Sp R)} (m : SABMap t Y.t χ) (P : PELUnif I t)
def LevelAt (a : ArcIn D l β O' b) (f : O' →+* R) (u : R) {φ : P.D.toPre.P.A.left ⟶ a.D₀.P.A.left}
    (w : LB.Iso P.D.toPre.P.L (a.D₀.P.L.pull φ)) (e : a.D₀.X ≃ₗ[𝓞 E] P.D.toPre.X) (k : ℕ)
    (p₀ : QkPt a.D₀ (FractionRing O') k) (σ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G) : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] [Algebra (FractionRing O') F] (uF : F),
    (∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) = algebraMap (FractionRing R) F (algebraMap R _ (f x))) →
    uF = algebraMap (FractionRing R) F (algebraMap R _ u) →
    ∀ yF : Sp F ⟶ Xo.XF c, yF ≫ Y.j = jFK (R := R) F ≫ jK R ≫ χ →
      ∀ (q₀ : QkPt a.D₀ F k) (q : QkPt P.D.toPre F k) (x : TFK (R := R) F ⟶ P.A.A),
        QkExt (algebraMap _ F) p₀ q₀ → MatchRigid.IsTransport a w e uF q₀ q →
        x.left ≫ PelUnifCompare.genMap P ≫ m.φ = yF ≫ σ.left ≫ Y.m.φ → P.ToA F k q x
variable {Y m P}
end Level
def ArcCond (a : ArcIn D l β O' b) (π : O') (χ : Sp (PowerSeries O') ⟶ Y.X) : Prop :=
  χ ≫ Y.s = spMap (PowerSeries.C (R := O')) ≫ spMap b ∧
  (∀ x : Sp (PowerSeries O'), χ x ∈ abLocus Y.t.G ↔ PowerSeries.X ∉ x.asIdeal) ∧
  (∀ x : Sp (PowerSeries O'), PowerSeries.C π * PowerSeries.X ∉ x.asIdeal → χ x ∈ Set.range Y.j) ∧
  Y.HasArcData a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := O')) PowerSeries.X χ
def ValueCond (a : ArcIn D l β O' b) (π : O') (χ : Sp (PowerSeries O') ⟶ Y.X) : Prop :=
  ∀ (y' : Sp O' ⟶ Y.X) (ev : PowerSeries O' →+* O'), y' ≫ Y.s = spMap b →
    Set.range (jK O' ≫ y') ⊆ Set.range Y.j → Y.HasArcData a (Ideal.span {π}) (RingHom.id O') π y' →
    (∀ x, ev (PowerSeries.C x) = x) → ev PowerSeries.X = π → spMap ev ≫ χ = y'
end GlobalTheory.ArcClauseCompare



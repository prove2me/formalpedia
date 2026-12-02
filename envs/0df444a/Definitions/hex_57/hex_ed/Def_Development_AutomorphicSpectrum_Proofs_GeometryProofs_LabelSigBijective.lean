-- Prove2me | Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T12:47:03.619157+00:00
-- url     : https://prove2.me/theorems/57eda79c-6994-564a-a142-9e64e18decff
-- title:
--   Label Sig Bijective
-- statement:
--   Definitions and structural lemmas for Label Sig Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LabelSigBijective.lean

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
import Definitions.hex_cf.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsHomogeneousGrL
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_dd.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_mConeMap_form
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {SS : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y SS RM Fx}
def GoodRing (Fr : Small.GenFrame Or) (A : Subring RM.Ω) : Prop :=
  (∀ a : c.F, Or.𝔐.cst a ∈ A) ∧
  (letI := Small.cstAlg Or
    ∃ (q : TRing c.F) (φ : q.R →ₐ[c.F] RM.Ω) (yq : FrPt Xo c q.R), FrMap φ yq Fr.y₀ ∧ ∀ r, φ r ∈ A) ∧
  (∀ (ρ : RootIx Dw) (s : (k : RM.K) → RM.ι k), (∀ k, RM.y ⟨k, s k⟩ ≠ 0) →
    (∏ k, RM.y ⟨k, s k⟩ ^ RM.xdeg ρ k) * Or.e ρ ∈ A ∧ ((∏ k, RM.y ⟨k, s k⟩ ^ RM.xdeg ρ k) * Or.e ρ)⁻¹ ∈ A) ∧
  ∀ (s : CMType H ⊕ CMType H) (q : Cpt Or.𝔐.ξ),
    ∃ (b : Fin (labelRk Dw s) → Or.𝔐.Li) (T : Matrix (Fin (labelRk Dw s)) (Fin (labelRk Dw s)) RM.Ω),
      (∀ i, flagStep RM.Ω b i = flagStep RM.Ω (Or.Fl.b s) i) ∧ (Or.𝔐.V s).IsFrameAt b q ∧
      (∀ i, b i = ∑ j, T i j • Or.Fl.b s j) ∧ (∀ i j, T i j ∈ A) ∧ ∀ i, T i i ≠ 0 ∧ (T i i)⁻¹ ∈ A
open Classical in

def absT (p : ℕ) (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (e : ℕ) (x : T.Fr) : ℝ :=
  if x = 0 then 0 else (p : ℝ) ^ (-((vV T.V x : ℝ) / ((e : ℝ) * (ramOverZ la : ℝ))))
def IsIntPt (Fr : Small.GenFrame Or) (A : Subring RM.Ω) {p : ℕ} [Fact p.Prime] (ev : A →+* PadicAlgCl p)
    (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (y : IntFr Xo c T io)
    (evT : A →+* T.Fr) (zT : letI := io.toAlgebra; FrPt Xo c T.Fr) (t : Ix Dw → T.Frˣ) : Prop :=
  letI := io.toAlgebra
  letI := Small.cstAlg Or
  (p : 𝓞 c.F) ∈ la.asIdeal ∧ OverLa la T.V io e ∧ y.IsAlg ∧ (∃ τ : ℝ, Ref.IsPhiAt Xo c la T io y τ) ∧
    (∀ (a : c.F) (h : Or.𝔐.cst a ∈ A), evT ⟨_, h⟩ = io a) ∧
    (∀ x : A, ‖ev x‖ = absT p la T e (evT x)) ∧
    (∃ (q : TRing c.F) (φ : q.R →ₐ[c.F] RM.Ω) (ψ : q.R →ₐ[c.F] T.Fr) (yq : FrPt Xo c q.R),
      FrMap φ yq Fr.y₀ ∧ FrMap ψ yq zT ∧ ∀ r, ∃ h : φ r ∈ A, ψ r = evT ⟨φ r, h⟩) ∧
    FrBor t zT y.1
def tOf (p : ℕ) (la : HeightOneSpectrum (𝓞 c.F)) (T : CDVR) (e : ℕ) (t : Ix Dw → T.Frˣ) (j : Ix Dw) : ℝ :=
  (absT p la T e (t j : T.Fr))⁻¹
def ReadsZ (Fr : Small.GenFrame Or) {p : ℕ} [Fact p.Prime] (z : (Σ k, RM.ι k) → PadicAlgCl p)
    {la : HeightOneSpectrum (𝓞 c.F)} (x : (Ref.pjSys Xo c).Pt la) (t : Ix Dw → ℝ) : Prop :=
  ∀ (a : WZ E), ∀ f ∈ secZ Xo c a, ∃ v : PadicAlgCl p, Small.HasVal RM.y 0 (Fr.rd f) z v ∧
    ((Ref.pjSys Xo c).val x f = ⊤ → v = 0) ∧
    ∀ s : ℝ, (Ref.pjSys Xo c).val x f = ((ramOverZ la * s : ℝ) : EReal) →
      ‖v‖ = (p : ℝ) ^ (-s) * ∏ j, t j ^ exZ Dw a j
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd
open GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest (hasVal_unique mConeMap_form)
section HV
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] {𝕜 : Type} [Field 𝕜]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → 𝕜}
end HV
section Roots
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
def labelSig (q : Σ s, Fin (labelRk Dw s)) : Σ τ : E →+* ℂ, Fin (Dw.mult τ) :=
  ⟨Small.labelC q.1, Small.labelFin Dw q.1 q.2⟩
end Roots
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd
open GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest (hasVal_unique)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {SS : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y SS RM Fx}
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd



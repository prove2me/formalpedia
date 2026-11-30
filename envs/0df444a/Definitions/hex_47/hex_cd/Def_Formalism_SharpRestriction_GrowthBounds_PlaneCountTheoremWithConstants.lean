-- Prove2me | Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
-- name    : Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:15:33.361489+00:00
-- url     : https://prove2.me/theorems/47cd9bd6-b56b-5d00-b89b-fad198c8cda6
-- title:
--   Plane Count Theorem With Constants
-- statement:
--   Definitions and structural lemmas for Plane Count Theorem With Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCountTheoremWithConstants.lean

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
namespace Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
def ServedGIdx (X : Inst D L) (K : Consts) : Prop :=
  ∀ (u : D.what₂.Word) (p : ℕ), VV X K (aL L) (bL L) p ≠ ∅ → p ≠ (D.mem u).A.T → GIdx D.host (D.mem u).A.T p
def SvBound (X : Inst D L) (K : Consts) : Prop :=
  ∀ p, ∀ t0 ∈ VV X K (aL L) (bL L) p,
    Sv X K (aL L) (bL L) p t0 ≤ 2 * (D.R.m : ℝ) * (Nv X p t0 : ℝ) * L.sc.a / p
def FrobNe (D : D7) : Prop := ∀ p : ℕ, p.Prime → IsResidueClassZero D p → HEv D p → HNeZero D.host p
def LevelPrimesNotClassZero (D : D7) : Prop := ∀ p ∈ D.host.levelPrimes, ¬ IsResidueClassZero D p
def NuServed (X : Inst D L) (K : Consts) : Prop :=
  ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl), VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅ →
    D.what₂.places.resChar w ≠ (D.mem u).A.T →
    DV.LocLe (D.plEq w) ⌊DV.ur D w (tauP X K (aL L) (bL L) (D.what₂.places.resChar w))⌋₊ (L.NuLat u) (DV.MramL D u)
section Descent
open IsDedekindDomain
variable {A K : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {ι : Type} [Fintype ι] (b : Module.Basis ι K V)
  {O Kf Fn : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup Fn] [Module Kf Fn] [Module O Fn]
  [IsScalarTower O Kf Fn] (φ : K →+* Kf) (cmp : V →+ Fn)
abbrev locW : Subalgebra A K := Localization.subalgebra.ofField K _ w.asIdeal.primeCompl_le_nonZeroDivisors
end Descent
def LenServed (X : Inst D L) (Y : LatInst D) (K : Consts) : Prop :=
  ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅ →
    ∃ l : ℕ, Module.length (D.gat u w hg).O
        (↥((D.gat u w hg).M ⊓ Y.Vram u w hg) ⧸
          (NP X Y K u w hg).comap ((D.gat u w hg).M ⊓ Y.Vram u w hg).subtype) = l ∧
      (l : ℝ) = (L.lenMN u w : ℝ) * vUnit (D.gat u w hg)
def Ev {eps : ℝ} (Fm : FamP eps) (P : ∀ x, Fm.Ix x → Prop) : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i, P x i
theorem Ev.x1 {eps : ℝ} (Fm : FamP eps) : Ev Fm (fun x _ => Fm.x1 < x) :=
  ⟨Fm.x1 + 1, fun x hx _ => by linarith⟩
def FamilyFirstGrowthBound {eps : ℝ} (Fm : FamP eps) : Prop :=
  Ev Fm fun x i => AuxBlock8.admG1 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK
def NPDescF {eps : ℝ} (Fm : FamP eps) : Prop :=
  Ev Fm fun x i => ∀ hx : Fm.x1 < x, (Fm.ex x hx i).cmp.NPDesc (Fm.Gx x i) (Fm.Gy x i) Fm.GK
def Adm1F {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Ev Fm fun x i => AuxBlock8.adm1 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) C
def Adm2F {eps : ℝ} (Fm : FamP eps) : Prop :=
  Ev Fm fun x i => AuxBlock8.adm2 (Fm.D x i) (Fm.L x i) (Fm.Gx x i)
def Adm3F {eps : ℝ} (Fm : FamP eps) : Prop := Ev Fm fun x i => AuxBlock8.adm3 (Fm.D x i) (Fm.L x i)
def Adm4F {eps : ℝ} (Fm : FamP eps) : Prop := Ev Fm fun x i => AuxBlock8.ArchimedeanSignatureMatching (Fm.D x i) (Fm.L x i) Fm.GK
def Adm5F {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ δ > 0, Ev Fm fun x i => AuxBlock8.adm5 (Fm.D x i) (Fm.L x i) Fm.GK δ
def Adm6F {eps : ℝ} (Fm : FamP eps) : Prop := Ev Fm fun x i => AuxBlock8.adm6 (Fm.D x i) (Fm.L x i) Fm.GK
def Adm7F {eps : ℝ} (Fm : FamP eps) : Prop :=
  Ev Fm fun x i => AuxBlock8.adm7 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK
def Adm8F {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Ev Fm fun x i => AuxBlock8.adm8 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK C
def Adm9F {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Ev Fm fun x i => AuxBlock8.adm9 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) C
def AdmUF {eps : ℝ} (Fm : FamP eps) : Prop :=
  Ev Fm fun x i => AuxBlock8.unitBoundAtTwistedPlaces (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK
def KapIDefF {eps : ℝ} (Fm : FamP eps) : Prop := Ev Fm fun x i => KapIDef (Fm.Gx x i) Fm.GK
def SecondTheoremAtFamily {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ C ≤ Fm.GK.kII ∧ C ≤ Fm.GK.tII ∧ C ≤ Fm.GK.La ∧ C ≤ Fm.GK.DII ∧ C ≤ Fm.GK.szII ∧ C ≤ Fm.GK.kII' ∧
    tableLineDegreeFive.OrbitValuationBound Fm C
def FirstTheoremAtFamily {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ CH C : ℝ, 0 ≤ CH ∧ CH ≤ Fm.GK.kI ∧ CH ≤ Fm.GK.DI ∧ 2 * CH ≤ Fm.GK.rho ∧ 0 ≤ C ∧ 2 * C ≤ Fm.GK.kappaThresholdOne ∧
    C ≤ Fm.GK.kappaThresholdTwo ∧ flipOneThree.Conclusion2Family Fm Fm.GK.La CH C
def FamilyStatementAtOwnConstants {eps : ℝ} (Fm : FamP eps) : Prop :=
  AuxBlock8.AdmF Fm Fm.GK Fm.Gx Fm.Gy → AuxBlock8.ConclusionOnFamily Fm Fm.GK Fm.Gx
def LinkHyps {eps : ℝ} (Fm : FamP eps) : Prop :=
  Adm1F Fm ∧ Adm2F Fm ∧ Adm3F Fm ∧ Adm4F Fm ∧ Adm5F Fm ∧ Adm6F Fm ∧ Adm7F Fm ∧ Adm8F Fm ∧ Adm9F Fm ∧ AdmUF Fm ∧
    FamilyFirstGrowthBound Fm ∧ NPDescF Fm
section Tools
open Formalism.BasicNotions
structure ExtremalProjectorTools : Prop where

  extremalProjectorAlt : ∀ D : D7, CovariantDegrees.adm5 D
end Tools
section TheoremII
open Formalism.BasicNotions
def SecondTheoremReduced (D : D7) : Prop :=
  ∀ CLa Ck Crk Cdeg : ℝ, tableLineDegreeFive.admitted D CLa Ck Crk Cdeg →
    (∃ CLa' CD Csz : ℝ, 0 < CLa' ∧ 0 < CD ∧ 0 < Csz ∧ SourceCleaning.aux₃ D CLa' CD Csz) →
    (∃ FormalChartAtZero CE C6 C18 : ℝ, 0 < FormalChartAtZero ∧ 0 < CE ∧ 0 < C6 ∧ 0 < C18 ∧ ∀ CH : ℝ, FormalChartAtZero ≤ CH → PlaneGramData.aux₃ D CH CE C6 C18) →
    tableLineDegreeFive.ConclusionE D
structure Loc6 : Prop where

  p14R : ∀ D : D7, SecondTheoremReduced D

  p39B : ∀ D : D7, SelectionLemmas.SecondPartClosed D

  rationalPlanesClauseThree : ∀ D : D7, SelectionLemmas.admB3 D

  rationalPlanesClauseFour : ∀ D : D7, SelectionLemmas.ColumnFamilyLowerSet D

  rationalPlanesClauseFive : ∀ D : D7, SelectionLemmas.GenericProjectionCriterion D

  dualInclusionLattices : DualHeightInclusion
  bePerfect : BePerfect
  lpOneEvery : LPOneEvery
  flatTop : FlatTop
  dualHeightBasis : DualHeightBasis
  hlSpans : HLSpans
  testSide : TestSide

  wittIdent : WittIdent

  criterionClauseElevenB : ∀ D : D7, tableLineDegreeFive.FilteredProjectionCriterion D

  criterionClauseTwentyTwo : ∀ D : D7, tableLineDegreeFive.adm22 D

  criterionClauseThirtyFive : ∀ D : D7, tableLineDegreeFive.FewBadOrbits D

  criterionClauseThirtySix : ∀ D : D7, tableLineDegreeFive.LevelPrimesProviso D
end TheoremII
section TheoremI
open Formalism.BasicNotions
structure Loc8All : Prop where

  p13B : ∀ D : D7, flipOneThree.SecondPartClosed D

  p13A : ∀ D : D7, flipOneThree.IntegralityFromMetricForLargeConstants D

  p15 : ∀ D : D7, ColumnSystems.ExtendedClosedForm D

  windowClauseTwo : ∀ D : D7, ColumnSystems.adm2 D

  windowClauseThree : ∀ D : D7, ColumnSystems.adm3 D

  lWeylV : flipOneThree.WeylV

  lWitt : WittIdent

  tFlatTop : FlatTop

  tFlatHH : ColumnSystems.FlatHH

  hyperLatticeBasis : DualHeightBasis

  hyperDualInclusion : DualHeightInclusion

  tBePerfect : BePerfect

  tHLSpans : HLSpans

  tTestSide : TestSide

  tLPOneEvery : LPOneEvery

  tCartanDomain : flipOneThree.CartanDomain

  tCartanOnto : flipOneThree.CartanOnto

  tKP1 : ∀ D : D7, flipOneThree.ArchimedeanSignatureMatching D

  tKP2 : ∀ D : D7, flipOneThree.adm5 D

  tKP3 : ∀ D : D7, flipOneThree.adm6 D

  tRES : ∀ D : D7, flipOneThree.adm7 D

  thresholdClauseOne : ∀ D : D7, flipOneThree.TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc =>
    ∀ X : flipOneThree.Inst, flipOneThree.adm1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X

  thresholdClauseThree : ∀ D : D7, flipOneThree.TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc =>
    ∀ X : flipOneThree.Inst, flipOneThree.adm3 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X

  instanceClauseEight : ∀ (D : D7) (X : flipOneThree.Inst), flipOneThree.adm8 D X
structure Loc8 : Prop where

  p13B : ∀ D : D7, flipOneThree.SecondPartClosed D

  p13A : ∀ D : D7, flipOneThree.IntegralityFromMetricForLargeConstants D

  p15 : ∀ D : D7, ColumnSystems.ExtendedClosedForm D

  windowClauseTwo : ∀ D : D7, ColumnSystems.adm2 D

  windowClauseThree : ∀ D : D7, ColumnSystems.adm3 D

  lWeylV : flipOneThree.WeylV

  tFlatHH : ColumnSystems.FlatHH

  tCartanDomain : flipOneThree.CartanDomain

  tCartanOnto : flipOneThree.CartanOnto

  tKP2 : ∀ D : D7, flipOneThree.adm5 D

  tKP3 : ∀ D : D7, flipOneThree.adm6 D

  tRES : ∀ D : D7, flipOneThree.adm7 D
end TheoremI
section Sizes
open Formalism.BasicNotions
end Sizes
section Rest
def TrivialStabiliserFiniteClasses (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    (D.gat u w hg).TrivStab ∧ (D.gat u w hg).FinClasses
def OperatorsPreserveLattices (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    FormalGroupSystem.adm12 D (D.gat u w hg)
structure Fam0 {eps : ℝ} (Fm : FamP eps) : Prop where

  p33i : ∀ C₄ : ℝ, CornerGLContinuity.FamilyOrdersSmallPrimeBound Fm C₄

  lemmaOrdersPartTwo : CornerGLContinuity.FamilyOrdersLargePrimeBound Fm

  p6G : Ev Fm fun x i => FormalGroupSystem.RamifiedSublatticeVolumeOfAdmissible (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK

  orders : ∃ C₄ : ℝ, CornerGLContinuity.FamilyGlobalOrderEstimate Fm C₄

  gatE : Ev Fm fun x i => TrivialStabiliserFiniteClasses (Fm.D x i)

  gatY : Ev Fm fun x i => OperatorsPreserveLattices (Fm.D x i)

  lpVV : Adm6F Fm → Adm7F Fm →
    Ev Fm fun x i => CornerGLContinuity.OrbitLatticeBounds (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK

  weyl : Ev Fm fun x i => Joints.WeylSandwichG (Fm.D x i)

  expB : Ev Fm fun x i => Joints.ExpBoundG (Fm.D x i) (Fm.Gx x i)

  unitBoundAtTwistedPlaces : AdmUF Fm

  svc1 : Ev Fm fun x i => CornerGLContinuity.ServiceLowerValuation (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK
def LocalSystemCompletion (X : Inst D L) (Y : LatInst D) (low : D.what₂.Word → D.what₂.places.Pl → ℝ) : Prop :=
  ∀ hT : GatTies D, LatTied hT X Y → ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    ∃ (_ : Fact (D.what₂.places.resChar w).Prime) (std : _) (vp : _) (unif : _) (eO : _) (eO_spec : _) (dG : _)
      (dG_spec : _) (om : _) (Y5 : FormalGroupSystem.Pend (FormalGroupSystem.Sys.mk (D.gat u w hg) (Y.Fl u w hg) (Y.Lv u w hg)
        (Y.Ch u w hg) std vp unif eO eO_spec dG dG_spec om)),
      FormalGroupSystem.admitted D _ Y5 ∧
      ∃ Fn : Fin (D.gat u w hg).P.nV → ℕ → ℝ,
        (∀ v, v ∉ (reps X (D.what₂.places.resChar w)).image (Y.vOf u w hg) → ∀ j < D.R.m, Y5.LowAt j v (Fn v (j + 1))) ∧
        low u w ≤ (∑ j ∈ Finset.Icc 1 D.R.m,
          ∑ v ∈ Finset.univ \ (reps X (D.what₂.places.resChar w)).image (Y.vOf u w hg), Fn v j) -
            ∑ j ∈ Finset.range D.R.m, (dG j : ℝ)
def LargePrimeUnitNumbers (X : Inst D L) (K : Consts) : Prop :=
  ∀ w : D.what₂.places.Pl, Real.logb (D.what₂.places.resChar w) (2 * L.sc.a) < 1 →
    ∀ t0 ∈ reps X (D.what₂.places.resChar w), ∀ j ∈ SizeData₂.lifts D,
      gU X K (aL L) (bL L) (D.what₂.places.resChar w) j t0 - Pr X K (bL L) (D.what₂.places.resChar w) j t0 ≤ 0 ∧
        g0 X K (aL L) (bL L) (D.what₂.places.resChar w) j t0 ≤ 0
structure Fam1 {eps : ℝ} (Fm : FamP eps) : Prop where

  p6G : Ev Fm fun x i => FormalGroupSystem.RamifiedSublatticeVolumeOfAdmissible (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK

  p05 : FormalGroupSystem.KudlaFamilyStatement Fm

  gatE : Ev Fm fun x i => TrivialStabiliserFiniteClasses (Fm.D x i)

  gatY : Ev Fm fun x i => OperatorsPreserveLattices (Fm.D x i)

  stdSub : Ev Fm fun x i => Joints.StdSubAt (Fm.D x i)

  lpBC : LPBaseChange

  hypI : Ev Fm fun x i => Joints.HypIAt (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK

  hypII : Ev Fm fun x i => Joints.HypIIAt (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK

  model : Ev Fm fun x i => Joints.ModelSandwichG (Fm.D x i)

  localSystemLowTerm : Ev Fm fun x i => LocalSystemCompletion (Fm.Gx x i) (Fm.Gy x i) (AuxBlock8.lowU (Fm.D x i))

  localSystemSizeLowTerm : Ev Fm fun x i => LocalSystemCompletion (Fm.Gx x i) (Fm.Gy x i) (lowFE (Fm.L x i))
def NumCmpF {eps : ℝ} (Fm : FamP eps) : Prop :=
  Ev Fm fun x i => FormalGroupSystem.SmallResidueCharComparison (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK
end Rest
def lmax (f : ℝ → ℝ) (l : List ℝ) : ℝ := (l.map f).foldr max 0
end Formalism.MainNotions.G
end



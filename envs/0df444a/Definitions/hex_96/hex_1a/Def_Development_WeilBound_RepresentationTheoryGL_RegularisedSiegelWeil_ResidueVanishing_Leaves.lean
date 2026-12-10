-- Prove2me | Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:27:52.925509+00:00
-- url     : https://prove2.me/theorems/961a04e2-6251-5190-a689-4322cd819551
-- title:
--   Leaves
-- statement:
--   Definitions and structural lemmas for Leaves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/Leaves.lean

import Definitions.hex_84.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_HasLevel
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Mathlib
import Definitions.hex_b1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingWittTowerReduction
import Definitions.hex_84.hex_d7.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_SiegelWeil__RegularisedSiegelWeilFirstTermIdentity2_b1c4786aac2075ab
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSiegelWeilSectionMemDegeneratePrincipalS
import Definitions.hex_9b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsHeckeCharRestrictionEtaInv
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIff
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_8e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CosetSumAlongMulEquivSubgroups
import Definitions.hex_06.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledFlatSectionEqTranslateStandardSection
import Definitions.hex_9b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GoodMajorantLevelConjUnitaryAdelicMaximalCompactStatement
import Definitions.hex_4e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionInvariantConvergent
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanPairingLieDerivativeAntisymm
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionSmoothBounded
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnipotentAtTauMemStabilizer
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GelfandTransposeEqOfInvariantWords
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterActionSmoothCommuting
import Definitions.hex_27.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanPairingEisensteinSimplePole
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaIntegralTranslateSmul
import Definitions.hex_de.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageProjectionThetaSchrodingerStatement
import Definitions.hex_c2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaMapSchrodingerPartialIntegralStatement
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilChartSiegelParabolicAction
import Definitions.hex_80.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntertwiningStabilizerTranslateScalar
import Definitions.hex_aa.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStandardUnitaryChartDoubledSpace
import Definitions.hex_b8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryHeightIsSiegelHeightFunction
import Definitions.hex_fb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumTransportSchwartzBruhatStandard
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSiegelParabolicConjDoubledCompact
import Definitions.hex_5f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelEqTsumSchrodingerFunction
import Definitions.hex_99.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilChartScalarAction
import Definitions.hex_e7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaCenterActionLeft
import Definitions.hex_b5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterActionTransportChart
import Definitions.hex_80.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerModelSmoothInGroup
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerModelCenterEquivariant
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EisensteinSeriesContinuationModuli
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFSingleOne
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContAutRapidDecBoundedIntegrable
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
import Definitions.hex_93.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinResidues_AnisotropicGlobalForms_DmOfHyp
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ff.hex_c5.Thm_GlobalTheory_CentreComm_CommOnSm_symm
import Theorems.hex_00.hex_46.Thm_GlobalTheory_Chain_LiftReg_Tame_theta
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Eis
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.Rg.Rsw.Kplug
def K0 : Prop :=
  ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (χ : (AE D)ˣ →* Circle)
    (omh : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)), IsWeilDatumO ψ (dblSp A) B 1 χ omh →
    ∀ (ν : Measure (WO A B)) (𝓨 : Set (WO A B)), IsCovolOne (ratL B A) ν 𝓨 →
    ∀ a : GL (Fin A.rank) (AE D), IsMaj A a → ∀ f, IsThetaFunO ψ (dblSp A) B f → IsKFinVec omh (Khat A a) f →
      swSec A B omh ν 𝓨 f ∈ degPS A a χ⁻¹ (sZero A B)
def K1 : Prop :=
  ∀ (D : D7) (V : HSp D) (Φ : ℂ → GA D (dblSp V) → ℂ), EisContinues V Φ → (∀ s₀, ∃ k, EisRegularAt V Φ s₀ k) →
    (∀ g, AnalyticOnNhd ℂ (eisSer V Φ g) {z : ℂ | (V.rank : ℝ) / 2 < z.re}) → ∀ s₀ : ℂ,
    ∃ (U : Set ℂ) (d : Polynomial ℂ) (E : ℂ → GA D (dblSp V) → ℂ) (ε : ℝ),
      IsOpen U ∧ IsRightDomain U ∧ s₀ ∈ U ∧ d ≠ 0 ∧ (∀ g, DifferentiableOn ℂ (E · g) U) ∧
      ContinuousOn (fun y : ℂ × GA D (dblSp V) => E y.1 y.2) (U ×ˢ Set.univ) ∧
      (∀ z ∈ U, ∀ γ ∈ GQ (dblSp V), ∀ g, E z (γ * g) = E z g) ∧
      (∀ z : ℂ, (V.rank : ℝ) / 2 < z.re → ∀ g, E z g = d.eval z * eisSer V Φ g z) ∧ IsRad U d s₀ ε
def K2 : Prop :=
  ∀ (h e : ℂ → ℂ) (U : Set ℂ) (d : Polynomial ℂ) (s₀ : ℂ) (ε σ : ℝ), IsOpen U → IsRightDomain U → DifferentiableOn ℂ e U →
    d ≠ 0 → IsRad U d s₀ ε → (∀ z : ℂ, σ < z.re → e z = d.eval z * h z) →
    (∀ k : ℕ, 2 ≤ k → (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(s₀, ε), (z - s₀) ^ (k - 1) * (e z / d.eval z) = 0) →
    CoeffAt h s₀ (-1) ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(s₀, ε), (z - s₀) ^ (1 - 1) * (e z / d.eval z)) ∧
      PoleLE h s₀ 1
def SimplePoleRescaling : Prop :=
  ∀ (h h' : ℂ → ℂ) (s₀ c : ℂ) (r : ℝ≥0) (σ : ℝ), 0 < r → CoeffAt h s₀ (-1) c → PoleLE h s₀ 1 →
    (∀ s : ℂ, σ < s.re → h' s = npow r (s₀ - s) * h s) → CoeffAt h' s₀ (-1) c
def ContinuousInvariantCoefficients : Prop :=
  ∀ (D : D7) (n : ℕ) (H : G D n → ℝ≥0) (φ : G D n → ℂ) (s₀ : ℂ) (U : Set ℂ) (d : Polynomial ℂ) (E : ℂ → G D n → ℂ) (σ : ℝ),
    IsCont H φ s₀ U d E σ → ∀ ε, IsRad U d s₀ ε → ∀ k, Continuous (cf d E s₀ ε k) ∧ LeftInv (GF D n) (cf d E s₀ ε k)
def KillingPolyConst : Prop :=
  ∀ (D : D7) (A : HSp D) (μ : D.host.E), GlobalTheory.StdUnn.IsSkew μ → ∀ κ : GA D (dblSp A) ≃* G D A.rank, IsChart A μ κ →
    ∀ (a : GL (Fin A.rank) (AE D)), IsMaj A a → ∀ p : siegel A, IsConj A a κ p →
      IsHt (hgtStd A a κ p) ∧ HasLevel (hgtStd A a κ p)
def ContinuationThroughChart : Prop :=
  ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (χ : (AE D)ˣ →* Circle)
    (omh : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)), IsWeilDatumO ψ (dblSp A) B 1 χ omh →
    ∀ (ν : Measure (WO A B)) (𝓨 : Set (WO A B)), IsCovolOne (ratL B A) ν 𝓨 → ∀ θ : InfFam D, IsInfFam θ →
    ∀ μ : D.host.E, GlobalTheory.StdUnn.IsSkew μ → ∀ κ : GA D (dblSp A) ≃* G D A.rank, IsChart A μ κ →
    ∀ omS : G D A.rank →* Module.End ℂ (schwartzA θ B.rank A.rank), IsTransport ψ θ A B ν 𝓨 omh κ omS →
    ∀ lam : D.host.F, algebraMap D.host.F D.host.E lam = -D.host.xi0 / μ →
    ∀ (a : GL (Fin A.rank) (AE D)), IsMaj A a → ∀ p : siegel A, IsConj A a κ p →
    ∀ f, IsThetaFunO ψ (dblSp A) B f → IsKFinVec omh (Khat A a) f →
    ∀ Φ : schwartzA θ B.rank A.rank, Φ.1 = sch ψ A B ν 𝓨 (omh ((p : GA D (dblSp A))⁻¹, 1) f) →
    ∀ (U : Set ℂ) (d : Polynomial ℂ) (E : ℂ → GA D (dblSp A) → ℂ),
      IsOpen U → IsRightDomain U → sZero A B ∈ U → d ≠ 0 → (∀ g, DifferentiableOn ℂ (E · g) U) →
      ContinuousOn (fun y : ℂ × GA D (dblSp A) => E y.1 y.2) (U ×ˢ Set.univ) →
      (∀ z ∈ U, ∀ γ ∈ GQ (dblSp A), ∀ g, E z (γ * g) = E z g) →
      (∀ z : ℂ, (A.rank : ℝ) / 2 < z.re → ∀ g,
        E z g = d.eval z * eisSer A (flat A a (swSec A B omh ν 𝓨 f) (sZero A B)) g z) →
      Continuous (fun g => (omS g Φ).1 0) ∧
      IsCont (hgtStd A a κ p) (fun g => (omS g Φ).1 0) (sZero A B) U d
        (fun z g => npow (absA D (aP A p)) (z - sZero A B) * E z (κ.symm g * ((p : GA D (dblSp A))⁻¹))) ((A.rank : ℝ) / 2) ∧
      ∀ (z : ℂ), (A.rank : ℝ) / 2 < z.re → ∀ g : GA D (dblSp A),
        eisSer A (flat A a (swSec A B omh ν 𝓨 f) (sZero A B)) g z =
          npow (absA D (aP A p)) (sZero A B - z) * eisS (fam (hgtStd A a κ p) (fun g => (omS g Φ).1 0) (sZero A B) z) (κ (g * p))
def K4 : Prop :=
  ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A : HSp D) (cA : CptF A) (a : GL (Fin A.rank) (AE D)),
    GlobalTheory.Core.Rk.Exh.Defin θ A cA a → ∀ (W : HSp D) (χ : (AE D)ˣ →* Circle) (omh : GA D (dblSp A) × GA D W →* Module.End ℂ (WO (dblSp A) W → ℂ)),
    IsWeilDatumO ψ (dblSp A) W 1 χ omh → ∀ (ν : Measure (WO A W)) (𝓨 : Set (WO A W)), IsCovolOne (ratL W A) ν 𝓨 →
    ∀ μ : D.host.E, GlobalTheory.StdUnn.IsSkew μ → ∀ κ : GA D (dblSp A) ≃* G D A.rank, IsChart A μ κ →
    ∀ omS : G D A.rank →* Module.End ℂ (schwartzA θ W.rank A.rank), IsTransport ψ θ A W ν 𝓨 omh κ omS →
    ∀ p : siegel A, ∀ m : Measure (GA D A), m.IsHaarMeasure → ∀ u : GA D A → ℂ, Continuous u → (∀ γ ∈ GQ A, ∀ g, u (γ * g) = u g) →
    GlobalTheory.Core.Rk.Exh.Kills ψ χ omh m u → ∀ F : G D A.rank → ℂ, Continuous F → LeftInv (GF D A.rank) F →
    (∀ (X : Type) [MeasurableSpace X] (νX : Measure X) [IsFiniteMeasure νX] (c : X → G D A.rank), Measurable c →
      IsCompact (closure (Set.range c)) → ∀ w : X → ℂ, Integrable w νX →
      (∀ (Ψ : schwartzA θ W.rank A.rank) (h : GA D W), ∫ x, theta omS Ψ (c x) h * w x ∂νX = 0) →
      ∫ x, F (c x) * w x ∂νX = 0) →
    dblInt A χ⁻¹ m (fun g => F (κ (g * p))) (fun g => conj (u g)) (fun g => conj (u g)) = 0
section Target
open scoped ComplexConjugate Matrix NNReal
open IsDedekindDomain NumberField GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta)
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
def ResidueVanishing : Prop :=
  ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A : HSp D) (cA : CptF A) (a : GL (Fin A.rank) (AE D)),
    Defin θ A cA a → (∀ v : FinPl D, (2 : 𝓞 D.host.F) ∈ v.asIdeal → Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) v) →
    ∀ (B W : HSp D) (t : ℕ) (_ : HypDec B W t), HSpace.SigOK B → HSpace.SigOK W → 0 < W.rank → 0 < t →
    A.rank = W.rank + t → W.rank + 2 < 2 * t → W.rank < t →
    ∀ (χ : (AE D)ˣ →* Circle) (omB : WRep (dblSp A) B) (omW : WRep (dblSp A) W),
    IsWeilDatumO ψ (dblSp A) B 1 χ omB → IsWeilDatumO ψ (dblSp A) W 1 χ omW → ∀ ν 𝓕, IsCovolOne (ratL B A) ν 𝓕 →
    ∀ m : Measure (GA D A), m.IsHaarMeasure → ∀ u : GA D A → ℂ, Continuous u → (∀ γ ∈ GQ A, ∀ g, u (γ * g) = u g) →
    Kills ψ χ omW m u → ∀ φ, IsThetaFunO ψ (dblSp A) B φ → IsKFinVec omB (Khat A a) φ →
    ∃ E₁, GlobalTheory.Eis.EisCoeffAt A (flat A a (swSec A B omB ν 𝓕 φ) (sZero A B)) (sZero A B) (-1) E₁ ∧
      GlobalTheory.Eis.dblInt A χ⁻¹ m E₁ (fun g => conj (u g)) (fun g => conj (u g)) = 0
end Target
end PositivityTheory.Rg.Rsw.Kplug
end



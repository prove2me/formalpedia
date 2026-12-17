-- Prove2me | Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsFourierJacobiToBessel
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsFourierJacobiToBessel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:01:15.536082+00:00
-- url     : https://prove2.me/theorems/61866dc2-daea-5cba-aace-7ba74df6b193
-- title:
--   Vanishing Descends Fourier Jacobi To Bessel
-- statement:
--   Definitions and structural lemmas for Vanishing Descends Fourier Jacobi To Bessel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VanishingDescendsFourierJacobiToBessel.lean

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_53.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralStripEqZeroOfRealModulationVanishingStatement
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftUnfoldingIntegratedOverFamilyStatement
import Definitions.hex_7b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepBasePointJacobiFunctionUnfoldedStatement
import Definitions.hex_a8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselFlatMapEquivariantStatement
import Definitions.hex_b3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodHandedFunctionConvergesContinuousStatement
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousMeanVanishingOnStripsAtOneStatement
import Definitions.hex_47.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPartStatement
import Definitions.hex_c8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationThetaFunctionSupLeQuotientHeigStatement
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupSemidirectProductRational
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExistStatement
import Definitions.hex_31.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalUnitarySubgroupCountableDiscreteFundDomaStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomainStatement
import Definitions.hex_3f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodularStatement
import Definitions.hex_eb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableUnitaryQuotientHeightPowMulRapidlyDecr
import Definitions.hex_d6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaCharIntegrandLaws
import Definitions.hex_c8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedThetaKernelContinuousAndRationallyInvarian
import Definitions.hex_20.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFlatMapWeilRepresentationJointStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuousStatement
import Definitions.hex_1d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SFiniteCovolumeOneMatrixUnitriangularMeasures
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLawsStatement
import Definitions.hex_d3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProduct
import Definitions.hex_2c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentAnisotropicProjectionEqOne
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_0c.hex_7f.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_jacS
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
namespace GlobalTheory.Asc.VanJac
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {σ : ℕ} {J : JacL D (σ + 1)} {B : BesL D σ}
def thJ (ψ : AddChar (AF D.host.F) ℂ) (J : JacL D (σ + 1)) (B : BesL D σ) (y : WO J.W₀ B.L → ℂ) (n : GA D J.W) : ℂ :=
  star (jacS ψ J.d B.L (zEll B.L (σ + 1) B.ζ) n y 0) * star (psiFlag ψ J.d n)
def gen (s : StFB ψ J B) (vb : VolM D (σ + 1) J.W₀.rank) (x₀ : Matrix (Fin B.V.rank) (Fin (σ + 1)) D.host.E)
    (omz : Om J.W₀ B.L) (φ : GA D J.W₀ → ℂ) (Φ₀ : WO J.W₀ B.L → ℂ) : Gen ψ J.W J.W₀ B.V (σ + 1) (GA D J.W₀) where
  d := J.d
  χV := s.χV
  χW := s.χW
  om := s.om
  vS := s.vS
  vN := J.vN
  vb := vb
  vU := s.vU
  vW := s.vW
  x₀ := x₀
  m := J.v0.μ.restrict J.v0.𝓕
  g := id
  Th := fun h n => φ h * thJ ψ J B (omz (h, 1) Φ₀) n
def unf (s : StFB ψ J B) (vL : VolM D B.L.rank J.W₀.rank) (omz : Om J.W₀ B.L) (φ : GA D J.W₀ → ℂ)
    (Φ₀ : WO J.W₀ B.L → ℂ) (G : GA D B.V → ℂ) (Φ : WO J.W B.V → ℂ) (h : GA D B.V) : ℂ :=
  G h * handP s vL omz φ Φ₀ (flFB s (s.om (1, h) Φ)) 1
end GlobalTheory.Asc.VanJac
end



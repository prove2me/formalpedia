-- Prove2me | Definitions.hex_55.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsBesselToFourierJacobi
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsBesselToFourierJacobi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:53.976937+00:00
-- url     : https://prove2.me/theorems/55ba553c-0e8e-502a-99d6-2a7090db09ac
-- title:
--   Vanishing Descends Bessel To Fourier Jacobi
-- statement:
--   Definitions and structural lemmas for Vanishing Descends Bessel To Fourier Jacobi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VanishingDescendsBesselToFourierJacobi.lean

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_ee.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroupStatement
import Definitions.hex_31.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalUnitarySubgroupCountableDiscreteFundDomaStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomainStatement
import Definitions.hex_a4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompactStatement
import Definitions.hex_20.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFlatMapWeilRepresentationJointStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiKernelLaws
import Definitions.hex_66.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodThetaLiftUnfolding
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProductStatement
import Definitions.hex_3f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodularStatement
import Definitions.hex_fb.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselMeanPeriodConvergesContinuousStatement
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToJacobiFlatMapEquivariantStatement
import Definitions.hex_03.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLevelUnfoldingCharacterAndFlatMapStatement
import Definitions.hex_53.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralStripEqZeroOfRealModulationVanishingStatement
import Definitions.hex_de.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightOrthogonalSumComparableStatement
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousMeanVanishingOnStripsAtOneStatement
import Definitions.hex_47.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPartStatement
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftUnfoldingIntegratedOverFamilyStatement
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
namespace GlobalTheory.Asc.VanBessel
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {ρ : ℕ} {B : BesL D ρ} {J : JacL D ρ} (s : StBF ψ B J)
def gen (φ : GA D B.A → ℂ) : Gen ψ B.V B.V₀ J.W ρ (GA D B.A) where
  d := B.d
  χV := s.χV
  χW := s.χW
  om := s.om
  vS := s.vS
  vN := B.vN
  vb := s.vT
  vU := s.vU
  vW := s.vW
  x₀ := J.d.e
  m := B.vA.μ.restrict B.vA.𝓕
  g := fun h₀ => B.o.emb (h₀, 1)
  Th := fun h₀ n => φ h₀ * star (psiBes ψ B.d 1 (vecB B.o B.ζ) n)
end GlobalTheory.Asc.VanBessel
namespace GlobalTheory.Asc
end GlobalTheory.Asc
end



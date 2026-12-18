-- Prove2me | Definitions.hex_70.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeneralHyps
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeneralHyps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T09:50:54.282888+00:00
-- url     : https://prove2.me/theorems/70c4b4a3-3fb2-5830-95b9-42384b170747
-- title:
--   General Hyps
-- statement:
--   Definitions and structural lemmas for General Hyps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/GeneralHyps.lean

import Mathlib
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DepthZeroSupport
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Theorems.hex_00.hex_18.Thm_GlobalTheory_Published_ArExists_arFormExists
import Theorems.hex_92.hex_39.Thm_GlobalTheory_Published_ArithHilbertSamuel_volNef
import Theorems.hex_52.hex_48.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_hilbertClassFieldJ
import Theorems.hex_76.hex_0b.Thm_GlobalTheory_Published_DeRhamCanonicalExtension_toroidalCompactification
import Theorems.hex_89.hex_85.Thm_GlobalTheory_Published_GlobalArtinReciprocity_heckeLAdicCharacter
import Theorems.hex_de.hex_3c.Thm_GlobalTheory_Published_GrothendieckDeformation_grothendieckMessing
import Theorems.hex_66.hex_22.Thm_GlobalTheory_Published_ToroidalForFanKS_toroidalChartsForFan
import Theorems.hex_3f.hex_ed.Thm_GlobalTheory_Published_ToroidalForFanKS_toroidalCompactification

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Fc.S0
set_option genInjectivity false in
set_option genSizeOfSpec false in

structure GeneralHyps : Prop where
  toroidalCompactification : GlobalTheory.Published.ToroidalCompactification
  volGe : GlobalTheory.Published.VolGe
  volNef : GlobalTheory.Published.VolNef
  arCalc : GlobalTheory.Published.ArCalc
  abelianDeRham : GlobalTheory.Published.AbelianDeRham
  gaussBonnetUnitary : GlobalTheory.Published.GaussBonnetUnitary
  rayClassFieldSt : GlobalTheory.Published.RayClassFieldSt
  weberRayFieldSt : GlobalTheory.Published.WeberRayFieldSt
  complexMultiplicationJSt : GlobalTheory.Published.ComplexMultiplicationJSt
  cMCurveGoodOutsidePrimeSt : GlobalTheory.Published.CMCurveGoodOutsidePrimeSt
  strongApproxSU : GlobalTheory.Published.StrongApproxSU
  greenSeriesSt : GlobalTheory.Published.GreenSeriesSt
  cuspidalMirabolic : GlobalTheory.Published.CuspidalMirabolic
  canonKeySt : GlobalTheory.Published.CanonKeySt
  finitenessOfHermitianClasses : GlobalTheory.Published.FinitenessOfHermitianClasses
  succMinTransference : GlobalTheory.Published.SuccMinTransference
  semiAbelianHomExtension : GlobalTheory.Published.SemiAbelianHomExtension
  polExtSt : GlobalTheory.Published.PolExtSt
  abMulNSt : GlobalTheory.Published.AbMulNSt
  goodChernWeil : GlobalTheory.Published.GoodChernWeil
  grothendieckMessing : GlobalTheory.Published.GrothendieckMessing
  deRhamCanonicalExtension : GlobalTheory.Published.DeRhamCanonicalExtension
  prismaticDieudonneHodge : GlobalTheory.Published.PrismaticDieudonneHodge
  prismaticDieudonne : GlobalTheory.Published.PrismaticDieudonne
  kawamataViehweg : GlobalTheory.Published.KawamataViehweg
  nefNumerics : GlobalTheory.Published.NefNumerics
  l2ExtensionLogCanonical : GlobalTheory.Published.L2ExtensionLogCanonical
  arithHilbertSamuel : GlobalTheory.Published.ArithHilbertSamuel
  chowFormExists : GlobalTheory.Published.ChowFormExists
  cycleHeights : GlobalTheory.Published.CycleHeights
  serreHolomorphicSections : GlobalTheory.Published.SerreHolomorphicSections
  dbarCompleteKaehler : GlobalTheory.Published.DbarCompleteKaehler
  nadelVanishingAndNonKltDivisor : GlobalTheory.Published.NadelVanishingAndNonKltDivisor
  principalisation : GlobalTheory.Published.Principalisation
  serreTateGoodReductionSt : GlobalTheory.Published.SerreTateGoodReductionSt
  formalAlgebraisation : GlobalTheory.Published.FormalAlgebraisation
  abelianDieudonne : GlobalTheory.Published.AbelianDieudonne
  deRhamVectorExtension : GlobalTheory.Published.DeRhamVectorExtension
  siegelToroidalIntegral : GlobalTheory.Published.SiegelToroidalIntegral
  toroidalChartsForFan : GlobalTheory.Published.ToroidalChartsForFan
  arDegree : GlobalTheory.Published.ArDegree
  properIntersectionLength : GlobalTheory.Published.ProperIntersectionLength
  harishChandraFinite : GlobalTheory.Published.HarishChandraFinite
  harishChandraModules : GlobalTheory.Published.HarishChandraModules
  discreteSeriesCover : GlobalTheory.Published.DiscreteSeriesCover
  weilSiegelFormulaUnitary : GlobalTheory.Published.WeilSiegelFormulaUnitary
  bernsteinZelevinskyFiniteness : GlobalTheory.Published.BernsteinZelevinskyFiniteness
  greenCuspidal : GlobalTheory.Published.GreenCuspidal
  schurOrthogonalitySquareIntegrable : GlobalTheory.Published.SchurOrthogonalitySquareIntegrable
  harishChandraAnalyticity : GlobalTheory.Published.HarishChandraAnalyticity
  discreteSeriesClassification : GlobalTheory.Published.DiscreteSeriesClassification
  cuspTraceClass : GlobalTheory.Published.CuspTraceClass
  dixmierMalliavinFactorisation : GlobalTheory.Published.DixmierMalliavinFactorisation
  flathFactorisation : GlobalTheory.Published.FlathFactorisation
  pseudoCoefficientUpq : GlobalTheory.Published.PseudoCoefficientUpq
  harishChandraCharacters : GlobalTheory.Published.HarishChandraCharacters
  langlandsClassification : GlobalTheory.Published.LanglandsClassification
  labesseWaldspurger : GlobalTheory.Published.LabesseWaldspurger
  zelevinskyPolynomialRing : GlobalTheory.Published.ZelevinskyPolynomialRing
  heckeFunctionalEquationAbs : GlobalTheory.Published.HeckeFunctionalEquationAbs
  canonicalExtensionRankOne : GlobalTheory.Published.CanonicalExtensionRankOne
  formalDegreeCompactDual : GlobalTheory.Published.FormalDegreeCompactDual
  heckeLAdicCharacter : GlobalTheory.Published.HeckeLAdicCharacter
  heckeLAdicCharacterAbove : GlobalTheory.Published.HeckeLAdicCharacterAbove
  siegelEisensteinContinuation : GlobalTheory.Published.SiegelEisensteinContinuation
  idealInvariantsOneOrbitSt : GlobalTheory.Published.IdealInvariantsOneOrbitSt
  hermitianHassePrinciple : GlobalTheory.Published.HermitianHassePrinciple
  thetaRationalInvariance : GlobalTheory.Published.ThetaRationalInvariance
  stoneVonNeumann : GlobalTheory.Published.StoneVonNeumann
  logDerOne : GlobalTheory.Mem.An.LogDerOne
  discreteSeriesUpqExists : GlobalTheory.Published.DiscreteSeriesUpqExists
  discreteSeriesExists : GlobalTheory.Published.DiscreteSeriesExists
  discreteSeriesCoverExists : GlobalTheory.Published.DiscreteSeriesCoverExists
  abelianDualCrystal : GlobalTheory.Published.AbelianDualCrystal
  discreteSeriesHermitianUnique : GlobalTheory.Published.DiscreteSeriesHermitianUnique
  besselUniquenessReal : GlobalTheory.Published.BesselUniquenessReal
  kudlaSplittingSplitUnitary : GlobalTheory.Published.KudlaSplittingSplitUnitary
  gLHoweDuality : GlobalTheory.Published.GLHoweDuality
  metaplecticRepresentation : GlobalTheory.Published.MetaplecticRepresentation
  bernsteinUnitaryProductIrreducible : GlobalTheory.Published.BernsteinUnitaryProductIrreducible
  borelCasselman : GlobalTheory.Published.BorelCasselman
  quadraticClassFieldTheory : GlobalTheory.Published.QuadraticClassFieldTheory
  rallisInnerProductConvergent : GlobalTheory.Published.RallisInnerProductConvergent
  siegelWeilAnisotropicUnitary : GlobalTheory.Published.SiegelWeilAnisotropicUnitary
  regularisedSiegelWeilFirstTerm : GlobalTheory.Published.RegularisedSiegelWeilFirstTerm
  heckeLPartialContinuation : GlobalTheory.Published.HeckeLPartialContinuation
  hermitianLocalGlobal : GlobalTheory.Published.HermitianLocalGlobal
  radfordShufflePolynomial : GlobalTheory.Published.RadfordShufflePolynomial
  weylBranching : GlobalTheory.Published.WeylBranching
  cuspDecaySobolev : GlobalTheory.Published.CuspDecaySobolev
  linnik : GlobalTheory.Published.Linnik
  cuspBounded : GlobalTheory.Published.CuspBounded
  gKGlobalisation : GlobalTheory.Published.GKGlobalisation
  heckeLEntireAndNonzeroAtOne : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne
  holomorphicDiscreteSeries : GlobalTheory.Published.HolomorphicDiscreteSeries
  kFiniteVectorsUnitary : GlobalTheory.Published.KFiniteVectorsUnitary
  discreteSeriesLowestKType : GlobalTheory.Published.DiscreteSeriesLowestKType
  realMetaplecticRepresentation : GlobalTheory.Published.RealMetaplecticRepresentation
  automorphicFormsFiniteGL : GlobalTheory.Published.AutomorphicFormsFiniteGL
  jacquetShalika : GlobalTheory.Published.JacquetShalika
  deRhamPotSemistable : GlobalTheory.Published.DeRhamPotSemistable
  explZeta : GlobalTheory.Mem.An.ExplZeta
  explChi : GlobalTheory.Mem.An.ExplChi
  jutila : GlobalTheory.Mem.An.Jutila
  pageThm : GlobalTheory.Mem.An.PageThm
  tZRat : GlobalTheory.Mem.An.TZRat
  tZQuad : GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates
  discreteSeriesUpqUnique : GlobalTheory.Published.DiscreteSeriesUpqUnique
  automorphicFormsFiniteUnitary : GlobalTheory.Published.AutomorphicFormsFiniteUnitary
  discreteSeriesCoefficientsCuspidal : GlobalTheory.Published.DiscreteSeriesCoefficientsCuspidal
  principalIdealSt : GlobalTheory.Published.PrincipalIdealSt
  standardCosocleGL : GlobalTheory.Published.StandardCosocleGL
  blochKatoLocal : GlobalTheory.Published.BlochKatoLocal
  siegelKlingenDeligneRibet : GlobalTheory.Published.SiegelKlingenDeligneRibet
  heckeTateFunctionalEquation : GlobalTheory.Published.HeckeTateFunctionalEquation
  hilbertBlumenthal : GlobalTheory.Published.HilbertBlumenthal
  ellipticMainTheoremCM : GlobalTheory.Published.EllipticMainTheoremCM
  siegelSetUnitary : GlobalTheory.Published.SiegelSetUnitary
  langlandsSumMultiplicityOne : GlobalTheory.Published.LanglandsSumMultiplicityOne
  caraianiLocalGlobal : GlobalTheory.Published.CaraianiLocalGlobal
  algebraicCharacterWD : GlobalTheory.Published.AlgebraicCharacterWD
  clozelCohomological : GlobalTheory.Published.ClozelCohomological
  minguezThetaGL : GlobalTheory.Published.MinguezThetaGL
  moyPrasadJacquetIso : GlobalTheory.Published.MoyPrasadJacquetIso
  clozelPurity : GlobalTheory.Published.ClozelPurity
  totallyDisjointProductIrreducible : GlobalTheory.Published.TotallyDisjointProductIrreducible
  toroidalForFanKS : GlobalTheory.Published.ToroidalForFanKS
  semiAbelianLieSeminegative : GlobalTheory.Published.SemiAbelianLieSeminegative
  cuspidalSpectrumGL : GlobalTheory.Published.CuspidalSpectrumGL
  essSquareIntegrableSegments : GlobalTheory.Published.EssSquareIntegrableSegments
  temperedProductOfSquareIntegrable : GlobalTheory.Published.TemperedProductOfSquareIntegrable
  caraianiTempered : GlobalTheory.Published.CaraianiTempered
  galoisRepOfPolarizedPair : GlobalTheory.Published.GaloisRepOfPolarizedPair
  gelfandKazhdanDual : GlobalTheory.Published.GelfandKazhdanDual
  squareIntegrableSegment : GlobalTheory.Published.SquareIntegrableSegment
  geometricLemmaFiltration : GlobalTheory.Published.GeometricLemmaFiltration
  localConverseGL : GlobalTheory.Published.LocalConverseGL
  localLanglandsExists : GlobalTheory.Published.LocalLanglandsExists
  langlandsExhaustionGL : GlobalTheory.Published.LanglandsExhaustionGL
  partialZetaFunctionalEquation : GlobalTheory.Published.PartialZetaFunctionalEquation
  periodComparison : GlobalTheory.Published.PeriodComparison
  chernDegreeComplex : GlobalTheory.Published.ChernDegreeComplex
  arFormExists : GlobalTheory.Published.ArFormExists
  abelianDeRhamStructure : GlobalTheory.Published.AbelianDeRhamStructure
  abelianLifting : GlobalTheory.Published.AbelianLifting
  poincareDeRhamDuality : GlobalTheory.Published.PoincareDeRhamDuality
  pDivisibleGroupsOverOC : GlobalTheory.Published.PDivisibleGroupsOverOC
  tamagawaNumberSU : GlobalTheory.Published.TamagawaNumberSU
  complementaryThetaInert : GlobalTheory.Published.ComplementaryThetaInert
  greenRegularCharacters : GlobalTheory.Published.GreenRegularCharacters
  langlandsMultisegments : GlobalTheory.Published.LanglandsMultisegments
  discreteSpectrumResidual : GlobalTheory.Published.DiscreteSpectrumResidual
  baseChangeIsobaric : GlobalTheory.Published.BaseChangeIsobaric
  poitouTateNormalised : GlobalTheory.Published.PoitouTateNormalised
  unitaryDualGL : GlobalTheory.Published.UnitaryDualGL
  genericUnlinkedGL : GlobalTheory.Published.GenericUnlinkedGL
  gaussManinPeriods : GlobalTheory.Published.GaussManinPeriods
  siegelEisensteinSimplePole : GlobalTheory.Published.SiegelEisensteinSimplePole
  normalCompletionSt : GlobalTheory.Published.NormalCompletionSt
  depthZeroTypeInertia : GlobalTheory.Published.DepthZeroTypeInertia
  weilSiegelOneVector : GlobalTheory.Published.WeilSiegelOneVector
  weylDimensionGL : GlobalTheory.Published.WeylDimensionGL
  unitaryFiniteCovolume : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], GlobalTheory.Published.UnitaryFiniteCovolume E
  discreteSeriesFormalDegree : GlobalTheory.Published.DiscreteSeriesFormalDegree
  casselmanWallachAdm : GlobalTheory.Published.CasselmanWallachAdm
  casselmanWallachLift : GlobalTheory.Published.CasselmanWallachLift
  fontaineEtale : GlobalTheory.Published.FontaineEtale
  prasadVolumeSU : GlobalTheory.Published.PrasadVolumeSU
  tateCharPolySt : GlobalTheory.Published.TateCharPolySt
  rosatiTracePosSt : GlobalTheory.Published.RosatiTracePosSt
  howeDualityReal : GlobalTheory.Published.HoweDualityReal
  globalArtinReciprocity : GlobalTheory.Published.GlobalArtinReciprocity
  localFiniteness : ReciprocityTheory.Gal.LocalFiniteness
  localTateDuality : ReciprocityTheory.Gal.LocalTateDuality
  localEulerChar : ReciprocityTheory.Gal.LocalEulerChar
  globalFiniteness : ReciprocityTheory.Gal.GlobalFiniteness
  globalEulerChar : ReciprocityTheory.Gal.GlobalEulerChar
  unramifiedOrthogonality : ReciprocityTheory.Gal.UnramifiedOrthogonality
  greenbergWiles : ReciprocityTheory.Gal.GreenbergWiles
  hilbertClassFieldJ : GlobalTheory.Published.HilbertClassFieldJ
  siegelWeilUnitarySchrodinger : GlobalTheory.Published.SiegelWeilUnitarySchrodinger
  localTateDualityK : Formalism.GaloisCohomology.LocalTateDualityK
  localEulerCharK : Formalism.GaloisCohomology.LocalEulerCharK
  localFinitenessK : Formalism.GaloisCohomology.LocalFinitenessK
  bhattScholzeIntegral : GlobalTheory.Published.BhattScholzeIntegral
  jacquetShalikaRigidity : GlobalTheory.Published.JacquetShalikaRigidity
  depthZeroCuspidalLL : GlobalTheory.Published.DepthZeroCuspidalLL
  caraianiLocalGlobalDual : GlobalTheory.Published.CaraianiLocalGlobalDual
end GlobalTheory.Fc.S0



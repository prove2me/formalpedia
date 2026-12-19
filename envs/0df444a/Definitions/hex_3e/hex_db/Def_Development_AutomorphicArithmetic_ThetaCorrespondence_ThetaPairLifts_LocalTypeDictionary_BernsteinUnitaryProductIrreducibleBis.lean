-- Prove2me | Definitions.hex_3e.hex_db.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducibleBis
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducibleBis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:32:06.585982+00:00
-- url     : https://prove2.me/theorems/3edbfe47-fc12-5aee-ab40-3f59808a6bfc
-- title:
--   Bernstein Unitary Product Irreducible Bis
-- statement:
--   Definitions and structural lemmas for Bernstein Unitary Product Irreducible Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/BernsteinUnitaryProductIrreducibleBis.lean

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_35.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DiscreteSeriesCoefficientsCuspidal
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_00.hex_18.Thm_GlobalTheory_Published_ArExists_arFormExists
import Theorems.hex_92.hex_39.Thm_GlobalTheory_Published_ArithHilbertSamuel_volNef
import Theorems.hex_76.hex_0b.Thm_GlobalTheory_Published_DeRhamCanonicalExtension_toroidalCompactification
import Theorems.hex_89.hex_85.Thm_GlobalTheory_Published_GlobalArtinReciprocity_heckeLAdicCharacter
import Theorems.hex_c3.hex_92.Thm_GlobalTheory_Published_GlobalArtinReciprocity_rayCharacterArtin
import Theorems.hex_de.hex_3c.Thm_GlobalTheory_Published_GrothendieckDeformation_grothendieckMessing
import Theorems.hex_62.hex_72.Thm_GlobalTheory_Published_LocalGlobalAboveLPst_localGlobalAboveL
import Theorems.hex_55.hex_40.Thm_GlobalTheory_Published_ToroidalChartsForFan_toroidalCharts
import Theorems.hex_da.hex_f0.Thm_GlobalTheory_Published_ToroidalForFanKS_toroidalCharts
import Theorems.hex_66.hex_22.Thm_GlobalTheory_Published_ToroidalForFanKS_toroidalChartsForFan
import Theorems.hex_3f.hex_ed.Thm_GlobalTheory_Published_ToroidalForFanKS_toroidalCompactification
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_QNorm_hasseNormSt
import Theorems.hex_6b.hex_f7.Thm_GlobalTheory_SS_semistableReductionSt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
namespace GlobalTheory.Fc.S0
set_option genInjectivity false in
set_option genSizeOfSpec false in
structure PublishedTypesAtPlace : Prop where
  toroidalCompactification : GlobalTheory.Published.ToroidalCompactification
  volGe : GlobalTheory.Published.VolGe
  volNef : GlobalTheory.Published.VolNef
  arCalc : GlobalTheory.Published.ArCalc
  abelianDeRham : GlobalTheory.Published.AbelianDeRham
  tamagawaSpecialUnitary : GlobalTheory.Published.TamagawaSpecialUnitary
  gaussBonnetUnitary : GlobalTheory.Published.GaussBonnetUnitary
  rayClassFieldSt : GlobalTheory.Published.RayClassFieldSt
  weberRayFieldSt : GlobalTheory.Published.WeberRayFieldSt
  complexMultiplicationJSt : GlobalTheory.Published.ComplexMultiplicationJSt
  cMCurveGoodOutsidePrimeSt : GlobalTheory.Published.CMCurveGoodOutsidePrimeSt
  semistableReductionSt : GlobalTheory.Published.SemistableReductionSt
  strongApproxSU : GlobalTheory.Published.StrongApproxSU
  greenSeriesSt : GlobalTheory.Published.GreenSeriesSt
  cuspidalMirabolic : GlobalTheory.Published.CuspidalMirabolic
  canonKeySt : GlobalTheory.Published.CanonKeySt
  finitenessOfHermitianClasses : GlobalTheory.Published.FinitenessOfHermitianClasses
  landherrSt : GlobalTheory.Published.LandherrSt
  hasseNormSt : GlobalTheory.Published.HasseNormSt
  succMinTransference : GlobalTheory.Published.SuccMinTransference
  semiAbelianHomExtension : GlobalTheory.Published.SemiAbelianHomExtension
  inducedSimpleLowestAlcove : GlobalTheory.Published.InducedSimpleLowestAlcove
  polExtSt : GlobalTheory.Published.PolExtSt
  degree_zero_cohomology_one : GlobalTheory.Published.principalPolarisationOneSection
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
  grothendieckDeformation : GlobalTheory.Published.GrothendieckDeformation
  deRhamVectorExtension : GlobalTheory.Published.DeRhamVectorExtension
  siegelToroidalIntegral : GlobalTheory.Published.SiegelToroidalIntegral
  toroidalChartsForFan : GlobalTheory.Published.ToroidalChartsForFan
  toroidalCharts : GlobalTheory.Published.ToroidalCharts
  arDegree : GlobalTheory.Published.ArDegree
  properIntersectionLength : GlobalTheory.Published.ProperIntersectionLength
  cuspRapidDecay : GlobalTheory.Published.CuspRapidDecay
  harishChandraFinite : GlobalTheory.Published.HarishChandraFinite
  harishChandraModules : GlobalTheory.Published.HarishChandraModules
  discreteSeriesCover : GlobalTheory.Published.DiscreteSeriesCover
  casselmanWallach : GlobalTheory.Published.CasselmanWallach
  weilSiegelFormulaUnitary : GlobalTheory.Published.WeilSiegelFormulaUnitary
  doublingMethod : _root_.GlobalTheory.Published.DoublingMethodLocalZetaIntegrals
  unramifiedDoublingGL : GlobalTheory.Published.UnramifiedDoublingGL
  bernsteinZelevinskyFiniteness : GlobalTheory.Published.BernsteinZelevinskyFiniteness
  greenCuspidal : GlobalTheory.Published.GreenCuspidal
  weilRepresentationUnitaryPair : GlobalTheory.Published.WeilRepresentationUnitaryPair
  schurOrthogonalitySquareIntegrable : GlobalTheory.Published.SchurOrthogonalitySquareIntegrable
  scholzeWeinsteinB : GlobalTheory.Published.ScholzeWeinsteinB
  harishChandraAnalyticity : GlobalTheory.Published.HarishChandraAnalyticity
  discreteSeriesClassification : GlobalTheory.Published.DiscreteSeriesClassification
  cuspTraceClass : GlobalTheory.Published.CuspTraceClass
  dixmierMalliavinFactorisation : GlobalTheory.Published.DixmierMalliavinFactorisation
  flathFactorisation : GlobalTheory.Published.FlathFactorisation
  zelevinskyPolynomialRing : GlobalTheory.Published.ZelevinskyPolynomialRing
  heckeFunctionalEquationAbs : GlobalTheory.Published.HeckeFunctionalEquationAbs
  canonicalExtensionRankOne : GlobalTheory.Published.CanonicalExtensionRankOne
  siegelWeilUnitaryConvergent : GlobalTheory.Published.SiegelWeilUnitaryConvergent
  formalDegreeCompactDual : GlobalTheory.Published.FormalDegreeCompactDual
  cohomologicalCsdTempered : GlobalTheory.Published.CohomologicalCsdTempered
  heckeLAdicCharacter : GlobalTheory.Published.HeckeLAdicCharacter
  chebotarevDegreeOne : GlobalTheory.Published.ChebotarevDegreeOne
  galoisRepOfPolarizedCuspidal : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal
  baseChangeDefiniteUnitary : _root_.GlobalTheory.Published.BaseChangeDefiniteUnitaryGroup
  bhattScholzeCrystallineLattices : GlobalTheory.Published.BhattScholzeCrystallineLattices
  heckeLAdicCharacterAbove : GlobalTheory.Published.HeckeLAdicCharacterAbove
  landherr : GlobalTheory.Published.Landherr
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
  kudlaSplittingSplitUnitary : GlobalTheory.Published.KudlaSplittingSplitUnitary
  gLHoweDuality : GlobalTheory.Published.GLHoweDuality
  cuspDecayBound : GlobalTheory.Published.CuspDecayBound
  metaplecticRepresentation : GlobalTheory.Published.MetaplecticRepresentation
  bernsteinUnitaryProductIrreducible : GlobalTheory.Published.BernsteinUnitaryProductIrreducible
  borelCasselman : GlobalTheory.Published.BorelCasselman
  quadraticClassFieldTheory : GlobalTheory.Published.QuadraticClassFieldTheory
  rallisInnerProductConvergent : GlobalTheory.Published.RallisInnerProductConvergent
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
  unlinkedProductIrreducible : GlobalTheory.Published.UnlinkedProductIrreducible
  depthZeroJacquetInjective : GlobalTheory.Published.DepthZeroJacquetInjective
  fontaineBcris : GlobalTheory.Published.FontaineBcris
  automorphicFormsFiniteGL : GlobalTheory.Published.AutomorphicFormsFiniteGL
  jacquetShalika : GlobalTheory.Published.JacquetShalika
  regularAlgebraicPurity : GlobalTheory.Published.RegularAlgebraicPurity
  deRhamPotSemistable : GlobalTheory.Published.DeRhamPotSemistable
  localGlobalAboveL : GlobalTheory.Published.LocalGlobalAboveL
  heckeLAdicParameterAbove : GlobalTheory.Published.HeckeLAdicParameterAbove
  tateDualCrystalline : GlobalTheory.Published.TateDualCrystalline
  explZeta : GlobalTheory.Mem.An.ExplZeta
  explChi : GlobalTheory.Mem.An.ExplChi
  zeroCount : GlobalTheory.Mem.An.ZeroCount
  jutila : GlobalTheory.Mem.An.Jutila
  pageThm : GlobalTheory.Mem.An.PageThm
  tZRat : GlobalTheory.Mem.An.TZRat
  tZQuad : GlobalTheory.Mem.An.QuadraticHeckeZeroEstimates
  rayCharacterArtin : GlobalTheory.Published.RayCharacterArtin
  discreteSeriesUpqUnique : GlobalTheory.Published.DiscreteSeriesUpqUnique
  automorphicFormsFiniteUnitary : GlobalTheory.Published.AutomorphicFormsFiniteUnitary
  discreteSeriesCoefficientsCuspidal : GlobalTheory.Published.DiscreteSeriesCoefficientsCuspidal
  principalIdealSt : GlobalTheory.Published.PrincipalIdealSt
  poitouTateTotallyComplex : GlobalTheory.Published.PoitouTateTotallyComplex
  cohDimTwo : GlobalTheory.Published.CohDimTwo
  tameLocal : GlobalTheory.Published.TameLocal
  standardCosocleGL : GlobalTheory.Published.StandardCosocleGL
  genericUnitaryDualGL : GlobalTheory.Published.GenericUnitaryDualGL
  depthZeroWild : GlobalTheory.Published.DepthZeroWild
  depthZeroSupport : GlobalTheory.Published.DepthZeroSupport
  blochKatoLocal : GlobalTheory.Published.BlochKatoLocal
  localGlobalAboveLPst : GlobalTheory.Published.LocalGlobalAboveLPst
  poitouTateDuality : GlobalTheory.Published.PoitouTateDuality
  siegelKlingenDeligneRibet : GlobalTheory.Published.SiegelKlingenDeligneRibet
  heckeTateFunctionalEquation : GlobalTheory.Published.HeckeTateFunctionalEquation
  hilbertBlumenthal : GlobalTheory.Published.HilbertBlumenthal
  ellipticMainTheoremCM : GlobalTheory.Published.EllipticMainTheoremCM
  siegelSetUnitary : GlobalTheory.Published.SiegelSetUnitary
  langlandsSumMultiplicityOne : GlobalTheory.Published.LanglandsSumMultiplicityOne
  caraianiLocalGlobal : GlobalTheory.Published.CaraianiLocalGlobal
  algebraicCharacterWD : GlobalTheory.Published.AlgebraicCharacterWD
  clozelCohomological : GlobalTheory.Published.ClozelCohomological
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
  brauerDegreeZero : GlobalTheory.Published.BrauerDegreeZero
  chevalleyUnits : GlobalTheory.Published.ChevalleyUnits
  localConverseGL : GlobalTheory.Published.LocalConverseGL
  localLanglandsExists : GlobalTheory.Published.LocalLanglandsExists
  langlandsExhaustionGL : GlobalTheory.Published.LanglandsExhaustionGL
  depthZeroInduction : GlobalTheory.Published.DepthZeroInduction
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
  baseChangeIsobaric : _root_.GlobalTheory.Published.BaseChangeIsobaricTransfer
  poitouTateNormalised : GlobalTheory.Published.PoitouTateNormalised
  genericUnlinkedGL : GlobalTheory.Published.GenericUnlinkedGL
  gaussManinPeriods : GlobalTheory.Published.GaussManinPeriods
  siegelEisensteinSimplePole : _root_.GlobalTheory.Published.UnusedSlot72
  normalCompletionSt : GlobalTheory.Published.NormalCompletionSt
  weilSiegelOneVector : GlobalTheory.Published.WeilSiegelOneVector
  weylDimensionGL : GlobalTheory.Published.WeylDimensionGL
  unitaryFiniteCovolume : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], GlobalTheory.Published.UnitaryFiniteCovolume E
  chebotarevOpenNormal : GlobalTheory.Published.ChebotarevOpenNormal
  discreteSeriesFormalDegree : GlobalTheory.Published.DiscreteSeriesFormalDegree
  casselmanWallachAdm : GlobalTheory.Published.CasselmanWallachAdm
  casselmanWallachLift : GlobalTheory.Published.CasselmanWallachLift
  fontaineEtale : GlobalTheory.Published.FontaineEtale
  prasadVolumeSU : GlobalTheory.Published.PrasadVolumeSU
  tateCharPolySt : GlobalTheory.Published.TateCharPolySt
  rosatiTracePosSt : GlobalTheory.Published.RosatiTracePosSt
  howeDualityReal : GlobalTheory.Published.HoweDualityReal
  siegelWeilUnitaryConvergent2 : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent
  cheb : GlobalTheory.TwSys.Cheb
  dSInfChar : GlobalTheory.Dec.DSInfChar
  globalArtinReciprocity : GlobalTheory.Published.GlobalArtinReciprocity
  localFiniteness : ReciprocityTheory.Gal.LocalFiniteness
  localTateDuality : ReciprocityTheory.Gal.LocalTateDuality
  localEulerChar : ReciprocityTheory.Gal.LocalEulerChar
  globalFiniteness : ReciprocityTheory.Gal.GlobalFiniteness
  globalEulerChar : ReciprocityTheory.Gal.GlobalEulerChar
  unramifiedOrthogonality : ReciprocityTheory.Gal.UnramifiedOrthogonality
  greenbergWiles : ReciprocityTheory.Gal.GreenbergWiles
  discreteSeriesExists₂ : GlobalTheory.Mem.Vol.DiscreteSeriesExist
  fdeg₂ : GlobalTheory.Mem.Vol.FormalDegreeFormula₂
end GlobalTheory.Fc.S0
end



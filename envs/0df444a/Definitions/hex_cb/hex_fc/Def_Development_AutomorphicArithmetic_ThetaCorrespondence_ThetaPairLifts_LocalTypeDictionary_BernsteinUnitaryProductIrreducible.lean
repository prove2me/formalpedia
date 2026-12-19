-- Prove2me | Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:30:58.204585+00:00
-- url     : https://prove2.me/theorems/cbfccbe6-71e8-5c68-9dd2-3f187df24998
-- title:
--   Bernstein Unitary Product Irreducible
-- statement:
--   Definitions and structural lemmas for Bernstein Unitary Product Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/BernsteinUnitaryProductIrreducible.lean

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
namespace GlobalTheory.FunPr
structure ThetaLocalInputs : Prop where
  greenSeriesSt : GlobalTheory.Published.GreenSeriesSt
  linnik : GlobalTheory.Published.Linnik
  complexMultiplicationJSt : GlobalTheory.Published.ComplexMultiplicationJSt
  cuspidalMirabolic : GlobalTheory.Published.CuspidalMirabolic
  weylBranching : GlobalTheory.Published.WeylBranching
  bernsteinUnitaryProductIrreducible : GlobalTheory.Published.BernsteinUnitaryProductIrreducible
  zelevinskyPolynomialRing : GlobalTheory.Published.ZelevinskyPolynomialRing
  bernsteinZelevinskyFiniteness : GlobalTheory.Published.BernsteinZelevinskyFiniteness
  cuspTraceClass : GlobalTheory.Published.CuspTraceClass
  flathFactorisation : GlobalTheory.Published.FlathFactorisation
  weilSiegelFormulaUnitary : GlobalTheory.Published.WeilSiegelFormulaUnitary
  rallisInnerProductConvergent : GlobalTheory.Published.RallisInnerProductConvergent
  doublingMethod : _root_.GlobalTheory.Published.DoublingMethodLocalZetaIntegrals
  unramifiedDoublingGL : GlobalTheory.Published.UnramifiedDoublingGL
  hermitianLocalGlobal : GlobalTheory.Published.HermitianLocalGlobal
  quadraticClassFieldTheory : GlobalTheory.Published.QuadraticClassFieldTheory
  borelCasselman : GlobalTheory.Published.BorelCasselman
  radfordShufflePolynomial : GlobalTheory.Published.RadfordShufflePolynomial
  dixmierMalliavinFactorisation : GlobalTheory.Published.DixmierMalliavinFactorisation
  schurOrthogonalitySquareIntegrable : GlobalTheory.Published.SchurOrthogonalitySquareIntegrable
  heckeLPartialContinuation : GlobalTheory.Published.HeckeLPartialContinuation
  logDerOne : GlobalTheory.Mem.An.LogDerOne
  kFiniteVectorsUnitary : GlobalTheory.Published.KFiniteVectorsUnitary
  discreteSeriesLowestKType : GlobalTheory.Published.DiscreteSeriesLowestKType
  holomorphicDiscreteSeries : GlobalTheory.Published.HolomorphicDiscreteSeries
  gKGlobalisation : GlobalTheory.Published.GKGlobalisation
  cuspBounded : GlobalTheory.Published.CuspBounded
  strongApproxSU : GlobalTheory.Published.StrongApproxSU
  heckeLEntireAndNonzeroAtOne : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne
  realMetaplecticRepresentation : GlobalTheory.Published.RealMetaplecticRepresentation
  cuspDecayBound : GlobalTheory.Published.CuspDecayBound
  gLHoweDuality : GlobalTheory.Published.GLHoweDuality
  kudlaSplittingSplitUnitary : GlobalTheory.Published.KudlaSplittingSplitUnitary
  metaplecticRepresentation : GlobalTheory.Published.MetaplecticRepresentation
  harishChandraModules : GlobalTheory.Published.HarishChandraModules
  discreteSeriesCover : GlobalTheory.Published.DiscreteSeriesCover
  idealInvariantsOneOrbitSt : GlobalTheory.Published.IdealInvariantsOneOrbitSt
  hermitianHassePrinciple : GlobalTheory.Published.HermitianHassePrinciple
  stoneVonNeumann : GlobalTheory.Published.StoneVonNeumann
  discreteSeriesUpqExists : GlobalTheory.Published.DiscreteSeriesUpqExists
  formalDegreeCompactDual : GlobalTheory.Published.FormalDegreeCompactDual
  thetaRationalInvariance : GlobalTheory.Published.ThetaRationalInvariance
  discreteSeriesHermitianUnique : GlobalTheory.Published.DiscreteSeriesHermitianUnique
  discreteSeriesExists : GlobalTheory.Published.DiscreteSeriesExists
  harishChandraFinite : GlobalTheory.Published.HarishChandraFinite
  cuspRapidDecay : GlobalTheory.Published.CuspRapidDecay
  weilRepresentationUnitaryPair : GlobalTheory.Published.WeilRepresentationUnitaryPair
  discreteSeriesCoverExists : GlobalTheory.Published.DiscreteSeriesCoverExists
  cuspDecaySobolev : GlobalTheory.Published.CuspDecaySobolev
  casselmanWallach : GlobalTheory.Published.CasselmanWallach
  howeDualityReal : GlobalTheory.Published.HoweDualityReal
  siegelSetUnitary : GlobalTheory.Published.SiegelSetUnitary
  weilRepresentationExists : GlobalTheory.Published.WeilRepresentationExists
end GlobalTheory.FunPr
end



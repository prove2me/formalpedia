-- Prove2me | Definitions.hex_fc.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpan
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:25.055439+00:00
-- url     : https://prove2.me/theorems/fc3c7790-5194-5dd0-8125-ab42bd6381ed
-- title:
--   Compact Whittaker Mem Spherical Span
-- statement:
--   Definitions and structural lemmas for Compact Whittaker Mem Spherical Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactWhittakerMemSphericalSpan.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_91.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierSchwartzBruhatPlaneStatement
import Definitions.hex_9e.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerLowerLeftNonzeroStatement
import Definitions.hex_71.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerUpperTriangularCaseStatement
import Definitions.hex_02.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableTwistedSectionLineStatement
import Definitions.hex_14.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensityStatement
import Definitions.hex_ef.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatPlaneRightTranslateStatement
import Definitions.hex_8f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIndicatorSchwartzBruhatStatement
import Definitions.hex_61.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatPlaneCosetSpanStatement
import Definitions.hex_85.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSetEqLatticePreimageStatement
import Definitions.hex_f4.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnulusCosetDecompositionStatement
import Definitions.hex_b0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIndicatorUnitScalingStatement
import Definitions.hex_d3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLatticeIntegralGL2InvariantStatement
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerLeftUnipotentStatement
import Definitions.hex_5d.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLatticeTorusFormulaStatement
import Definitions.hex_8a.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterAnnulusIntegralStatement
import Definitions.hex_59.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurPolynomialGL2SumStatement
import Definitions.hex_6b.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusHalfUniformizerPowerStatement
import Theorems.hex_89.hex_6b.Thm_GlobalTheory_CompanionTheory_DualHol_TemperedBoundGL2_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
namespace GlobalTheory.CompanionTheory.WS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
abbrev Sp (χ : AddChar F Circle) (c₁ c₂ : Fˣ →* ℂˣ) : Submodule ℂ (GL (Fin 2) F → ℂ) :=
  Submodule.span ℂ {f : GL (Fin 2) F → ℂ | ∃ h : GL (Fin 2) F, f = fun g =>
    Spherical.sphericalWhittaker (Circle.coeHom.compAddChar χ) ![c₁ (unifUnit F), c₂ (unifUnit F)] (g * h)}
end GlobalTheory.CompanionTheory.WS



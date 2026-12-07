-- Prove2me | Definitions.hex_e6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionLocalBoundContinuous
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionLocalBoundContinuous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:26:15.829628+00:00
-- url     : https://prove2.me/theorems/e6a85fd0-c832-53d1-abf2-b33fb4b9c1ed
-- title:
--   Real Weil Action Local Bound Continuous
-- statement:
--   Definitions and structural lemmas for Real Weil Action Local Bound Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionLocalBoundContinuous.lean

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_45.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormulaStatement
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.ArchDecay
def wG (g : GL (Fin 2) ℝ) : ℂ := (g.val 1 1 : ℂ) + Complex.I * (g.val 1 0 : ℂ)
def tauG (g : GL (Fin 2) ℝ) : ℂ := ((g.val 0 1 : ℂ) + Complex.I * (g.val 0 0 : ℂ)) / wG g
def preG (n : ℤ) (t : ℝ) (g : GL (Fin 2) ℝ) : ℂ :=
  (((g.val).det : ℝ) : ℂ) ^ (Complex.I * t) * ((Real.sqrt (g.val).det : ℝ) : ℂ) *
    ((Real.sqrt (g.val).det : ℝ) : ℂ) ^ n.natAbs * wG g ^ (-((n.natAbs + 1 : ℕ) : ℤ))
def monoX (n : ℤ) (x : ℂ) : ℂ :=
  if 0 ≤ n then (starRingEnd ℂ) x ^ n.natAbs else x ^ n.natAbs
end GlobalTheory.CompanionTheory.ArchDecay



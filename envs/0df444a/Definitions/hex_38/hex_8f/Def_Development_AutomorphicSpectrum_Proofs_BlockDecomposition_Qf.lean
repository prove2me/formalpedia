-- Prove2me | Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:37.918471+00:00
-- url     : https://prove2.me/theorems/388f0fbf-1b5d-5080-b481-c5c1623e5c1b
-- title:
--   Qf
-- statement:
--   Definitions and structural lemmas for Qf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Qf.lean

import Mathlib
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.LR Ad3.LR.DTr
namespace GlobalTheory.CompanionTheory.DInt2
def al (h : M22) : ℂ := (h 0 0 : ℂ) + (h 1 0 : ℂ) * Complex.I
def be (h : M22) : ℂ := (h 0 1 : ℂ) + (h 1 1 : ℂ) * Complex.I
def dd (h X : M22) : ℝ := X 0 0 * h 1 1 + h 0 0 * X 1 1 - X 0 1 * h 1 0 - h 0 1 * X 1 0
def uu (h : M22) : ℝ := (Matrix.of h).det / ‖al h‖ ^ 2
def tt (h : M22) : ℂ := (((Matrix.of h).det : ℝ) : ℂ) / al h ^ 2
def rho (c d : Fin 2) (h : M22) : ℂ := al (rpol c d h) / al h
def kap (a b : Fin 2) : ℂ := (if b = 0 then 1 else Complex.I) * (if a = 0 then -Complex.I else 1)
def ell (k : ℕ) (h X : M22) : ℂ :=
  ((k : ℂ) - 1) * (dd h X : ℂ) / (((Matrix.of h).det : ℝ) : ℂ) + (1 - 2 * (k : ℂ)) * al X / al h +
    2 * Real.pi * Complex.I * (be X * al h - be h * al X) / al h ^ 2
def Qf (k : ℕ) (v : ℂ) (c d : Fin 2) (h : M22) : ℂ :=
  (if c = d then v - 2 - ((k : ℂ) - 1) else 0) + (2 * (k : ℂ) - 1) * rho c d h -
    2 * Real.pi * Complex.I * kap c d * tt h
end GlobalTheory.CompanionTheory.DInt2



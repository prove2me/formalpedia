-- Prove2me | Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T04:41:22.686163+00:00
-- url     : https://prove2.me/theorems/01bc5e7d-3286-5b24-8a64-ce7b4bebdc86
-- title:
--   Expansion Site Zero Induction
-- statement:
--   Definitions and structural lemmas for Expansion Site Zero Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
def SmoothOn (f : ℂ → ℂ) : Prop := ∀ n : ℕ, ContDiffOn ℝ n f {t | t ≠ 0}
section Num
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} {S : Type} [Fintype S] [DecidableEq S]
def IsNum (N : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) : Prop :=
  ∀ a b, ∃ q : ℂ, N a b = algebraMap ℂ (Pr (RadSp k r z z' π π')) q
end Num
section Slots
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
end Slots
end Formalism.FourierDecayAlt.P.CutSE



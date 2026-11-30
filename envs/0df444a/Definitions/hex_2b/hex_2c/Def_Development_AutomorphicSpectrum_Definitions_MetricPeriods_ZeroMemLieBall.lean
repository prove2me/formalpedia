-- Prove2me | Definitions.hex_2b.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ZeroMemLieBall
-- name    : Development_AutomorphicSpectrum_Definitions_MetricPeriods_ZeroMemLieBall
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:05:56.525263+00:00
-- url     : https://prove2.me/theorems/2b2ca830-f96c-5dbf-97b1-cf0e1222e940
-- title:
--   Zero Mem Lie Ball
-- statement:
--   Definitions and structural lemmas for Zero Mem Lie Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/ZeroMemLieBall.lean

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.abelian₂
open MeasureTheory GlobalTheory.SUVol
open scoped ENNReal
variable {ι : Type} {r : ℕ}
def sBall (H : ι → Matrix (Fin r) (Fin r) ℂ) (η : ℝ) : Set (suGrp H) :=
  {g | ∀ i a b, ‖((g.1 i : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) a b - (if a = b then 1 else 0)‖ ≤ η}
def lieBall (H : ι → Matrix (Fin r) (Fin r) ℂ) (ρ : ℝ) : Set (suLie H) := {X | ∀ i a b, ‖X.1 i a b‖ ≤ ρ}
def expSet {H : ι → Matrix (Fin r) (Fin r) ℂ} (A : Set (suLie H)) : Set (suGrp H) :=
  {g | ∃ X ∈ A, ∀ i, ((g.1 i : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = NormedSpace.exp (X.1 i)}
def trVol [Fintype ι] {H : ι → Matrix (Fin r) (Fin r) ℂ} {n : ℕ} (b : Module.Basis (Fin n) ℝ (suLie H))
    (A : Set (suLie H)) : ℝ≥0∞ :=
  ENNReal.ofReal √|(Matrix.of fun k l => trForm (b k).1 (b l).1).det| * volume (b.equivFun '' A)
def CoordMeas {H : ι → Matrix (Fin r) (Fin r) ℂ} {n : ℕ} (b : Module.Basis (Fin n) ℝ (suLie H))
    (A : Set (suLie H)) : Prop := MeasurableSet (b.equivFun '' A)
def IsSignMat (J : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∃ e : Fin r → ℂ, (∀ a, e a = 1 ∨ e a = -1) ∧ J = Matrix.diagonal e
end GlobalTheory.CompanionTheory.Ar.abelian₂



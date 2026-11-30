-- Prove2me | Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:50:56.710606+00:00
-- url     : https://prove2.me/theorems/2b200a1b-0f48-5aca-9a38-f5ba9a0f70c1
-- title:
--   SGauge Cd Pf B
-- statement:
--   Definitions and structural lemmas for SGauge Cd Pf B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeCdPfB.lean

import Definitions.hex_fb.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensPf
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Formalism.MainNotions.S.Gauge
variable {n : ℕ}
def l1B (ε : Fin n → Bool) (r : ℝ) : Set (EL ε) := {t | ∑ i, ∑ j, ‖linT ε t i j‖ < r}
def L1BallDensity (ε : Fin n → Bool) : Prop :=
  Tendsto (fun r : ℝ => Formalism.REAL.muG ε (expC ε '' l1B ε r) / volume (l1B ε r)) (𝓝[>] (0 : ℝ))
    (𝓝 (ENNReal.ofReal (gaugeU ε)))
def L1BallMeasurable (ε : Fin n → Bool) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, r ≤ s → MeasurableSet (expC ε '' l1B ε r)
def LamVol {P Q : ℕ} (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n) : Prop :=
  (∀ i, ε (e (Sum.inl i)) = true) → (∀ j, ε (e (Sum.inr j)) = false) →
    ∀ lam : Measure (Formalism.BasicNotions.lieU P Q), Formalism.BasicNotions.IsOmegaLeb lam → ∀ r : ℝ,
      lam (Formalism.BasicNotions.ballU P Q r) = volume (l1B ε r)
def SetEq {P Q : ℕ} (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n) : Prop :=
  (∀ i, ε (e (Sum.inl i)) = true) → (∀ j, ε (e (Sum.inr j)) = false) → ∀ r : ℝ,
    {g : Formalism.BasicNotions.UpqT P Q | ∃ a ∈ expC ε '' l1B ε r, umat a = Matrix.reindex e e (Formalism.BasicNotions.UpqT.mat g)} =
      {g | ∃ X ∈ Formalism.BasicNotions.ballU P Q r,
        Formalism.BasicNotions.UpqT.mat g = NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)}
def UpqIn {P Q : ℕ} (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n) : Prop :=
  (∀ i, ε (e (Sum.inl i)) = true) → (∀ j, ε (e (Sum.inr j)) = false) →
    ∀ g : Formalism.BasicNotions.UpqT P Q, ∃ a : Formalism.REAL.UJ ε, umat a = Matrix.reindex e e (Formalism.BasicNotions.UpqT.mat g)
end Formalism.MainNotions.S.Gauge



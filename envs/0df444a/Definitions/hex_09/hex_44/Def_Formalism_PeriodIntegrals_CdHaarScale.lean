-- Prove2me | Definitions.hex_09.hex_44.Def_Formalism_PeriodIntegrals_CdHaarScale
-- name    : Formalism_PeriodIntegrals_CdHaarScale
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-24T12:09:19.503644+00:00
-- url     : https://prove2.me/theorems/0944f1d6-4f5b-48a0-85e5-839bd9b56c17
-- title:
--   Cd Haar Scale
-- statement:
--   Definitions and structural lemmas for Cd Haar Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/CdHaarScale.lean

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace PI.CdHaarScale
abbrev umat {n : ℕ} {ε : Fin n → Bool} (g : Formalism.REAL.UJ ε) : Matrix (Fin n) (Fin n) ℂ :=
  ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
def CdTieAt (cd : Formalism.BasicNotions.CDHaar) (n : ℕ) (ε : Fin n → Bool) (c : NNReal) : Prop :=
  ∀ (P Q : ℕ) (e : Fin P ⊕ Fin Q ≃ Fin n),
    (∀ i, ε (e (Sum.inl i)) = true) → (∀ j, ε (e (Sum.inr j)) = false) →
    ∀ A : Set (Formalism.REAL.UJ ε), MeasurableSet A →
      ((c : ENNReal) • Formalism.REAL.muG ε) A =
        cd.cd P Q {g | ∃ a ∈ A, umat a = Matrix.reindex e e (Formalism.BasicNotions.UpqT.mat g)}
end PI.CdHaarScale
namespace PI
def CdHaarScale : Prop :=
  ∀ (cd : Formalism.BasicNotions.CDHaar) (n : ℕ) (ε : Fin n → Bool), ∃ c : NNReal, 0 < c ∧ PI.CdHaarScale.CdTieAt cd n ε c
end PI



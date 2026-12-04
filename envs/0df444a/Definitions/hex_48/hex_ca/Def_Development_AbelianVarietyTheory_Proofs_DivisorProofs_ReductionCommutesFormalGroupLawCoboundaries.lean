-- Prove2me | Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionCommutesFormalGroupLawCoboundaries
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionCommutesFormalGroupLawCoboundaries
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T22:30:32.384346+00:00
-- url     : https://prove2.me/theorems/48cac84d-bb4d-51ce-b0b4-88952524d1c0
-- title:
--   Reduction Commutes Formal Group Law Coboundaries
-- statement:
--   Definitions and structural lemmas for Reduction Commutes Formal Group Law Coboundaries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionCommutesFormalGroupLawCoboundaries.lean

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_f4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
namespace GlobalTheory.Katz.RedCob
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {σ τ : Type} {d : ℕ}
def Pt (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] {σ τ : Type}
    (u : σ → MvPowerSeries τ (Fr p k)) (u' : σ → MvPowerSeries τ k) : Prop :=
  (∀ i, constantCoeff (u i) = 0) ∧ ∀ i, Red p (u i) (u' i)
variable [PerfectRing k p]
end GlobalTheory.Katz.RedCob



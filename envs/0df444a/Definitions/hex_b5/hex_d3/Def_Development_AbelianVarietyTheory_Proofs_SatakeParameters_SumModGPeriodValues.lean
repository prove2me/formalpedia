-- Prove2me | Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:52:12.380859+00:00
-- url     : https://prove2.me/theorems/b5d34aeb-47f3-56e8-92b4-92f902076f72
-- title:
--   Sum Mod GPeriod Values
-- statement:
--   Definitions and structural lemmas for Sum Mod GPeriod Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumModGPeriodValues.lean

import Mathlib
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingAffineLinearMapAddEqAddFrM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PadicUnfold.Period
open Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.UnfoldedLatticeData
def extZero {k : Type} [CommRing k] {n' n : ℕ} (c' c : ℕ) (y : (Fin n' → k) →ₗ[k] (Fin n → k)) :
    (Fin (n' + c') → k) →ₗ[k] (Fin (n + c) → k) :=
  Matrix.toLin' (Matrix.of fun (l : Fin (n + c)) (s : Fin (n' + c')) =>
    if hs : s.1 < n' then
      (if hl : l.1 < n then y (Pi.single ⟨s.1, hs⟩ 1) ⟨l.1, hl⟩ else 0) else 0)
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.PadicUnfold.Period



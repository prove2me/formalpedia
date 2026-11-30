-- Prove2me | Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceSymmetricFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceSymmetricFamily
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:10:37.45901+00:00
-- url     : https://prove2.me/theorems/691ebc21-502d-4f1f-971d-6343c0cf14ba
-- title:
--   Quasiperiodic Difference Symmetric Family
-- statement:
--   Definitions and structural lemmas for Quasiperiodic Difference Symmetric Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiperiodicDifferenceSymmetricFamily.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_64.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBaseStatement
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicFourierExpansionStatement
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocalStatement
import Definitions.hex_c9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOneStatement
import Definitions.hex_7d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceHolomorphicStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_04.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormLeTsumOfCubeFourierCoeffLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.CocycleCore
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
def kc (h : Fin g → Pt E g → ℂ) (τ : E → Matrix (Fin g) (Fin g) ℂ)
    (κ : (n : Fin g → ℤ) → n ≠ 0 → Fin g) (n : Fin g → ℤ) (b : E) : ℂ :=
  if hn : n = 0 then 0 else
    coef (h (κ n hn)) n b / (ch n (per (τ b) (Pi.single (Sum.inl (κ n hn)) (1 : ℝ))) - 1)
end GlobalTheory.CocycleCore



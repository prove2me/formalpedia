-- Prove2me | Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:23:12.250288+00:00
-- url     : https://prove2.me/theorems/204a82a5-bb2d-4900-a884-24f71e3ef3f4
-- title:
--   Ch Single
-- statement:
--   Definitions and structural lemmas for Ch Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChSingle.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real
noncomputable section
namespace GlobalTheory.FamilyFourier
def ch {g : ℕ} (n : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  cexp (2 * π * I * ∑ i, (n i : ℂ) * z i)
def coef {E : Type} {g : ℕ} (h : Pt E g → ℂ) (n : Fin g → ℤ) (b : E) : ℂ :=
  ∫ x in Set.Icc (0 : Fin g → ℝ) 1, h (b, fun i => (x i : ℂ)) *
    cexp (-(2 * π * I) * ∑ i, (n i : ℂ) * (x i : ℂ))
end GlobalTheory.FamilyFourier



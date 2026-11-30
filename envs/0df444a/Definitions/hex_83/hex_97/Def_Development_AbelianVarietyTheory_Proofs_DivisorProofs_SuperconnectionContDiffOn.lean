-- Prove2me | Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:51.376109+00:00
-- url     : https://prove2.me/theorems/83977af4-0645-5c3e-83b7-d19704bd44f1
-- title:
--   Superconnection Cont Diff On
-- statement:
--   Definitions and structural lemmas for Superconnection Cont Diff On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsionForm.SuperconnSmooth
section Generic
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
end Generic
section Deriv
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {U : Set V}
end Deriv
end GlobalTheory.TorsionForm.SuperconnSmooth
namespace GlobalTheory.TorsionForm.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
end GlobalTheory.TorsionForm.SuperconnSmooth
namespace GlobalTheory.TorsionForm.SuperconnSmooth
end GlobalTheory.TorsionForm.SuperconnSmooth



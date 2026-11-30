-- Prove2me | Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T19:50:30.024383+00:00
-- url     : https://prove2.me/theorems/b9adb31b-ab0d-5868-a660-12025f05ed7a
-- title:
--   Nilpotent Measure Recursion
-- statement:
--   Definitions and structural lemmas for Nilpotent Measure Recursion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/NilpotentMeasureRecursion.lean

import Mathlib
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge Formalism.L2.SG.HidaSetting
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
namespace Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)
abbrev Mv (g : HI I) (v : InfinitePlace I.F) : Matrix (Fin I.n) (Fin I.n) ℂ := (hmI I g).map (thI I v)
def Acond {r : ℕ} (e : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E) (M : Matrix (Fin I.n) (Fin I.n) ℂ)
    (v : InfinitePlace I.F) : Prop :=
  (∀ a : Fin r, (M - 1) *ᵥ phV I v (e a) ∈
      Submodule.span ℂ ((fun c => phV I v (e c)) '' {c | c.1 < a.1})) ∧
    (M - 1) *ᵥ phV I v z ∈ Submodule.span ℂ ((fun c => phV I v (e c)) '' {c | c.1 < r}) ∧
    ∀ u, (∀ a, Bv I v (phV I v (e a)) u = 0) →
      (M - 1) *ᵥ u ∈ Submodule.span ℂ ((fun c => phV I v (e c)) '' {c | c.1 < r})
end Formalism.L2.SG.Pf.MeasInfW



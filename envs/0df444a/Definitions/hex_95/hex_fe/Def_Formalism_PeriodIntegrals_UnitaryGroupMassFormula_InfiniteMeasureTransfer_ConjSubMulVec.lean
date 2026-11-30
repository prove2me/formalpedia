-- Prove2me | Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:53.579627+00:00
-- url     : https://prove2.me/theorems/95fe3ef5-c1b3-5a21-9aa9-2fa756e725eb
-- title:
--   Conj Sub Mul Vec
-- statement:
--   Definitions and structural lemmas for Conj Sub Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean

import Mathlib
import Definitions.hex_bc.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasureIsomorphismAtInfinity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
namespace Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)
def thV (v : InfinitePlace I.F) (w : Fin I.n → TI I) : Fin I.n → ℂ := fun i => thI I v (w i)
def phV (v : InfinitePlace I.F) (x : Fin I.n → I.E) : Fin I.n → ℂ := fun i => I.φ v (x i)
def Bv (v : InfinitePlace I.F) (a b : Fin I.n → ℂ) : ℂ := ∑ i, ∑ j, star (a i) * I.φ v (I.J i j) * b j
end Formalism.L2.SG.Pf.MeasInfW



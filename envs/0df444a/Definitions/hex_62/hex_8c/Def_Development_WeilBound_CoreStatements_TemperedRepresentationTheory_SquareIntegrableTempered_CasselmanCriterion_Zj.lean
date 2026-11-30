-- Prove2me | Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:09:30.934574+00:00
-- url     : https://prove2.me/theorems/628c7c83-f31b-5bfd-bc48-33fd221aa8ff
-- title:
--   Zj
-- statement:
--   Definitions and structural lemmas for Zj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/SquareIntegrableTempered/CasselmanCriterion/Zj.lean

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
namespace Zl.JC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def zj {h : ℕ} (d : Fin h → ℕ) (t : kˣ) (j : Fin h) : Levi k (fun a => Fin (d a)) :=
  fun a => if a ≤ j then Matrix.GeneralLinearGroup.scalar (Fin (d a)) t else 1
def blockIdx {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N) (i : Fin N) : Fin h :=
  ((stdBlocks d hd).symm i).1
end Zl.JC
end



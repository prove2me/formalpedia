-- Prove2me | Definitions.hex_7b.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Translate
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Translate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:39:51.954926+00:00
-- url     : https://prove2.me/theorems/7b8cdffb-c332-50a4-ad54-03618d172024
-- title:
--   Translate
-- statement:
--   Definitions and structural lemmas for Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/Translate.lean

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier GlobalTheory.SplitWeil
namespace PositivityTheory.RgUd.CellA
section General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N) {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W)
end General
section Two
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Two
end PositivityTheory.RgUd.CellA



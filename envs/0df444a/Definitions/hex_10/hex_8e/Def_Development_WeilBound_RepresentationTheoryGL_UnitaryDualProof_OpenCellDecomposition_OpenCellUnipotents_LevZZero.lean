-- Prove2me | Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:29:30.859131+00:00
-- url     : https://prove2.me/theorems/108e31b5-aafe-4968-86d8-3369fd03e9d0
-- title:
--   Lev ZZero
-- statement:
--   Definitions and structural lemmas for Lev ZZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellUnipotents/LevZZero.lean

import Mathlib
import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
namespace PositivityTheory.RgUd.CellA
abbrev dd (r m : ℕ) : Fin 2 → ℕ := ![r, m]
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def levZ (r m : ℕ) (z : kˣ) : Levi k (fun a => Fin (dd r m a)) :=
  fun a => if a = 0 then 1 else GeneralLinearGroup.scalar (Fin (dd r m a)) z
end PositivityTheory.RgUd.CellA



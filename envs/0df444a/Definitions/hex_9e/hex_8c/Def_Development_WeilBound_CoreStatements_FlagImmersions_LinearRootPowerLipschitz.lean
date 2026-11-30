-- Prove2me | Definitions.hex_9e.hex_8c.Def_Development_WeilBound_CoreStatements_FlagImmersions_LinearRootPowerLipschitz
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_LinearRootPowerLipschitz
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:31:28.385356+00:00
-- url     : https://prove2.me/theorems/9e8c468c-fe4a-472b-88a5-ea62d59aa7ee
-- title:
--   Linear Root Power Lipschitz
-- statement:
--   Definitions and structural lemmas for Linear Root Power Lipschitz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/LinearRootPowerLipschitz.lean

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_2c.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_MapProdLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
namespace RootFieldNumerics.Pc
def linCoef {Ψ : Type} {N : ℕ} (lam : Wt Ψ N) (s : ℝ) : Option (Ψ × Fin N) → ℝ
  | none => s
  | some x => -lam x.1 x.2
end RootFieldNumerics.Pc



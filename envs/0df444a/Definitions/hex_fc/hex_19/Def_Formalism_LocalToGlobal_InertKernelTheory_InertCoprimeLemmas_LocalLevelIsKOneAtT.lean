-- Prove2me | Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:59:22.306419+00:00
-- url     : https://prove2.me/theorems/fc195266-9e25-59e5-be41-23fdbbbc50dd
-- title:
--   Local Level Is KOne At T
-- statement:
--   Definitions and structural lemmas for Local Level Is KOne At T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
namespace Formalism.L2.KerInert.Loc
section Res
variable {ι κ R : Type} [CommRing R]
def resFam (f : κ → ι) (i : ι) : MvPowerSeries κ R := by
  classical exact if h : ∃ k, f k = i then MvPowerSeries.X h.choose else 0
end Res
variable {p : ℕ} [Fact p.Prime]
end Formalism.L2.KerInert.Loc
namespace Formalism.L2.KerInert
open Formalism.L2.KerInert.Loc Formalism.L2.G.Pend
end Formalism.L2.KerInert



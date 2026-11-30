-- Prove2me | Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerG2
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerG2
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:11:33.883605+00:00
-- url     : https://prove2.me/theorems/cdb7624d-dcf1-420e-9642-8d171e925972
-- title:
--   Folner G2
-- statement:
--   Definitions and structural lemmas for Folner G2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FolnerG2.lean

import Mathlib
import Definitions.hex_54.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerS2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal Pointwise
namespace Formalism.L2.S.Pv.FolnerG
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW PI.QuotSetU.UnitaryGroupMassFormula.ModW PI.QuotSetU.UnitaryGroupMassFormula.ModW.MG
  Formalism.L2.S.Pv.FolnerAbs Formalism.L2.SG.Pf.EnergyAbs Formalism.L2.S.Pv.FolnerS
variable {k r : ℕ} {ι : Type} [Fintype ι] (z : ι → Fin (2 * r + k + 1) → ℂ)
def SP : Set (ι → GH k r) := {s | ∀ v, s v ∈ Sg k r (z v)}
def CP : Set (ι → GH k r) := {s | ∀ v, s v ∈ Cg k r (z v)}
def fP (s : ι → GH k r) : ℝ := ∑ v, fG k r (z v) (s v)
variable {z}
end Formalism.L2.S.Pv.FolnerG



-- Prove2me | Definitions.hex_98.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_IsFolnerOfEquiv
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_IsFolnerOfEquiv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:22:47.439089+00:00
-- url     : https://prove2.me/theorems/98187cb6-1e50-43f2-abf9-3380da63b58f
-- title:
--   Is Folner Of Equiv
-- statement:
--   Definitions and structural lemmas for Is Folner Of Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/IsFolnerOfEquiv.lean

import Mathlib
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
namespace Formalism.L2.S.Pv.FolnerT
open Formalism.L2.SG.Pf.EnergyAbs
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
end Formalism.L2.S.Pv.FolnerT



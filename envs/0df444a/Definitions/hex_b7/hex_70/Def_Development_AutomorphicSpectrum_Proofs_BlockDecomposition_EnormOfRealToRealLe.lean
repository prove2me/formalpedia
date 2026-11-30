-- Prove2me | Definitions.hex_b7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnormOfRealToRealLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnormOfRealToRealLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T18:30:37.167149+00:00
-- url     : https://prove2.me/theorems/b7704df8-67b8-5513-b1be-133aebd51617
-- title:
--   Enorm Of Real To Real Le
-- statement:
--   Definitions and structural lemmas for Enorm Of Real To Real Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.QuotStageInt
section Norm
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G]
variable [MeasurableSpace G] [BorelSpace G]
end Norm
section Count
end Count
section PiLocalization₂
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {T : Subgroup G} {μT : Measure T} [μT.IsMulLeftInvariant] [SFinite μT] [μT.IsInvInvariant]
end PiLocalization₂
section Fubini
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
end Fubini
end GlobalTheory.CompanionTheory.QuotStageInt



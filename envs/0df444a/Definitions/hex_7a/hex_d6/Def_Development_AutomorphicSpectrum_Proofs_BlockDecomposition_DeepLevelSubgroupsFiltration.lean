-- Prove2me | Definitions.hex_7a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepLevelSubgroupsFiltration
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepLevelSubgroupsFiltration
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:23.162437+00:00
-- url     : https://prove2.me/theorems/7ad687f1-4600-5f9c-812e-e76aeb4a0579
-- title:
--   Deep Level Subgroups Filtration
-- statement:
--   Definitions and structural lemmas for Deep Level Subgroups Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeepLevelSubgroupsFiltration.lean

import Mathlib
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel
namespace GlobalTheory.CompanionTheory.KmPow
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.KmPow



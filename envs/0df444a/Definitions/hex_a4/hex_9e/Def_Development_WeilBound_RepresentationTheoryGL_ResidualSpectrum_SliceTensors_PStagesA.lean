-- Prove2me | Definitions.hex_a4.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesA
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T17:06:35.234044+00:00
-- url     : https://prove2.me/theorems/a49e915e-ad6a-549a-a424-bf8a1b75d947
-- title:
--   PStages A
-- statement:
--   Definitions and structural lemmas for PStages A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PStagesA.lean

import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_7f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipLevIntegral
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
namespace PositivityTheory.Rg.Rs.InductionInStages
variable {R : Type} [CommRing R] {a d₁ d₂ r s : ℕ}
end PositivityTheory.Rg.Rs.InductionInStages
end



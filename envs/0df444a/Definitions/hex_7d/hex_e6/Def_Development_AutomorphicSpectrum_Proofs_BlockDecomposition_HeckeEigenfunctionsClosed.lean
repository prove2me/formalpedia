-- Prove2me | Definitions.hex_7d.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenfunctionsClosed
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenfunctionsClosed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:08:39.708552+00:00
-- url     : https://prove2.me/theorems/7de64fb9-de09-5f03-8798-181ea8f7fa91
-- title:
--   Hecke Eigenfunctions Closed
-- statement:
--   Definitions and structural lemmas for Hecke Eigenfunctions Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeEigenfunctionsClosed.lean

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.LFun Formalism.UG Formalism.L2.Host PositivityTheory.jumpWindows
namespace GlobalTheory.CompanionTheory.HeckeEigenspaces
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end GlobalTheory.CompanionTheory.HeckeEigenspaces



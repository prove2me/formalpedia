-- Prove2me | Definitions.hex_d2.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlocksExponent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeltaBlocksExponent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T03:07:20.653869+00:00
-- url     : https://prove2.me/theorems/d29f27a4-faa2-5a75-9e04-d19d9eff40ab
-- title:
--   Delta Blocks Exponent
-- statement:
--   Definitions and structural lemmas for Delta Blocks Exponent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DeltaBlocksExponent.lean

import Mathlib
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_c7.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardResidueEqQV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.CuspRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.DlBridgeAt
end GlobalTheory.CompanionTheory.DlBridgeAt
end



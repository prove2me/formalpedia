-- Prove2me | Definitions.hex_0f.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpectralTraceOfModelAlgebra
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpectralTraceOfModelAlgebra
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:06:11.916098+00:00
-- url     : https://prove2.me/theorems/0ff8e761-ccda-58d4-b0a3-b95ee0160a24
-- title:
--   Spectral Trace Of Model Algebra
-- statement:
--   Definitions and structural lemmas for Spectral Trace Of Model Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpectralTraceOfModelAlgebra.lean

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.SpecModel
end GlobalTheory.CompanionTheory.SpecModel
end



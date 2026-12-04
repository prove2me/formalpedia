-- Prove2me | Definitions.hex_57.hex_f9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsBumpFourier
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsBumpFourier
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:56:00.09346+00:00
-- url     : https://prove2.me/theorems/57f9e0fa-4507-5ec6-88ea-5c09a80f7f84
-- title:
--   Exists Bump Fourier
-- statement:
--   Definitions and structural lemmas for Exists Bump Fourier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/ExistsBumpFourier.lean

import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_47.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Integr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal FourierTransform ContDiff RealInnerProductSpace
end PositivityTheory.SiegelWeilFormula.GReal



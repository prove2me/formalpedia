-- Prove2me | Definitions.hex_70.hex_c7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFell
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFell
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:28:00.793162+00:00
-- url     : https://prove2.me/theorems/70c71160-bf36-5d4c-a66e-c225e4aa3d90
-- title:
--   Pf Fell
-- statement:
--   Definitions and structural lemmas for Pf Fell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFell.lean

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
namespace UpperTheory.Esk.EllipticFixedPointTerms
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I]
end UpperTheory.Esk.EllipticFixedPointTerms
namespace UpperTheory.Esk
open EllipticFixedPointTerms
end UpperTheory.Esk
end



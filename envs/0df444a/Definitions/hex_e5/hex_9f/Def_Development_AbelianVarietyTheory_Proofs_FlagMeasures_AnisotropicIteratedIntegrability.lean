-- Prove2me | Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrability
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrability
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:54:21.844975+00:00
-- url     : https://prove2.me/theorems/e59fa96b-20b8-5f25-911c-11765cbeb669
-- title:
--   Anisotropic Iterated Integrability
-- statement:
--   Definitions and structural lemmas for Anisotropic Iterated Integrability, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicIteratedIntegrability.lean

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvarianceStatement
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuousStatement
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugationStatement
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Per.FJConv
end GlobalTheory.Per.FJConv



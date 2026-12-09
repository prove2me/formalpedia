-- Prove2me | Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelParabolicConjInvTranspose
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelParabolicConjInvTranspose
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T18:54:49.530054+00:00
-- url     : https://prove2.me/theorems/69f81dae-ec06-54c2-a2ee-4dcb74592455
-- title:
--   Exists Siegel Parabolic Conj Inv Transpose
-- statement:
--   Definitions and structural lemmas for Exists Siegel Parabolic Conj Inv Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelParabolicConjInvTranspose.lean

import Mathlib
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLEpsPairMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SiegelTransposeInverse
open GlobalTheory.Doubling
end GlobalTheory.SiegelTransposeInverse



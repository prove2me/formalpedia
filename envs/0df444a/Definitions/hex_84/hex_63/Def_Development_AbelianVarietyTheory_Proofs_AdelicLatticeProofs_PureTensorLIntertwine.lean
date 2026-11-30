-- Prove2me | Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:04:46.467487+00:00
-- url     : https://prove2.me/theorems/846357f2-f5ee-554d-bf9f-e6ab5c0bf353
-- title:
--   Pure Tensor LIntertwine
-- statement:
--   Definitions and structural lemmas for Pure Tensor LIntertwine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PureTensorLIntertwine.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.OrientedHeis
end



-- Prove2me | Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentFiniteAdelesIffFrameUnipotentRadi
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentFiniteAdelesIffFrameUnipotentRadi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:46:20.882522+00:00
-- url     : https://prove2.me/theorems/217f74f0-fcd6-52cd-8137-fe568fbe0c3c
-- title:
--   Is Flag Unipotent Finite Adeles Iff Frame Unipotent Radi
-- statement:
--   Definitions and structural lemmas for Is Flag Unipotent Finite Adeles Iff Frame Unipotent Radi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsFlagUnipotentFiniteAdelesIffFrameUnipotentRadi.lean

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.UnipFin
open Formalism.L2.SG.HidaSetting
variable (I : Formalism.MainNotions.S.AutInst)
variable {I} {ρ : ℕ} (x : Fin ρ → Fin I.n → I.E) (c : Fin ρ → I.E)
end GlobalTheory.UnipFin



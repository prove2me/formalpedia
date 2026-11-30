-- Prove2me | Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:23:05.558045+00:00
-- url     : https://prove2.me/theorems/4aa91d9d-4dfa-4c99-b164-3bd5d7afc022
-- title:
--   Frm Of Pos Def
-- statement:
--   Definitions and structural lemmas for Frm Of Pos Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrmOfPosDef.lean

import Mathlib
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix ComplexOrder
noncomputable section
namespace GlobalTheory.AmbCrd
open Formalism.L2.DIV
section Frames
variable {K : Type} [Field K] [NumberField K]
open Classical in

def frm {n : ℕ} (H : Matrix (Fin n) (Fin n) K) : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ :=
  fun v => if (H.map v.embedding).PosDef then frameOf (H.map v.embedding) else 1
end Frames
section Coord
variable {K : Type} [Field K]
def rdx {a b : ℕ} (h : a = b) : (Fin b → K) ≃ₗ[K] (Fin a → K) := LinearEquiv.funCongrLeft K K (finCongr h)
end Coord
end GlobalTheory.AmbCrd
end



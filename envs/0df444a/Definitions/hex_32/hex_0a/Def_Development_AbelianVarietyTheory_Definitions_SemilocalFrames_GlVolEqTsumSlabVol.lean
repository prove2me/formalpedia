-- Prove2me | Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:10:28.84429+00:00
-- url     : https://prove2.me/theorems/320a0757-06b4-56dd-a4e4-6c42ac6a60ba
-- title:
--   Gl Vol Eq Tsum Slab Vol
-- statement:
--   Definitions and structural lemmas for Gl Vol Eq Tsum Slab Vol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/GlVolEqTsumSlabVol.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaussDensDefinite
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
namespace GlobalTheory.FlagBase.Test
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.AutInhab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def colM (x : Fin 3 → E) : Matrix (Fin 3) (Fin 1) E := Matrix.of fun a _ => x a
def lineFlag (E : Type) [Field E] [NumberField E] : Fin 2 → Submodule (𝓞 E) (Fin 3 → E) :=
  ![⊥, (intLat E 1).map ((Matrix.mulVecLin (colM (E := E) ![1, 1, 0])).restrictScalars (𝓞 E))]
end GlobalTheory.FlagBase.Test



-- Prove2me | Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:27:59.827995+00:00
-- url     : https://prove2.me/theorems/9621eb6c-9d7f-4c36-8ba1-045bb040a704
-- title:
--   Unipotent Levi Radical Coords Homeomorph
-- statement:
--   Definitions and structural lemmas for Unipotent Levi Radical Coords Homeomorph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentLeviRadicalCoordsHomeomorph.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.NCoord
variable {k r : ℕ}
def Bof (p : Mat k r) : Fin r → Fin (k + 1) → ℂ := fun b j => p (wI k r j) (esI k r b)
def Sof (p : Mat k r) : Matrix (Fin r) (Fin r) ℂ := fun a b =>
  p (eI k r a) (esI k r b) + herm (Hb k) (Bof p b) (Bof p a) / 2
def xOf (n : Mat k r) : UT r → ℂ := fun p => n (eI k r p.1.1) (eI k r p.1.2)
def qOf (p : Mat k r) : PPar k r := (Bof p, fun x => Sof p x.1.1 x.1.2, fun a => (Sof p a a).im)
def cOf (n : Mat k r) : (UT r → ℂ) × PPar k r := (xOf n, qOf (uEmb k r (upper (xOf n))⁻¹ * n))
end GlobalTheory.Amp.NCoord



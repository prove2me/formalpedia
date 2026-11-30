-- Prove2me | Definitions.hex_41.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRep
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T22:28:33.252801+00:00
-- url     : https://prove2.me/theorems/4155f608-3dc7-5825-a741-b4e77a32139a
-- title:
--   Extend Special Unitary Rep
-- statement:
--   Definitions and structural lemmas for Extend Special Unitary Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExtendSpecialUnitaryRep.lean

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.SUExt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
open Classical in

def extRep (ε : Fin n → Bool) (m : ℤ) (π' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (g : Matrix (Fin n) (Fin n) ℂ) : H →L[ℂ] H :=
  if h : ∃ z : ℂ, ‖z‖ = 1 ∧ z⁻¹ • g ∈ SUset ε then h.choose ^ m • π' (h.choose⁻¹ • g) else 0
end GlobalTheory.SUExt
end



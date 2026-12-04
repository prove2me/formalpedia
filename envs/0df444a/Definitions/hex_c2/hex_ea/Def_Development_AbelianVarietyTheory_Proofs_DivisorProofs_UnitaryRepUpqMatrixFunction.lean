-- Prove2me | Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRepUpqMatrixFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRepUpqMatrixFunction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:24.08866+00:00
-- url     : https://prove2.me/theorems/c2ea9266-986f-5867-b898-413b088df28f
-- title:
--   Unitary Rep Upq Matrix Function
-- statement:
--   Definitions and structural lemmas for Unitary Rep Upq Matrix Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRepUpqMatrixFunction.lean

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
noncomputable section
namespace GlobalTheory.PsCo.PcEF.MatrixRepresentation
variable {n : ℕ} (ε : Fin n → Bool) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
abbrev mat (g : Formalism.REAL.UJ ε) : Matrix (Fin n) (Fin n) ℂ :=
  ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
def rep (π : Formalism.REAL.UJ ε →* (X →L[ℂ] X)) (x : Matrix (Fin n) (Fin n) ℂ) : X →L[ℂ] X := by
  classical exact if h : ∃ g, mat ε g = x then π h.choose else 1
end GlobalTheory.PsCo.PcEF.MatrixRepresentation
namespace GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEF.MatrixRepresentation
end GlobalTheory.PsCo.PcEF
end
end



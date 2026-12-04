-- Prove2me | Definitions.hex_c2.hex_56.Def_Development_WeilBound_ThetaLifts_SphericalLattices_OrdDetUniformizerImageEq
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_OrdDetUniformizerImageEq
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:54:38.727698+00:00
-- url     : https://prove2.me/theorems/c25664d5-1c2b-5c00-b4a3-9c044408f427
-- title:
--   Ord Det Uniformizer Image Eq
-- statement:
--   Definitions and structural lemmas for Ord Det Uniformizer Image Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/OrdDetUniformizerImageEq.lean

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_c5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeConjModularCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open scoped Pointwise
section Asm
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {c : L →+* L} {m : ℕ}
def asmT (p : GL (Fin m ⊕ Fin m) L) : Matrix (Fin m) (Fin m) L :=
  (p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) L).toBlocks₁₁
end Asm
end PositivityTheory.Sph.M2
end



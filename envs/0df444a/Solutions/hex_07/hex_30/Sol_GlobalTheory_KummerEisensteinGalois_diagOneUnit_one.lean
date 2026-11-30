-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.diagOneUnit_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:11:18.691907+00:00
-- url     : https://prove2.me/submissions/0fca445f-6c63-4bfd-b59f-d29604a401fa

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_63.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZpowCongrOfModEq
import Definitions.hex_cc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PsumGaloisUnitPiece

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois
namespace GlobalTheory.KummerEisensteinGalois
theorem _root_.solution {R : Type} [CommRing R] : diagOneUnit (1 : Rˣ) = 1 := by
  ext i j
  simp only [diagOneUnit, Units.val_mk, Matrix.GeneralLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp
end GlobalTheory.KummerEisensteinGalois

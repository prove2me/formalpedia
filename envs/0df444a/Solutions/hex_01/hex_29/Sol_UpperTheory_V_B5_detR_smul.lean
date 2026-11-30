-- Prove2me | solution 1 for UpperTheory.V.B5.detR_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:48:28.797377+00:00
-- url     : https://prove2.me/submissions/14548812-cfd1-4616-b615-625181f2818a

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_8a.hex_14.Thm_UpperTheory_V_B5_mat_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}
namespace UpperTheory.V.B5
theorem _root_.solution [Finite Γ] (c : Γ) (ε : ℤ) (s : A) (z : MonoidAlgebra A Γ) :
    detR c ε (s • z) = s ^ Fintype.card (Qc c) * detR c ε z := by
  rw [detR, mat_smul, Matrix.det_smul, detR]
end UpperTheory.V.B5

-- Prove2me | solution 1 for UpperTheory.V.B5.detR_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:44:07.924429+00:00
-- url     : https://prove2.me/submissions/441460a6-dbed-4a6e-aa6c-3fa7d3ecfc6f

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Theorems.hex_ec.hex_23.Thm_UpperTheory_V_B5_mat_map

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
theorem _root_.solution [Finite Γ] {B : Type} [CommRing B] (f : A →+* B) (c : Γ) (ε : ℤ) (z : MonoidAlgebra A Γ) :
    detR c ε (MonoidAlgebra.mapRingHom Γ f z) = f (detR c ε z) := by
  rw [detR, mat_map, detR, RingHom.map_det, RingHom.mapMatrix_apply]
end UpperTheory.V.B5

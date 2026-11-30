-- Prove2me | solution 1 for GL2QFT.Circuits.excOffer_routing
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T03:54:36.711498+00:00
-- url     : https://prove2.me/submissions/a0d05f10-02de-4e26-bb75-a7320614da61

import Theorems.hex_51.hex_24.Thm_GL2QFT_Circuits_excOffer_shuffle_valid
import Theorems.hex_33.hex_fa.Thm_GL2QFT_Circuits_excOffer_shuffle_uniform
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
theorem solution (b : Bool) :
    ∃ P : (∀ D : FieldData, D.Lab → Equiv.Perm (Suffix D 0)),
      Offers.Implements (fun D γ => permMat (P D γ)) ∧ Offers.Routes b P := ⟨fun D γ => Offers.shuffle D γ b, excOffer_shuffle_uniform b, excOffer_shuffle_valid b⟩

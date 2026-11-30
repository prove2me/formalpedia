-- Prove2me | solution 1 for GlobalTheory.T.flat_map_colon_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:35:33.911831+00:00
-- url     : https://prove2.me/submissions/2cfa679c-b8d7-47d2-9fe4-bea27d24cd98

import Mathlib
import Definitions.hex_c0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatMapColonIdeal
import Mathlib
import Definitions.hex_8d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatMapColonIdealStatement
import Theorems.hex_9e.hex_3e.Thm_GlobalTheory_ideal_map_colon_eq_of_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A R : Type} [CommRing A] [IsNoetherianRing A] [CommRing R] (φ : A →+* R), φ.Flat → ∀ I J : Ideal A, (I.colon J).map φ = (I.map φ).colon (J.map φ) := by
  first | exact @GlobalTheory.ideal_map_colon_eq_of_flat | exact GlobalTheory.ideal_map_colon_eq_of_flat | (intros; apply GlobalTheory.ideal_map_colon_eq_of_flat <;> assumption)
end _root_.GlobalTheory.T

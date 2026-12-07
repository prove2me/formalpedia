-- Prove2me | solution 2 for NagataFactoriality.Localization.of_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:35:51.336077+00:00
-- url     : https://prove2.me/submissions/277d4207-3412-46c6-b3a2-47d817929db4

import Mathlib.RingTheory.Localization.Basic
import Definitions.hex_9d.hex_fd.Def_NagataFactoriality_Localization_MultSet
import Definitions.hex_f2.hex_6b.Def_NagataFactoriality_Localization_Localization
set_option autoImplicit false
open NagataFactoriality
open NagataFactoriality.Localization
variable {α : Type*} [CommRing α] {S : Submonoid α}
theorem solution (a b : α) : of (S := S) (a * b) = of (S := S) a * of (S := S) b := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega

-- Prove2me | solution 2 for Malliavin.mem_simplex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:43.482481+00:00
-- url     : https://prove2.me/submissions/dc2af5b1-e008-4373-856c-819492faab88

import Definitions.hex_91.hex_55.Def_Malliavin_Symmetrization
import Definitions.hex_03.hex_58.Def_Malliavin_Simplex
set_option autoImplicit false
open MeasureTheory Finset Set
open scoped ENNReal
noncomputable section
open Malliavin
variable {T : Type*} {E : Type*}
variable [LinearOrder T]
theorem solution {n : ℕ} {t : Fin n → T} : t ∈ simplex T n ↔ StrictMono t := by 
  exact Iff.rfl

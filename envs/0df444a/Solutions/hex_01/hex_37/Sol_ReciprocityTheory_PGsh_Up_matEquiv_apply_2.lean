-- Prove2me | solution 2 for ReciprocityTheory.PGsh.Up.matEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:36:44.066644+00:00
-- url     : https://prove2.me/submissions/87ab363f-adeb-4b7c-b7c6-fa7c57d7c401

import Definitions.hex_52.hex_f3.Def_ReciprocityTheory_DualLattices_DualLenStatement
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
import Definitions.hex_eb.hex_4d.Def_ReciprocityTheory_DualLattices_MatEquivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
variable {R : Type} [CommRing R]
theorem solution {d : ℕ} (P : Matrix (Fin d) (Fin d) R) (hP : IsUnit P.det) (x : Fin d → R) :
    matEquiv P hP x = P *ᵥ x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all

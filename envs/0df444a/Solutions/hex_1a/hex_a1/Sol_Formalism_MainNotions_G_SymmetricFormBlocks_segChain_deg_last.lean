-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.segChain_deg_last
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:09.14482+00:00
-- url     : https://prove2.me/submissions/c9c1fbf0-7952-4203-a95d-e11be96aa826

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg

set_option autoImplicit false
open Formalism.MainNotions.G

theorem solution {s p r : ℕ} (S : SegData s) (aTop : Fin s → ℕ)
    (b : SegBlock s r) (x : Fin (2 * s + 1)) (hx : (x : ℕ) = 2 * s) :
    (segChain p S aTop b).deg x = b.oPlus := by
  simp only [segChain, dif_pos hx]


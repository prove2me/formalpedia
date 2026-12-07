-- Prove2me | solution 2 for GlobalTheory.LvT.Inh.smul_PP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:53:53.523009+00:00
-- url     : https://prove2.me/submissions/a4f88ed1-bf40-4d0a-a52e-95b2be5ec76b

import Mathlib
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Inh
open Formalism.BasicNotions Classical NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.product_first_zeroth_parts (Ow ten blk CSpan IntSpan wSh)
theorem solution {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ} (g : GL (Fin n) Lc.K) (p : LocF.PP Lc n) :
    g • p = LevModel.actPP g p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

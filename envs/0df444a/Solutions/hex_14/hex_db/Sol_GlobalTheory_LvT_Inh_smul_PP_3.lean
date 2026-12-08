-- Prove2me | solution 3 for GlobalTheory.LvT.Inh.smul_PP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:14.368953+00:00
-- url     : https://prove2.me/submissions/a3a672d0-2a16-4cf2-b03c-9f017bd18e01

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold LevModel.actPP; first | rfl | omega | ring | norm_num | simp_all | grind)

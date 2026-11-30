-- Prove2me | solution 1 for GlobalTheory.LvT.ValEq.mem_Ow_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:37:26.666333+00:00
-- url     : https://prove2.me/submissions/b0264e7a-0717-4efc-8e37-1f990675578e

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open Formalism.UG.P
variable {D : D7}
namespace GlobalTheory.LvT.ValEq
theorem _root_.solution (w : D.what₂.places.Pl) (ζ : D.what₂.LL) (k : ℕ) (hk : 0 < k) (h : ζ ^ k = 1) : ζ ∈ Ow D w := by
  change (0 : WithTop ℤ) ≤ D.what₂.places.val w ζ
  have h1 := congrArg (D.what₂.places.val w) h
  rw [AddValuation.map_pow, AddValuation.map_one] at h1
  induction hv : D.what₂.places.val w ζ using WithTop.recTopCoe with
  | top => exact le_top
  | coe a =>
    rw [hv, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_inj, nsmul_eq_mul, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (by exact_mod_cast hk.ne')
    · rw [h1]; exact le_rfl
end GlobalTheory.LvT.ValEq

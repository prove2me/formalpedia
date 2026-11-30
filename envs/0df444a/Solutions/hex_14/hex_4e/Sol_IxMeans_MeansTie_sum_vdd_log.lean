-- Prove2me | solution 1 for IxMeans.MeansTie.sum_vdd_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:36:47.535009+00:00
-- url     : https://prove2.me/submissions/c5375b59-5249-410c-a1c1-0ba41445507d

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans IxMeans.MeansTie
variable {Tau ι : Type} [Fintype Tau] [Fintype ι]
namespace IxMeans.MeansTie
theorem _root_.solution {P : MeansPack Tau ι} {Lv : Leaves Tau} (t : DefTie P Lv) (hdE : 1 ≤ Lv.dE) :
    ∑ q ∈ Lv.dE.primeFactors, P.vdd q * Real.log q = Real.log P.rd := by
  rw [t.hrd]
  unfold Leaves.rdDef
  rw [Real.log_rpow (Nat.cast_pos.mpr hdE), Real.log_nat_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [t.hvdd]
  unfold Leaves.vddDef
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hq)]
  ring
end IxMeans.MeansTie

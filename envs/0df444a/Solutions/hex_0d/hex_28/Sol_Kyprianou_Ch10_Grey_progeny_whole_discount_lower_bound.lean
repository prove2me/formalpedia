-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.progeny_whole_discount_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T19:50:01.350147+00:00
-- url     : https://prove2.me/submissions/4d88b371-d457-433f-91d6-f40fe997579f

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_d7.hex_21.Thm_Kyprianou_Ch10_Grey_expected_dyadic_discount_lower
import Theorems.hex_a0.hex_1b.Thm_Kyprianou_Ch10_Grey_progeny_discount_truncation_limit
import Theorems.hex_8f.hex_89.Thm_Kyprianou_Ch10_Grey_dyadic_mesh_size_arithmetic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x q η : Time) (hη : 0 < η) (B : Mass)
    (hb : ∀ h : Time, 0 < h → h < η → ∀ n : ℕ,
      B ≤ ∫⁻ w, Immigration.expNegExtended ((↑(q*h) : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (h+(i : Time)*h) w) ∂Y.law x) :
    B ≤ ∫⁻ w, Immigration.expNegExtended ((q : Mass) * Progeny.total Y.process w) ∂Y.law x := by
  apply ge_of_tendsto (progeny_discount_truncation_limit Y hY x q)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with H hH
  apply le_trans _ (expected_dyadic_discount_lower Y hY x q H)
  apply le_limsup_of_frequently_le'
  let h := fun m : ℕ => ((2 : Time)^m)⁻¹
  let n := fun m : ℕ => H*2^m-1
  obtain ⟨ht,hN⟩ := dyadic_mesh_size_arithmetic H (Nat.succ_le_iff.mp hH)
  have he : ∀ᶠ m in atTop, h m < η := ht.eventually (Iio_mem_nhds hη)
  refine he.frequently.mono ?_
  intro m hm
  obtain ⟨hh,_,hn,_⟩ := hN m
  have hbound := hb (h m) hh hm (n m)
  refine hbound.trans_eq (lintegral_congr fun w => ?_)
  rw [show n m+1 = H*2^m from hn]
  have hc : ENNReal.ofReal ((2 : ℝ)^m)⁻¹ = (↑(h m) : Mass) := by
    rw [← (show ENNReal.ofReal (h m : ℝ) = (↑(h m) : Mass) from ENNReal.ofReal_coe_nnreal)]
    congr 1
  rw [hc,ENNReal.coe_mul,mul_assoc]
  congr 2
  apply congrArg ((↑(h m) : Mass) * ·)
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,add_mul,one_mul,add_comm]

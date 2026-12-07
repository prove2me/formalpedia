-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.first_strict_negative_left_limit_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:18:58.644668+00:00
-- url     : https://prove2.me/submissions/aadcf0a3-b348-47a0-9883-117a3b2c5aa2

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_e4.hex_7c.Thm_Kyprianou_Ch10_Bridges_first_strict_negative_contacts_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (w : Ω) (hR : ∀ t : Time, ContinuousWithinAt (fun s => X.path s w) (Ici t) t)
    (hInf : Levy.firstStrictNegative X.path w ≠ ⊤)
    (hPos : 0 < Levy.firstStrictNegative X.path w) :
    Tendsto (fun s : Time => X.path s w)
      (𝓝[<] (Levy.firstStrictNegative X.path w).toNNReal) (𝓝 0) := by
  let S := {v : Mass | v ≠ ⊤ ∧ X.path v.toNNReal w < 0}
  let τ : Time := (Levy.firstStrictNegative X.path w).toNNReal
  have hτ : (τ : Mass) = sInf S := ENNReal.coe_toNNReal hInf
  have hτp : 0 < τ := ENNReal.coe_pos.mp (by rw [hτ]; exact hPos)
  have hNonneg (s : Time) (hs : s < τ) : 0 ≤ X.path s w := by
    by_contra! h
    have H := sInf_le (show (s : Mass) ∈ S from ⟨ENNReal.coe_ne_top,by simpa using h⟩)
    rw [← hτ,ENNReal.coe_le_coe] at H
    exact hs.not_ge H
  have hLeft := X.left_limit_correct w τ hτp
  have hL : 0 ≤ X.leftLimit τ w := by
    letI : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hτp⟩
    exact ge_of_tendsto hLeft
      (Filter.mem_of_superset self_mem_nhdsWithin (fun s hs => hNonneg s hs))
  have h0 : X.path τ w = 0 := Kyprianou.Ch10.Bridges.first_strict_negative_contacts_zero X w hR hInf hPos
  have he : X.leftLimit τ w = 0 :=
    (X.no_negative_jump w τ hτp |>.trans_eq h0).antisymm hL
  simpa only [he] using hLeft

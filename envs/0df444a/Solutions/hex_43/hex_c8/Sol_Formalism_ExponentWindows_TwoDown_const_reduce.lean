-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.const_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:16:36.088111+00:00
-- url     : https://prove2.me/submissions/62442a7b-fb84-4797-befd-fc119322bcd2

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_bc.hex_49.Thm_Formalism_ExponentWindows_TwoDown_cst_mem_ext
import Theorems.hex_43.hex_9b.Thm_Formalism_ExponentWindows_TwoDown_ext_add_sat
import Theorems.hex_9b.hex_f7.Thm_Formalism_ExponentWindows_TwoDown_const_mem_of_ext_add_ideal
import Theorems.hex_75.hex_28.Thm_Formalism_ExponentWindows_TwoDown_const_mem_of_span_add
import Theorems.hex_95.hex_4c.Thm_Formalism_ExponentWindows_mem_span_pow_of_uniformizer_mul
import Theorems.hex_29.hex_e2.Thm_Formalism_ExponentWindows_pow_dvd_of_const_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ) (D : ℕ)
    (P : PowerSeries O) (hP : UnitDist ϖ D P) (hD : 1 ≤ D) (b : ℕ)
    (V : Submodule O (Fin r → O)) (hV : Saturated ϖ V) (x : Fin r → PowerSeries O)
    (d : Fin r → O) (k : ℕ)
    (h : ∃ N c z, c ∈ ext V ∧ C (ϖ ^ N) • (C (ϖ ^ k) • x - cst d) = c + P ^ b • z) :
    ∃ lam c z, c ∈ ext V ∧ x - cst lam = c + P ^ b • z := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · refine ⟨0, 0, x, zero_mem _, ?_⟩
    ext i; simp [cst, hb]
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hPs : ∀ z, C ϖ * z ∈ Ideal.span {P ^ (b' + 1)} → z ∈ Ideal.span {P ^ (b' + 1)} :=
    fun z hz => mem_span_pow_of_uniformizer_mul O ϖ hϖ D P hP (b' + 1) 1 z (by rwa [pow_one])
  obtain ⟨N, h⟩ := h
  obtain ⟨c, z, hc, hz⟩ := ext_add_sat ϖ hϖ V hV (P ^ (b' + 1)) hPs N _ h
  have hQ := const_mem_of_span_add ϖ hϖ (Ideal.span {C (ϖ ^ k), P ^ (b' + 1)}) (ϖ ^ k)
    (fun v hv => by
      obtain ⟨g, w, hgw⟩ := Ideal.mem_span_pair.mp hv
      refine pow_dvd_of_const_mem_span O ϖ hϖ D P hP hD (ϖ ^ v) k 0 g ?_
      rw [pow_zero, map_one, one_mul, Ideal.mem_span_singleton]
      exact ⟨w * P ^ b', by rw [← hgw, pow_succ]; ring⟩)
  obtain ⟨u', hu', w', hδ⟩ := const_mem_of_ext_add_ideal V _ (ϖ ^ k) hQ d (-c) (neg_mem hc)
    (C (ϖ ^ k) • x - P ^ (b' + 1) • z)
    (fun i => Ideal.mem_span_pair.mpr ⟨x i, -z i, by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring⟩)
    (by
      funext i
      have := congrFun hz i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, cst] at this ⊢
      linear_combination (-1 : PowerSeries O) * this)
  refine ⟨w', ?_⟩
  apply ext_add_sat ϖ hϖ V hV (P ^ (b' + 1)) hPs k
  refine ⟨c + cst u', z, add_mem hc (cst_mem_ext V u' hu'), ?_⟩
  funext i
  have h1 := congrFun hz i
  have h2 := congrArg C (congrFun hδ i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul] at h2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, cst] at h1 ⊢
  rw [h2] at h1
  linear_combination h1
end Formalism.ExponentWindows.TwoDown

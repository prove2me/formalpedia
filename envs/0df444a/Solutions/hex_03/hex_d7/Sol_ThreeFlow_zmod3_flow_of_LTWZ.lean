-- Prove2me | solution 1 for ThreeFlow.zmod3_flow_of_LTWZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:49.05937+00:00
-- url     : https://prove2.me/submissions/d64fa313-af58-4cab-a470-9279f066ffe5

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
public import Theorems.hex_43.hex_07.Thm_ThreeFlow_fwd_symm_iff
public import Theorems.hex_17.hex_8d.Thm_ThreeFlow_toMG_cut_none
public import Theorems.hex_b8.hex_a5.Thm_ThreeFlow_six_le_cut
public import Theorems.hex_f4.hex_4b.Thm_SixFlow_MG_bd_zero
public import Theorems.hex_5e.hex_c3.Thm_SixFlow_Tutte_sum_filter_symm


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace ThreeFlow
theorem _root_.solution (hL : LTWZ (Option V) G.Dart) (hG : G.IsEdgeConnected 6) :
    ∃ φ : G.Dart → ZMod 3, (∀ d, φ d.symm = -φ d) ∧ (∀ d, φ d ≠ 0) ∧
      ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), φ d = 0 := by
  obtain ⟨f, hf0, -, hfb⟩ := hL (toMG G) 0 none 0 (by simp) (by simp [toMG_cut_none])
    (by rw [MG.bd_zero]) (by simp [toMG_cut_none, RootOK])
    (fun A hA hne hfull => Or.inl (six_le_cut G hG A hA hne hfull))
  let g : G.Dart → ZMod 3 := fun d => if fwd G d then f d else 0
  refine ⟨fun d => g d - g d.symm, fun d => by simp only [Dart.symm_symm, neg_sub],
    fun d => ?_, fun v => ?_⟩
  · by_cases hd : fwd G d
    · have : ¬ fwd G d.symm := by rw [fwd_symm_iff]; exact not_not.mpr hd
      simpa [g, hd, this] using hf0 d (mem_filter.mpr ⟨mem_univ _, hd⟩)
    · have h2 : fwd G d.symm := (fwd_symm_iff G d).mpr hd
      simpa [g, hd, h2] using hf0 d.symm (mem_filter.mpr ⟨mem_univ _, h2⟩)
  · change ∑ d ∈ _, (g d - g d.symm) = 0
    have hb := congrFun hfb (some v)
    simp only [Pi.zero_apply, MG.bd] at hb
    rw [sum_sub_distrib, SixFlow.Tutte.sum_filter_symm g v, sum_filter, sum_filter,
      ← sum_sub_distrib]
    have hb' : ∑ d : G.Dart, (if fwd G d then ((if some d.snd = some v then f d else 0) -
        if some d.fst = some v then f d else 0) else 0) = 0 := by
      simp only [toMG] at hb
      rw [sum_filter] at hb
      refine Eq.trans (sum_congr rfl fun d _ => ?_) hb
      congr
    have key : ∀ d : G.Dart, ((if d.fst = v then g d else 0) - (if d.snd = v then g d else 0)) =
        -(if fwd G d then ((if some d.snd = some v then f d else 0) -
          if some d.fst = some v then f d else 0) else 0) := by
      intro d
      simp only [g, Option.some.injEq]
      split_ifs <;> simp_all
    rw [sum_congr rfl fun d _ => key d, sum_neg_distrib, hb', neg_zero]
end ThreeFlow

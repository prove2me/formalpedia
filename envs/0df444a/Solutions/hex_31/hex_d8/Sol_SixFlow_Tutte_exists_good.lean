-- Prove2me | solution 1 for SixFlow.Tutte.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:06.891947+00:00
-- url     : https://prove2.me/submissions/b8313e82-ec8d-4e10-97b4-ab67de4ed5ba

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFlow.Tutte
theorem _root_.solution {k : ℕ} (hk : 0 < k) (φ : G.Dart → ZMod k) (ha : ∀ d, φ d.symm = -φ d) :
    ∃ ψ, Good k φ ψ := by
  haveI : NeZero k := NeZero.of_pos hk
  let e := Fintype.equivFin V
  refine ⟨fun d => if e d.fst < e d.snd then ((φ d).val : ℤ) else -((φ d.symm).val : ℤ),
    fun d => ?_, fun d => ?_, fun d => ?_⟩
  · have hne : e d.fst ≠ e d.snd := fun h => d.adj.ne (e.injective h)
    simp only [Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap, Dart.symm_symm]
    by_cases h : e d.fst < e d.snd
    · rw [if_pos h, if_neg (lt_asymm h)]
    · rw [if_neg h, if_pos (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)), neg_neg]
  · dsimp only
    split_ifs
    · simp
    · push_cast
      rw [ZMod.natCast_zmod_val, ha, neg_neg]
  · have h1 := ZMod.val_lt (φ d)
    have h2 := ZMod.val_lt (φ d.symm)
    dsimp only
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast h1
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast h2
end SixFlow.Tutte

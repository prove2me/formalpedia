-- Prove2me | solution 1 for MoserTardos.Inst.run_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:15:11.254798+00:00
-- url     : https://prove2.me/submissions/ba6f8e27-136d-42eb-9221-bc83aa779b76

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution (T : ι → ℕ → α) (i : ι) : ∀ r,
    (I.run T r).cnt i = I.nres T i r + 1 ∧ (I.run T r).val i = T i (I.nres T i r)
  | 0 => by simp [run, init, nres]
  | r + 1 => by
    classical
    obtain ⟨hc, hv⟩ := solution T i r
    have hn : I.nres T i (r + 1) = I.nres T i r +
        if ∃ e, I.logAt T r = some e ∧ i ∈ I.vbl e then 1 else 0 := by
      unfold nres
      rw [range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    show (I.step T (I.run T r)).cnt i = _ ∧ (I.step T (I.run T r)).val i = _
    unfold step
    rcases h : I.firstViolated (I.run T r).val with _ | e
    · have : ¬ ∃ e, I.logAt T r = some e ∧ i ∈ I.vbl e := by
        rintro ⟨e, he, -⟩
        rw [logAt, h] at he
        cases he
      simp only [hn, if_neg this, add_zero]
      exact ⟨hc, hv⟩
    · have hl : I.logAt T r = some e := h
      by_cases hi : i ∈ I.vbl e
      · have : ∃ e', I.logAt T r = some e' ∧ i ∈ I.vbl e' := ⟨e, hl, hi⟩
        simp only [resample, if_pos hi, hn, if_pos this, hc]
        constructor <;> trivial
      · have : ¬ ∃ e', I.logAt T r = some e' ∧ i ∈ I.vbl e' := by
          rintro ⟨e', he', hi'⟩
          rw [hl] at he'
          cases he'
          exact hi hi'
        simp only [resample, if_neg hi, hn, if_neg this, add_zero]
        exact ⟨hc, hv⟩
end MoserTardos.Inst

-- Prove2me | solution 1 for MoserTardos.Inst.ev_of_firstViolated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:01:51.077972+00:00
-- url     : https://prove2.me/submissions/5f58653e-c4ae-4b3d-9c98-322b8d83952e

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
theorem _root_.solution {ω : ι → α} {j : Fin n} (h : I.firstViolated ω = some j) :
    I.ev j ω := by
  classical
  unfold firstViolated at h
  by_cases hne : (univ.filter fun j => I.ev j ω).Nonempty
  · rw [dif_pos hne] at h
    obtain rfl := Option.some.inj h
    exact (mem_filter.1 (min'_mem _ hne)).2
  · rw [dif_neg hne] at h
    cases h
end MoserTardos.Inst

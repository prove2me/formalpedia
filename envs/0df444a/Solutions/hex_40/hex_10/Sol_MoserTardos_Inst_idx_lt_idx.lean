-- Prove2me | solution 1 for MoserTardos.Inst.idx_lt_idx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:01:41.751594+00:00
-- url     : https://prove2.me/submissions/8fe1d074-e69d-4539-9b78-4f5b335866a1

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution {V : Finset (Fin n × ℕ)} {v w : Fin n × ℕ} (hw : w ∈ V) (hvw : v.2 < w.2)
    {i : ι} (hi : i ∈ I.vbl w.1) : I.idx V w i < I.idx V v i := by
  unfold idx
  refine card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨w, ?_, ?_⟩)
  · intro x hx
    obtain ⟨hx, h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hx, hvw.trans h1, h2⟩
  · exact mem_filter.2 ⟨hw, hvw, hi⟩
  · simp
end MoserTardos.Inst

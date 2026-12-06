-- Prove2me | solution 1 for ssc_d1_assigned_slots
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:16.448404+00:00
-- url     : https://prove2.me/submissions/306ae34e-129f-4eb9-8925-887e9eb06efd

import Definitions.hex_ed.hex_95.Def_SscGreedySchedule
import Theorems.hex_e1.hex_1f.Thm_ssc_d1_packet_embedding
import Theorems.hex_ef.hex_79.Thm_ssc_d1_slot_tile_groups
import Theorems.hex_65.hex_b3.Thm_ssc_d1_packet_slots


theorem solution {n a H : ℕ} (pos : 0<H) (labels : Fin n → Ssc.D1.Labels a 64)
    (capacity : ∀ c, (Finset.univ.filter (fun e => labels e=c)).card≤H*2^a) :
    let place := Ssc.D1.assignedSlot pos labels
    Function.Injective place ∧ ∀ i e,
      Ssc.D1.tileGroups (fun key : Fin H × Ssc.D1.Labels a 64 => key.2 i) (Ssc.D1.tileAt place i.val e)=labels e i := by
  let place := Ssc.D1.assignedSlot pos labels
  let raw := Ssc.D1.placeEdge labels capacity
  let K := Fin H × Ssc.D1.Labels a 64
  let address := (Equiv.refl K).prodCongr (Ssc.D1.slotDigits (a:=a)).symm
  have rep (e : Fin n) : place e=address (raw e) := by
    let rank := Ssc.D1.indexInClass labels e
    have bound := lt_of_lt_of_le rank.isLt (capacity (labels e))
    have eq : (⟨rank.val%(H*2^a),Nat.mod_lt _ (Nat.mul_pos pos (Nat.two_pow_pos _))⟩ : Fin (H*2^a)) =
      Fin.castLE (capacity (labels e)) rank := Fin.ext (Nat.mod_eq_of_lt bound)
    change (fun j : Fin (H*2^a) => address (Ssc.D1.packetSlots (((finProdFinEquiv.symm j).1,labels e),
      Ssc.D1.slotDigits ((finProdFinEquiv.symm j).2)))) _ = _
    rw [eq]
    rfl
  obtain ⟨inj,decoded⟩ := ssc_d1_packet_embedding labels capacity
  refine ⟨fun x y eq => inj (address.injective ((rep x).symm.trans (eq.trans (rep y)))),?_⟩
  intro i e
  rw [(ssc_d1_slot_tile_groups place (fun key : K => key.2 i) i e).2.1]
  have bits : Ssc.D1.slotDigits (place e).2 i=(raw e).2 i := by
    rw [rep]
    exact congrFun (Ssc.D1.slotDigits.apply_symm_apply (raw e).2) i
  have key : (place e).1=(raw e).1 := by rw [rep]; rfl
  rw [bits,key]
  have orientation := (ssc_d1_packet_slots a 64 H).2.1 (raw e).1 (raw e).2 i
  have back := congrFun (decoded e) i
  change _=labels e i
  cases h : (raw e).2 i <;> simpa [h] using orientation.symm.trans back

-- Prove2me | solution 1 for ssc_d1_packet_storage_size
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:09.207878+00:00
-- url     : https://prove2.me/submissions/13edcee4-d272-4f29-9236-cdbe73faf4d7

import Definitions.hex_a7.hex_95.Def_SscPacketStorage


theorem solution {K X : Type} [Fintype K] [DecidableEq K] {n a r p m s : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (placement : Function.Injective L.place) (ops : Ssc.D1.RingCode X) (scalar : ℕ→X)
    (W : Fin n→Fin n→X) (Q : Fin n→L.Addresses→ℕ→X) (g : Fin r) (k : K) (β : Ssc.D1.ModeCode (L.counts p) p)
    (ins : Fin m ≃ L.PacketIncoming p g k) (outs : Fin s ≃ L.PacketOutgoing p g k) :
    let T := L.storePacket ops scalar W Q g k β ins outs
    T.rows.length≤2^a ∧ (∀ row ∈ T.rows, row.columns.length=n) ∧ T.sources.length=s ∧
      ∀ row ∈ T.sources, row.2.length=n := by
  classical
  let rows := (List.finRange (Ssc.D1.portsIn L.rowSide g).card).filter (fun j => decide (L.rowPacket g j=k))
  let A : Finset (Fin (Ssc.D1.portsIn L.rowSide g).card) := Finset.univ.filter (fun j => L.rowPacket g j=k)
  have same : rows.toFinset=A := by ext j; simp [rows,A]
  have order := List.toFinset_card_of_nodup ((List.nodup_finRange _).filter (fun j => decide (L.rowPacket g j=k)))
  change rows.toFinset.card=rows.length at order
  rw [same] at order
  let pos := fun j : A => Ssc.D1.groupedPosition L.rowSide ⟨g,j.val⟩
  let slot := fun j : A => (L.place (pos j)).2
  have unique : Function.Injective slot := by
    intro x y eq
    have owner (z : A) : (L.place (pos z)).1=k := (Finset.mem_filter.mp z.property).2
    have edges : pos x=pos y := placement (Prod.ext ((owner x).trans (owner y).symm) eq)
    have equal := (Ssc.D1.groupedPosition L.rowSide).injective edges
    apply Subtype.ext
    simpa using equal
  have count : rows.length≤2^a := order ▸ (by simpa using Fintype.card_le_of_injective slot unique)
  dsimp only [Ssc.D1.TileLayout.storePacket]
  refine ⟨by simpa only [List.length_map] using count,?_,by simp,?_⟩
  · intro row hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    simp [Ssc.D1.TileLayout.storeRow,Ssc.D1.TileLayout.portForm]
  · intro row hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    simp [Ssc.D1.TileLayout.storeSource,Ssc.D1.TileLayout.portForm]

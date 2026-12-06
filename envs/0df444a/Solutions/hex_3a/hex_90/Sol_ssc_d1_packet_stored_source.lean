-- Prove2me | solution 1 for ssc_d1_packet_stored_source
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:43.148176+00:00
-- url     : https://prove2.me/submissions/2a08c07e-5ed6-496e-b035-2a35c5c772af

import Theorems.hex_78.hex_f2.Thm_ssc_d1_stored_port_forms


theorem solution {K X R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (ops : Ssc.D1.RingCode X) (one : X) (read : X→R)
    (correct : ops.Correct read) (unit : read one=1) (scalar : ℕ→X) (numbers : ∀ j, read (scalar j)=(j:R))
    (g : Fin r) (k : K) (β : Ssc.D1.ModeCode (L.counts p) p) (m : L.PacketOutgoing p g k) (args : List Bool) :
    let row := L.storeSource ops scalar g k β m
    read (ops.power one (ops.formAt args row.2) row.1)=L.sourcePower (R:=R) g β (L.packetCode g k args) m.val := by
  let addr := L.address m.val.1 g m.val.2
  let tile := Ssc.D1.tileEdges L.place L.coord.val addr.1
  let pos := fun j => (L.place j).2.val/2^(L.coord.val+1)
  let w := fun j => if j∈tile then scalar ((pos j)^addr.2.val) else ops.zero
  let bits := Ssc.D1.columnValue (R:=R) L.rowSide L.colSide g (L.packetCode g k args)
  have pow (x : X) (l : ℕ) : read (ops.power one x l)=(read x)^l := by
    induction l with
    | zero => simpa [Ssc.D1.RingCode.power] using unit
    | succ l ih => rw [Ssc.D1.RingCode.power,correct.2.2.2,ih,pow_succ]
  have moment : read (ops.formAt args (L.portForm ops g k w))=Ssc.D1.tileMoment L.place L.coord.val addr.1 addr.2.val bits := by
    rw [(ssc_d1_stored_port_forms L ops read correct g k args).1 w]
    change (Finset.univ.sum (fun j => read (w j)*bits j))=tile.sum (fun j => (pos j:R)^addr.2.val*bits j)
    rw [←Fintype.sum_ite_mem tile]
    apply Finset.sum_congr rfl
    intro j _
    by_cases inner : j∈tile
    · simp only [w,inner,if_true,numbers,Nat.cast_pow]
    · simp only [w,inner,if_false,correct.1,zero_mul]
  change read (ops.power one (ops.formAt args (L.portForm ops g k w)) _) = _
  rw [pow,moment]
  rfl

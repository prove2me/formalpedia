-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_errata_suffix_group
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:29:20.307799+00:00
-- url     : https://prove2.me/submissions/fabbda9a-d9e8-433e-86f1-dae790493e09
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_34.hex_ae.Def_DynApproxIdx_Main_NativeErrataSuffixGroup
import Theorems.hex_bf.hex_77.Thm_DynApproxIdx_Main_native_scan_packed_errata_group
import Theorems.hex_16.hex_14.Thm_DynApproxIdx_Main_native_materialize_errata_suffix_row

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSuffixGroup DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataSuffixRows (form recipe)
open DynApproxIdx.Main.NativePublishTerminalCatalog (Entry)
set_option maxHeartbeats 1500000

private theorem agrees (back dropHead : Bool) (atDepth : ℕ) (db : List Entry) :
    NativeErrataPackedGroup.contents (recipe back dropHead atDepth) db=db.map (fun x=>(x,form dropHead)) := by
  induction db with
  | nil => rfl
  | cons x xs ih =>
    change (x,form dropHead)::NativeErrataPackedGroup.contents (recipe back dropHead atDepth) xs =
      (x,form dropHead)::xs.map (fun x=>(x,form dropHead))
    rw [ih]

theorem solution : NativeErrataSuffixGroup.Spec := by
  constructor
  · intro back dh R ordered parent rows links vectors stride table atDepth ref db I s ready
    let plan:=recipe back dh atDepth
    have decoder : NativeErrataPackedGroup.Input back R ordered parent rows links vectors stride table ref plan db I s := by
      refine ⟨ready.layout,ready.valid,ready.stable,ready.size,fun _ _=>by change 1 ≤ 3;decide,?_⟩
      intro u inv i w x onRow bound ci cw
      obtain ⟨id,direct,child⟩:=ready.decode u inv i w x onRow bound ci cw
      refine ⟨id,direct,fun v config=>?_⟩
      obtain ⟨space,fit,body⟩:=child v config
      exact native_materialize_errata_suffix_row.1 back dh R table
        (NativeErrataDivergenceEntries.rowAt rows w) (links+w) (NativeErrataDivergenceEntries.vectorAt vectors stride w)
        stride atDepth ref x v space fit body
    obtain ⟨cost,d,cb,run,count,refs,records,stable,ip,ot,preserve⟩:=
      native_scan_packed_errata_group.1 back R ordered parent rows links vectors stride table ref plan db I s decoder
    have listEq : NativeErrataPackedGroup.contents plan db=db.map (fun x=>(x,form dh)) :=
      agrees back dh atDepth db
    have lengthEq : (NativeErrataPackedGroup.contents plan db).length=db.length := by rw [listEq,List.length_map]
    rw [lengthEq] at count refs
    refine ⟨cost,d,cb,run,count,refs,?_,stable,ip,ot,preserve⟩
    intro i x h
    have some : (NativeErrataPackedGroup.contents plan db)[i]?=some (x,form dh) := by
      rw [listEq,List.getElem?_map,h]
      rfl
    have record := records i x (form dh) some
    exact ⟨record.2.1,record.2.2,native_materialize_errata_suffix_row.2.1 back dh ref x atDepth
      (ready.endpoints x (List.mem_of_getElem? h)),rfl⟩
  · intro back dh d
    exact native_scan_packed_errata_group.2 (recipe back dh d) (native_materialize_errata_suffix_row.2.2 back dh d)

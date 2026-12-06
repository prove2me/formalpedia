-- Prove2me | Definitions.hex_ac.hex_d6.Def_SscFilteredPorts
-- name    : SscFilteredPorts
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:51.478592+00:00
-- url     : https://prove2.me/theorems/acd6906b-0023-5614-bccf-63c2a28e2297
-- title:
--   Rank and lookup among selected group ports
-- statement:
--   Identifies each port rank with the number of earlier accepted wires and proves the corresponding inverse lookup.

import Definitions.hex_a2.hex_16.Def_SscWordSelection
import Definitions.hex_f0.hex_22.Def_SscChildPorts
import Mathlib.Order.Interval.Finset.Fin

namespace Ssc.D1.FilteredPorts

open WordCode WordCode.WordFunction WordCode.WordSelection

theorem ordered {n : ℕ} (F : Finset (Fin n)) (p : ℕ→Bool) (same : ∀i : Fin n,p i.val=true ↔ i∈F) :
    (List.finRange F.card).map (fun j=>(F.orderEmbOfFin rfl j).val)=indices n p := by
  have eq : F=members n p := by ext i; simp [members,same i]
  subst F
  exact WordSelection.ordered n p

theorem count {n : ℕ} (F : Finset (Fin n)) (p : ℕ→Bool) (same : ∀i : Fin n,p i.val=true ↔ i∈F) :
    (indices n p).length=F.card := by rw [←ordered F p same]; simp

theorem atRank {n : ℕ} (F : Finset (Fin n)) (p : ℕ→Bool) (same : ∀i : Fin n,p i.val=true ↔ i∈F) (j : Fin F.card) :
    PackingPair.index j.val (WordSelection.table n p)=natWord (F.orderEmbOfFin rfl j).val := by
  unfold WordSelection.table
  rw [←ordered F p same,List.map_map,←List.ofFn_eq_map]
  exact PackingScore.atIndex _ j

theorem prior {n : ℕ} (F : Finset (Fin n)) (p : ℕ→Bool) (same : ∀i : Fin n,p i.val=true ↔ i∈F) (e : Fin n) (ok : e∈F) :
    ((F.orderIsoOfFin rfl).symm ⟨e,ok⟩).val=(indices e.val p).length := by
  let iso := F.orderIsoOfFin rfl
  let point : F := ⟨e,ok⟩
  let v := iso.symm point
  rw [WordSelection.cardinal]
  change v.val=(members e.val p).card
  rw [←Fin.card_Iio]
  have below (j : Fin F.card) (hj : j∈Finset.Iio v) : (iso j).val.val<e.val := by
    have h := iso.strictMono (Finset.mem_Iio.mp hj)
    change iso j < iso (iso.symm point) at h
    rwa [iso.apply_symm_apply] at h
  refine Finset.card_bij (fun j hj=>(⟨(iso j).val.val,below j hj⟩ : Fin e.val)) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(same (iso j).val).mpr (iso j).property⟩
  · intro i _ j _ eq
    exact iso.injective (Subtype.ext (Fin.ext (congrArg (fun k : Fin e.val=>k.val) eq)))
  · intro j hj
    let w : Fin n := ⟨j.val,lt_trans j.isLt e.isLt⟩
    have mem : w∈F := (same w).mp (Finset.mem_filter.mp hj).2
    let u : F := ⟨w,mem⟩
    refine ⟨iso.symm u,Finset.mem_Iio.mpr (iso.symm.strictMono (show u<point from j.isLt)),?_⟩
    apply Fin.ext
    change (iso (iso.symm u)).val.val=j.val
    rw [iso.apply_symm_apply]

theorem portPosition {n r : ℕ} (side : Fin n→Fin r) (g : Fin r) (p : ℕ→Bool)
    (same : ∀i : Fin n,p i.val=true ↔ side i=g) (e : Fin n) (ok : side e=g) :
    ((portNumber side g).symm ⟨e,ok⟩).val=(indices e.val p).length :=
  prior (portsIn side g) p (fun i=>by simpa [portsIn] using same i) e (by simp [portsIn,ok])

theorem portSelect {n r : ℕ} (side : Fin n→Fin r) (g : Fin r) (p : ℕ→Bool)
    (same : ∀i : Fin n,p i.val=true ↔ side i=g) (e : Fin n) (ok : side e=g) :
    (PackingPair.index (indices e.val p).length (WordSelection.table n p)).length=e.val := by
  let j := (portNumber side g).symm ⟨e,ok⟩
  have idx : (indices e.val p).length=j.val := (portPosition side g p same e ok).symm
  have get := atRank (portsIn side g) p (fun i=>by simpa [portsIn] using same i) j
  have pick : (portsIn side g).orderEmbOfFin rfl j=e := congrArg Subtype.val ((portNumber side g).apply_symm_apply ⟨e,ok⟩)
  rw [idx,get,lengthNat,pick]

theorem leftIndex {K : Type} {n a r : ℕ} (L : TileLayout K n a r) (g : Fin r) (p : ℕ→Bool)
    (same : ∀i : Fin n,p i.val=true ↔ L.rowSide i=g) (e : Fin n) (ok : L.rowSide e=g) :
    ((L.numberedPorts g).symm (.inl ⟨e,ok⟩)).val=(indices e.val p).length :=
  portPosition L.rowSide g p same e ok

theorem rightIndex {K : Type} {n a r : ℕ} (L : TileLayout K n a r) (g : Fin r) (left right : ℕ→Bool)
    (l : ∀i : Fin n,left i.val=true ↔ L.rowSide i=g) (r : ∀i : Fin n,right i.val=true ↔ L.colSide i=g)
    (e : Fin n) (ok : L.colSide e=g) :
    ((L.numberedPorts g).symm (.inr ⟨e,ok⟩)).val=(indices n left).length+(indices e.val right).length := by
  change (portsIn L.rowSide g).card+((portNumber L.colSide g).symm ⟨e,ok⟩).val=_
  rw [portPosition L.colSide g right r e ok,count (portsIn L.rowSide g) left (fun i=>by simpa [portsIn] using l i)]

end Ssc.D1.FilteredPorts



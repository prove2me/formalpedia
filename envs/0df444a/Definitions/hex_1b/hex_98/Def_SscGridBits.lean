-- Prove2me | Definitions.hex_1b.hex_98.Def_SscGridBits
-- name    : SscGridBits
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:58.413215+00:00
-- url     : https://prove2.me/theorems/1b985bef-a86a-5721-b99e-17d0a2d64b2e
-- title:
--   Wire assignments and local bit strings
-- statement:
--   Restrict a global Boolean assignment to blocks and reconstruct it from the local words.

import Definitions.hex_54.hex_4b.Def_SscGridPorts
import Mathlib.Logic.Function.Basic

namespace Ssc.GridBits

open GridPorts Segments

abbrev Positions (z : ℕ) (f : Widths) := (p : Fin z) × (q : Fin z) × Fin (f p.val q.val)

def position {z : ℕ} {f : Widths} (i : Positions z f) : Fin (total z f) :=
  ⟨address z f i.1.val i.2.1.val+i.2.2.val,fit i.1.isLt i.2.1.isLt i.2.2.isLt⟩

theorem injective {z : ℕ} {f : Widths} : Function.Injective (@position z f) := by
  rintro ⟨p,q,t⟩ ⟨a,b,u⟩ e
  have eq := congrArg Fin.val e
  change offset (rowSize z f) p.val+offset (f p.val) q.val+t.val=offset (rowSize z f) a.val+offset (f a.val) b.val+u.val at eq
  rw [Nat.add_assoc,Nat.add_assoc] at eq
  have ip := inside q.isLt t.isLt
  have ia := inside b.isLt u.isLt
  obtain ⟨pa,rest⟩ := distinct (f:=rowSize z f) ip ia eq
  have same : p=a := Fin.ext pa
  subst a
  obtain ⟨qb,tu⟩ := distinct t.isLt u.isLt rest
  have same : q=b := Fin.ext qb
  subst b
  have same : t=u := Fin.ext tu
  subst u
  rfl

noncomputable def assignment {z : ℕ} {f : Widths} (xs : ℕ→ℕ→List Bool) : Fin (total z f)→Bool :=
  Function.extend position (fun i : Positions z f=>SetMask.atBit (xs i.1.val i.2.1.val) i.2.2.val) (fun _=>false)

theorem cell {z : ℕ} {f : Widths} (xs : ℕ→ℕ→List Bool) (p q : Fin z) (len : (xs p.val q.val).length=f p.val q.val) :
    bits (assignment (z:=z) (f:=f) xs) p.val q.val=xs p.val q.val := by
  let x := assignment (z:=z) (f:=f) xs
  apply List.ext_getElem
  · exact (bitsLength x ..).trans len.symm
  · intro t ht hx
    let i : Positions z f := ⟨p,q,⟨t,by omega⟩⟩
    have assigned : x (position i)=SetMask.atBit (xs p.val q.val) t :=
      injective.extend_apply _ _ i
    have fit_ := fit (f:=f) p.isLt q.isLt i.2.2.isLt
    change address z f p.val q.val+t<total z f at fit_
    simp only [bits,unitSlots,List.getElem_map,List.getElem_range,readAt,promote,dif_pos fit_,Option.elim_some]
    exact assigned.trans (SetMask.atList _ _ hx)

theorem rowSlice {z : ℕ} {f : Widths} (x : Fin (total z f)→Bool) (p q : Fin z) :
    BlockDigits.slice ((ports (total z f) (row z f p.val)).map x)
      (offset (f p.val) q.val) (f p.val q.val)=bits x p.val q.val := by
  rw [rowBits]
  simpa only [bitsLength] using select (bits x p.val) q.isLt

theorem columnSlice {z : ℕ} {f : Widths} (x : Fin (total z f)→Bool) (p q : Fin z) :
    BlockDigits.slice ((ports (total z f) (column z f q.val)).map x)
      (offset (fun j=>f j q.val) p.val) (f p.val q.val)=bits x p.val q.val := by
  rw [columnBits]
  simpa only [bitsLength] using select (fun j=>bits x j q.val) p.isLt

end Ssc.GridBits



-- Prove2me | Definitions.hex_23.hex_2b.Def_SscChunkRead
-- name    : SscChunkRead
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:32.039206+00:00
-- url     : https://prove2.me/theorems/232b96d5-a586-5581-969f-82c60bc74295
-- title:
--   Reading a packet digit
-- statement:
--   Little-endian decoding and sharp rank bounds for a digit stream.

import Definitions.hex_aa.hex_c9.Def_SscChunkChoice

namespace Ssc.D1.ChunkChoice

private theorem headField (w : ℕ) (raw : List Bool) : field w 0 raw=raw.take w := by simp [field]

theorem tailField (w j : ℕ) (raw : List Bool) : field w (j+1) raw=field w j (raw.drop w) := by
  simp only [field,List.drop_drop,Nat.succ_mul,Nat.add_comm w]

def readOne (m : ℕ) (word : List Bool) : Option (Fin (m+1)) :=
  if h : bitsValue word<m+1 then some ⟨_,h⟩ else none

theorem consRead (r m w : ℕ) (raw : List Bool) :
    read (r:=r+1) (m:=m) w raw =
      (readOne m (raw.take w)).bind (fun head=>(read (r:=r) (m:=m) w (raw.drop w)).map (Fin.cons head)) := by
  by_cases head : bitsValue (raw.take w)<m+1
  · simp only [readOne,dif_pos head,Option.bind_some]
    by_cases tail : ∀ i : Fin r,bitsValue (field w i.val (raw.drop w))<m+1
    · have all_ (j : Fin (r+1)) : bitsValue (field w j.val raw)<m+1 := by
        refine Fin.cases ?_ (fun i=>?_) j
        · exact (headField w raw) ▸ head
        · simpa only [Fin.val_succ,tailField] using tail i
      simp only [read,dif_pos all_,dif_pos tail,Option.map_some,Option.some.injEq]
      funext j; refine Fin.cases ?_ (fun i=>?_) j
      · apply Fin.ext; exact congrArg bitsValue (headField w raw)
      · apply Fin.ext; simpa only [Fin.cons_succ,Fin.val_succ] using congrArg bitsValue (tailField w i.val raw)
    · have notAll : ¬∀ i : Fin (r+1),bitsValue (field w i.val raw)<m+1 := by
        intro all_; apply tail; intro i
        simpa only [Fin.val_succ,tailField] using all_ i.succ
      simp only [read,dif_neg notAll,dif_neg tail,Option.map_none]
  · have notAll : ¬∀ i : Fin (r+1),bitsValue (field w i.val raw)<m+1 := fun h=>head (by simpa only [Fin.val_zero,headField] using h 0)
    simp only [read,readOne,dif_neg head,dif_neg notAll,Option.bind_none]

def contribution {R m} [CommSemiring R] (rows : List (R×(Fin m→R))) (w : ℕ) (raw : List Bool) (t : Fin m→ℕ) : R :=
  ((read w raw).map (packetChoice rows t)).getD 0

@[simp] theorem noRows {R m} [CommSemiring R] (w : ℕ) (raw : List Bool) (t : Fin m→ℕ) :
    contribution (R:=R) [] w raw t=if ∀i,t i=0 then 1 else 0 := by simp [contribution,read,packetChoice]

theorem consValue {R m} [CommSemiring R] (row : R×(Fin m→R)) (rows : List (R×(Fin m→R))) (w : ℕ) (raw : List Bool) (t : Fin m→ℕ) :
    contribution (row::rows) w raw t=
      match bitsValue (raw.take w) with
      | 0 => row.1*contribution rows w (raw.drop w) t
      | j+1 => if h : j<m then
          let i : Fin m := ⟨j,h⟩
          if t i=0 then 0 else row.2 i*contribution rows w (raw.drop w) (fun z=>if z=i then t z-1 else t z)
        else 0 := by
  unfold contribution
  change ((read (r:=rows.length+1) w raw).map _).getD 0=_
  rw [consRead]
  cases d : bitsValue (raw.take w) with
  | zero =>
    have yes : readOne m (raw.take w)=some 0 := by simp [readOne,d]
    rw [yes]
    cases h : read (r:=rows.length) (m:=m) w (raw.drop w) <;>
      simp [h,packetChoice,Fin.cons_zero,Fin.cons_succ]
  | succ j =>
    by_cases good : j<m
    · let i : Fin m := ⟨j,good⟩
      have yes : readOne m (raw.take w)=some i.succ := by simp [readOne,d,good,i]
      rw [yes]
      cases h : read (r:=rows.length) (m:=m) w (raw.drop w) <;> by_cases num : t i=0 <;>
        simp [h,packetChoice,good,i,num,show (⟨j,good⟩ : Fin m)=i from rfl,Fin.cons_zero,Fin.cons_succ]
    · have no : readOne m (raw.take w)=none := by simp [readOne,d,good]
      simp [no,good]

end Ssc.D1.ChunkChoice



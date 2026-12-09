-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_snapshot_resident_words
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:27.488278+00:00
-- url     : https://prove2.me/submissions/3803e93c-303b-4745-a696-aa9e0aecad9f

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas

open DynApproxIdx.Main DynBrooks DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

private theorem blankAt {w a s i : ℕ} {c : Config w} (h : ZeroRange c a s) (inside : inSpan a s i) : c.mem i=0:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le inside.1
  exact h _ (by unfold inSpan at inside;omega)
private theorem logBlank {w a s n i : ℕ} {c : Config w} {edits : List Op} (h : EditArray c a s n edits)
    (inside:inSpan a s i) (past:¬inSpan a (7*edits.length) i) : c.mem i=0:=by
  exact blankAt h.2.2 (by unfold inSpan at *;omega)
private theorem textBlank {w a s i : ℕ} {c : Config w} {T : List ℕ} (h : ScanSlot c a s (T.map TextScan.emit))
    (inside:inSpan a s i) (past:¬inSpan a (1+2*T.length) i) : c.mem i=0:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le inside.1
  exact h.slack _ (by rw [List.length_map];unfold inSpan at *;omega) (by unfold inSpan at *;omega)

theorem solution {w : ℕ} (a : Layout) (c : Config w) (T : List ℕ) (edits openEdits : List Op) (n : ℕ)
    (start:Frozen a c T edits) (active:EditArray c a.active a.size n openEdits) (confined:Confined a c) :
    usedCells c ≤ (32+2*T.length+7*(edits.length+openEdits.length):ℕ) :=by
  let lo:=Finset.range 31
  let old:=Finset.Ico a.previous (a.previous+(1+2*T.length))
  let frozen:=Finset.Ico a.frozen (a.frozen+7*edits.length)
  let arriving:=Finset.Ico a.active (a.active+7*openEdits.length)
  let allowed:=lo∪old∪frozen∪arriving
  obtain ⟨text,logs,blank,free⟩:=start
  have sub:{i : ℕ | c.mem i≠0}⊆(allowed:Set ℕ):=by
    intro i nz;change c.mem i≠0 at nz
    by_contra outside
    change i∉lo∪old∪frozen∪arriving at outside
    simp only [Finset.mem_union,not_or] at outside
    obtain ⟨⟨⟨high,notText⟩,notFrozen⟩,notActive⟩:=outside
    have high':31 ≤ i:=by simpa [lo] using high
    have noT:¬inSpan a.previous (1+2*T.length) i:=by simpa [old,inSpan] using notText
    have noF:¬inSpan a.frozen (7*edits.length) i:=by simpa [frozen,inSpan] using notFrozen
    have noA:¬inSpan a.active (7*openEdits.length) i:=by simpa [arriving,inSpan] using notActive
    apply nz
    by_cases p:inSpan a.previous a.size i
    · exact textBlank text p noT
    by_cases r:inSpan a.result a.size i
    · exact blankAt blank r
    by_cases f:inSpan a.frozen a.size i
    · exact logBlank logs f noF
    by_cases n:inSpan a.active a.size i
    · exact logBlank active n noA
    by_cases s:inSpan a.scratch a.size i
    · exact blankAt free s
    exact confined i high' p r f n s
  have bound : allowed.card ≤ 32+2*T.length+7*(edits.length+openEdits.length):=by
    have c1:=Finset.card_union_le lo old
    have c2:=Finset.card_union_le (lo∪old) frozen
    have c3:=Finset.card_union_le (lo∪old∪frozen) arriving
    have l:lo.card=31:=by simp [lo]
    have t:old.card=1+2*T.length:=by simp [old]
    have f:frozen.card=7*edits.length:=by simp [frozen]
    have aa:arriving.card=7*openEdits.length:=by simp [arriving]
    dsimp only [allowed];omega
  exact (Set.encard_mono sub).trans (by rw [Set.encard_coe_eq_coe_finsetCard];exact ENat.natCast_le_natCast.mpr bound)

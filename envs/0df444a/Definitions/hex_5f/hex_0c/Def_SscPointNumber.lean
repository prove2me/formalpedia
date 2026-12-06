-- Prove2me | Definitions.hex_5f.hex_0c.Def_SscPointNumber
-- name    : SscPointNumber
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:03.147711+00:00
-- url     : https://prove2.me/theorems/5f0c8236-f7fb-588c-9e58-10ab9291e672
-- title:
--   Binary point numbering
-- statement:
--   Identify the binary interpolation word of a numerical index and prove that the two maps are inverse.

import Definitions.hex_8d.hex_fc.Def_SscSamplePointTape

namespace Ssc.D1.PointNumber

theorem existsRank {n j : ℕ} (h : j<2^n) : ∃z : Fin n→Bool,WordOrder.rank z=j := by
  have inList : j∈(RingCode.bitWords n).map WordOrder.rank := by rw [WordOrder.ranks]; exact List.mem_range.mpr h
  obtain ⟨z,_,eq⟩ := List.mem_map.mp inList
  exact ⟨z,eq⟩

noncomputable def word (n j : ℕ) : Fin n→Bool :=
  if h : j<2^n then Classical.choose (existsRank h) else fun _=>false

theorem rank {n j : ℕ} (h : j<2^n) : WordOrder.rank (word n j)=j := by
  rw [word,dif_pos h]; exact Classical.choose_spec (existsRank h)

theorem unique {n} {z y : Fin n→Bool} (h : WordOrder.rank z=WordOrder.rank y) : z=y := by
  apply List.ofFn_injective
  rw [←SamplePointTape.recoverWord z,←SamplePointTape.recoverWord y,h]

theorem decode {n} (z : Fin n→Bool) : word n (WordOrder.rank z)=z := by
  apply unique
  apply rank
  simpa only [WordOrder.rank,List.length_reverse,List.length_ofFn] using WordCode.WordCounter.below (List.ofFn z).reverse

end Ssc.D1.PointNumber



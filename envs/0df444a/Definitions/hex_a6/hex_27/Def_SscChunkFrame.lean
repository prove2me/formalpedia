-- Prove2me | Definitions.hex_a6.hex_27.Def_SscChunkFrame
-- name    : SscChunkFrame
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:39.746745+00:00
-- url     : https://prove2.me/theorems/a627c163-7e74-5c0a-a2b2-c63e12bb864f
-- title:
--   The complete state after a fixed-width read
-- statement:
--   The parser consumes the field, clears its scratch addresses and preserves all registers outside the read.

import Definitions.hex_d8.hex_67.Def_SscWordAllocation
import Definitions.hex_08.hex_36.Def_SscWordChunk

namespace Ssc.WordChunk

open WordCode

private theorem atIndex {v} (e : Fin 5 ↪ Fin v) (s : Store v) (i j : Fin 5) (w : List Bool) :
    Function.update s (e i) w (e j)=if j=i then w else s (e j) := by
  by_cases eq : j=i <;> simp_all [Function.update_apply,e.injective.eq_iff]

/-- The frame rule identifies the full final store, including the cleared scratch registers. -/
theorem effect {v} (e : Fin 5 ↪ Fin v) (s : Store v) :
    let n := (s (e width)).length
    let input := s (e src)
    (Allocation.place e program).proc.result s=Function.update (Function.update (Function.update
      (Function.update s (e src) (input.drop n)) (e dst) (padded n input)) (e rev) []) (e count) [] := by
  dsimp only
  funext j
  by_cases inside : ∃i,e i=j
  · obtain ⟨i,rfl⟩ := inside
    have projected : (Allocation.place e program).proc.result s (e i)=program.proc.result (s ∘ e) i :=
      Allocation.atPort e s _ i
    rw [projected]
    obtain ⟨o,rest,clearR,clearC,wd⟩ := run (s ∘ e)
    fin_cases i
    · simpa [atIndex,src,rev,count,dst,width,Function.comp_def] using rest
    · simpa [atIndex,src,rev,count,dst,width,Function.comp_def] using wd
    · simpa [atIndex,src,rev,count,dst,width,Function.comp_def] using o
    · simpa [atIndex,src,rev,count,dst,width,Function.comp_def] using clearR
    · simpa [atIndex,src,rev,count,dst,width,Function.comp_def] using clearC
  · have different (i : Fin 5) : j≠e i := fun eq=>inside ⟨i,eq.symm⟩
    simp only [Function.update_of_ne (different count),Function.update_of_ne (different rev),
      Function.update_of_ne (different dst),Function.update_of_ne (different src)]
    exact Allocation.away e s _ j inside

end Ssc.WordChunk



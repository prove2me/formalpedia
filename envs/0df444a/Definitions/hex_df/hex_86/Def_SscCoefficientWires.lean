-- Prove2me | Definitions.hex_df.hex_86.Def_SscCoefficientWires
-- name    : SscCoefficientWires
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:03.528571+00:00
-- url     : https://prove2.me/theorems/df86e5df-152b-547f-8a8e-23feb655c59c
-- title:
--   Coefficient kernel configuration
-- statement:
--   Install the two quotient kernels from the binary modulus and precision fields in the input.

import Definitions.hex_33.hex_e5.Def_SscTowerWords
import Definitions.hex_66.hex_29.Def_SscWiring

namespace Ssc.D1.CoefficientWires

open WordCode WordRing

def table : List (Fin 139×Fin 12) :=
  [(14,3),(15,4),(46,3),(47,4),(48,6),(78,7),(79,5),(110,7),(111,5),(112,8)]

theorem settings : CoefficientMachine.tower.settings=({14,15,46,47,48,78,79,110,111,112}:Finset (Fin 139)) := by decide

theorem correct {d k p : ℕ} (word : Fin (d+1)→Bool) (r : Store 12) (s : Store 139)
    (h : TowerWords.Ready (List.ofFn word) (p+1) (k+1) r)
    (installed : ∀i j,Wiring.lookup i table=some j → s i=r j) :
    Agrees CoefficientMachine.tower.settings s (CoefficientMachine.parameters d k (p+1) (RingCode.bitVector word)) := by
  let low := RingCode.bitVector (p:=p+1) word
  have deg : r 4=TowerWords.mask (d+1) := by simpa only [List.length_ofFn] using h.degree
  have modulus : r 6=Pointwise.words (TapeCodec.residue (p+1)).write low := h.modulus.trans (TowerWords.modulus p word).symm
  have row : r 7=TowerWords.mask ((d+1)*(p+1)) := by simpa only [List.length_ofFn] using h.row
  have zero : r 8=TowerWords.mask ((k+1)*((d+1)*(p+1))) := by simpa only [List.length_ofFn] using h.zero
  have z : r 8=(TapeCodec.block d k (p+1)).write (RingCode.tower (t:=k) (p+1) low).zero := zero.trans (TowerWords.blockZero low).symm
  intro i hi
  rw [settings] at hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (installed _ 3 rfl).trans h.precision
  · exact (installed _ 4 rfl).trans deg
  · exact (installed _ 3 rfl).trans h.precision
  · exact (installed _ 4 rfl).trans deg
  · exact (installed _ 6 rfl).trans modulus
  · exact (installed _ 7 rfl).trans row
  · exact (installed _ 5 rfl).trans h.order
  · exact (installed _ 7 rfl).trans row
  · exact (installed _ 5 rfl).trans h.order
  · exact (installed _ 8 rfl).trans z

end Ssc.D1.CoefficientWires



-- Prove2me | Definitions.hex_d2.hex_36.Def_SscBlockWords
-- name    : SscBlockWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:03.025085+00:00
-- url     : https://prove2.me/theorems/d2366742-9323-55bf-8ad5-7b42dd540191
-- title:
--   Sizes of coefficient blocks
-- statement:
--   Bound the dense encodings of points, sums and products at the working precision.

import Definitions.hex_32.hex_33.Def_SscSampleStream
import Definitions.hex_8d.hex_fc.Def_SscSamplePointTape

namespace Ssc.D1.BlockWords

open WordCode WordFunction

def represents (d k p : ℕ) (w : List Bool) := ∃v : SampleBlock d k p,w=(TapeCodec.block d k p).write v

theorem width {d k p} (v : SampleBlock d k p) : ((TapeCodec.block d k p).write v).length=(k+1)*((d+1)*p) := by
  let enc := (TapeCodec.residue p).write
  have row (z : Vector (ZMod (2^p)) (d+1)) : (Pointwise.words enc z).length=(d+1)*p :=
    Pointwise.length _ (fun b=>by simp [enc,TapeCodec.residue]) _
  exact Pointwise.length _ row _

theorem length {d k p} {w : List Bool} (h : represents d k p w) : w.length=(k+1)*((d+1)*p) := by
  obtain ⟨z,rfl⟩ := h
  exact width z

theorem integer {d k p} (w : Fin (d+1)→Bool) (z : ℤ) :
    represents d k p (CrossingMachine.embedded (List.ofFn w) p (k+1) z) :=
  ⟨_,GridSample.scalar w (z:ZMod (2^p))⟩

theorem zero {d k p} (w : Fin (d+1)→Bool) : represents d k p (SampleStream.zero (List.ofFn w) p (k+1)) := integer _ _

theorem seed {d k p} (w : Fin (d+1)→Bool) (xs : List Bool) (n : ℕ) :
    represents d k p (SampleStream.seed (List.ofFn w) p (k+1) xs n) := integer _ _

theorem closed (sound : TowerFunction.Sound) (op : WordRing.Op) {d k p} (w : Fin (d+1)→Bool) {x y : List Bool}
    (a : represents d k (p+1) x) (b : represents d k (p+1) y) :
    represents d k (p+1) (TowerFunction.applyWord op (List.ofFn w) (p+1) (k+1) x y) := by
  obtain ⟨x,rfl⟩ := a; obtain ⟨y,rfl⟩ := b
  exact ⟨_,CrossingMachine.alu sound op w x y⟩

theorem fold {A} (good : List Bool→Prop) (vals : List A) (f : List Bool→A→List Bool)
    (closed : ∀a∈vals,∀w,good w→good (f w a)) (init : List Bool) (h : good init) : good (vals.foldl f init) := by
  induction vals generalizing init with
  | nil => exact h
  | cons a as ih =>
    exact ih (fun j hj=>closed j (List.mem_cons_of_mem _ hj)) _ (closed a List.mem_cons_self _ h)

theorem product (sound : TowerFunction.Sound) {d k p} (w : Fin (d+1)→Bool) (xs : List ℕ) (f : Fin 64→List Bool)
    (h : ∀g,represents d k (p+1) (f g)) : represents d k (p+1) (SampleStream.term (List.ofFn w) (p+1) (k+1) xs f) :=
  fold _ _ _ (fun g _ a h0=>closed sound .mul w h0 (h g)) _ (seed ..)

theorem pointLength (deg j p levels : ℕ) : (SamplePointTape.indexed deg j p levels).length=levels*(deg*p) := by
  simp only [SamplePointTape.indexed,SamplePointTape.point,WordChunk.length,SamplePointTape.spelling,List.length_reverse,ChunkChoice.width]

end Ssc.D1.BlockWords



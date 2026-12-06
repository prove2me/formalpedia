-- Prove2me | Definitions.hex_e7.hex_29.Def_SscNumberedChild
-- name    : SscNumberedChild
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:21:26.178668+00:00
-- url     : https://prove2.me/theorems/e729276e-a47d-5585-9c78-b32eeeeda6b2
-- title:
--   Construct a child from numerical addresses
-- statement:
--   Assemble the packet-writer arguments from the parent directory, a grid position, a sample index, a group, and the current exponent tuple.

import Definitions.hex_2b.hex_b6.Def_SscNodeDimensions
import Definitions.hex_8d.hex_fc.Def_SscSamplePointTape
import Definitions.hex_fd.hex_9c.Def_SscChildGeneration

namespace Ssc.D1.NumberedChild

open WordCode WordFunction WordRecords

def env (w layout exponents : List Bool) (M a t g v l j : ℕ) : PacketWriter.Env :=
  let i := padicValNat 2 t
  ![w,natWord v,natWord l,SamplePointTape.indexed w.length j v l,layout,natWord (NodeDimensions.half M a),natWord a,
    natWord i,natWord t,natWord M,natWord g,[],natWord (NodeDimensions.span M a i),exponents]

def build (dir w layout exponents : List Bool) (M a t g v l j : ℕ) :=
  ChildGeneration.stage dir (env w layout exponents M a t g v l j)

variable {n} {dir w layout exp : Store n→List Bool} {m a t g v l j : Store n→ℕ}
noncomputable def routine (alu : BinaryMagnitude.Sound) (D : Routine dir) (W : Routine w) (Y : Routine layout) (X : Routine exp)
    (M : Number m) (A : Number a) (T : Number t) (G : Number g) (P : Number v) (L : Number l) (J : Number j) :
    Routine (fun s=>build (dir s) (w s) (layout s) (exp s) (m s) (a s) (t s) (g s) (v s) (l s) (j s)) := by
  let i := HermiteIndices.level T
  let z := SamplePointTape.number alu (size W) J P L
  let half := NodeDimensions.halfWord M A
  let span := NodeDimensions.spanWord M A i
  let r := Inputs.cons W <| Inputs.cons P <| Inputs.cons L <| Inputs.cons z <| Inputs.cons Y <| Inputs.cons half <|
    Inputs.cons A <| Inputs.cons i <| Inputs.cons T <| Inputs.cons M <| Inputs.cons G <| Inputs.cons (literal []) <|
    Inputs.cons span <| Inputs.cons X Inputs.nil
  apply (ChildGeneration.generate D r alu).convert
  intro s; apply congrArg (ChildGeneration.stage (dir s)); funext k; fin_cases k <;> rfl

variable {ls rs M a d k p : ℕ} (B : ChildGeometry.Group ls rs M a) (w z : Fin (d+1)→Bool) (t : Grid a) (xs : List ℕ)

noncomputable def reference : PacketBirth.Data ls rs M a d k p where
  group := B
  modulus := w
  shift := t
  point := RingCode.pointBlock (RingCode.bitVector w) z
  digit := GlobalModeTape.digits (p':=p+1) B.layout xs

theorem fullEnv (room : packetCopies M a*4096^a*2^a≤3*M) (phase : B.coord.val=gridLevel t)
    (len : xs.length=(GlobalModeTape.labels (p':=p+1) B.layout).size) (sm : ∀v∈xs,v<p+2) :
    env (List.ofFn w) B.tape (ModeCursorTape.nums xs) M a t.val B.target.val (p+1) (k+1) (WordOrder.rank z)=
    ChildGeneration.base (reference (k:=k) (p:=p) B w z t xs) := by
  have bits : SamplePointTape.indexed (List.ofFn w).length (WordOrder.rank z) (p+1) (k+1)=
      (TapeCodec.block d k (p+1)).write (RingCode.pointBlock (RingCode.bitVector w) z) := by
    rw [SamplePointTape.indexed,List.length_ofFn,SamplePointTape.recoverWord,SamplePointTape.asPoint w z]
  have exp := GlobalModeTape.packedDigits (p':=p+1) B.layout xs len sm
  have idx : padicValNat 2 t.val=B.coord.val := phase.symm
  have same := NodeDimensions.exactSpan room B.coord
  unfold env ChildGeneration.base
  dsimp only
  rw [bits, exp, NodeDimensions.exactHalf room, idx, same]
  rfl

end Ssc.D1.NumberedChild



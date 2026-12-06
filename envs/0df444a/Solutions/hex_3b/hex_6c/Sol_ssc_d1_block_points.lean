-- Prove2me | solution 1 for ssc_d1_block_points
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:06.409816+00:00
-- url     : https://prove2.me/submissions/e43ffbc3-ffd4-4c12-90f5-deaedb969800

import Definitions.hex_15.hex_fe.Def_SscArrayTree
namespace BlockPointsProof
open Ssc.D1.RingCode
@[simp] private theorem lookup {A : Type} {n : ℕ} (a : Fin n → A) (i : Fin n) : (Vector.ofFn a).get i=a i := by
  change (Vector.ofFn a)[i.val]=_
  simp

@[simp] private theorem repeated {A : Type} {n : ℕ} (x : A) (i : Fin n) : (Vector.replicate n x).get i=x := by
  change (Vector.replicate n x)[i.val]=_
  simp

private theorem constant {A R : Type} [CommRing R] (ops : Ssc.D1.RingCode A) (read : A → R)
    (zero : read ops.zero=0) (x : A) (root : R) (n : ℕ) : evaluate read root (constantRow ops n x)=read x := by
  unfold evaluate
  rw [Finset.sum_eq_single (0:Fin (n+1))]
  · simp [constantRow]
  · intro j _ ne
    simp [constantRow,ne,zero]
  · simp

end BlockPointsProof

theorem solution (f : Polynomial ℤ) (d k p : ℕ) (low : Vector (ZMod (2^p)) (d+1)) :
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=k) f p
    (∀ x, read (Ssc.D1.RingCode.towerScalar low x)=algebraMap (ZMod (2^p)) _ x) ∧
    ∀ w : Fin (d+1) → Bool, read (Ssc.D1.RingCode.pointBlock low w)=Ssc.D1.samplePoint f (k+1) p w := by
  let g := Ssc.D1.integralModulus f (ZMod (2^p))
  let m := (Polynomial.X : Polynomial (AdjoinRoot g))^(k+1)
  let φ := AdjoinRoot.of g
  let ψ := AdjoinRoot.of m
  let read1 := Ssc.D1.RingCode.evaluate (n:=d+1) φ (AdjoinRoot.root g)
  let first := (Ssc.D1.RingCode.residues p).quotient low
  have z : read1 first.zero=0 := by
    simp [read1,first,φ,Ssc.D1.RingCode.quotient,Ssc.D1.RingCode.residues,Ssc.D1.RingCode.evaluate]
  have embed (x) : Ssc.D1.RingCode.decodeTower f p (Ssc.D1.RingCode.constantRow first k x)=ψ (read1 x) :=
    BlockPointsProof.constant first (fun a => ψ (read1 a)) (by rw [z,map_zero]) x _ k
  refine ⟨?_,?_⟩
  · intro x
    rw [Ssc.D1.RingCode.towerScalar,embed]
    rw [show read1 (Ssc.D1.RingCode.constantRow (Ssc.D1.RingCode.residues p) d x)=φ x from
      BlockPointsProof.constant _ φ (map_zero φ) x _ d]
    rfl
  · intro w
    rw [Ssc.D1.RingCode.pointBlock,embed]
    apply congrArg ψ
    unfold read1 Ssc.D1.RingCode.evaluate Ssc.D1.binaryPoint
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
    simp [Ssc.D1.RingCode.bitVector,φ,g]

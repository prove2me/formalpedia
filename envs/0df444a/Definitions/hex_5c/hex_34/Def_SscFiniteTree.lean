-- Prove2me | Definitions.hex_5c.hex_34.Def_SscFiniteTree
-- name    : SscFiniteTree
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:22.226343+00:00
-- url     : https://prove2.me/theorems/5c34cef4-1122-5097-be44-0bf8d3c463b7
-- title:
--   Contraction with a computed schedule and a streaming leaf
-- statement:
--   Select the binary modulus and a checked placement on each input. The leaves fold the products of the vertex arrays over Boolean assignments, then internal nodes reconstruct the original bits.

import Definitions.hex_ed.hex_95.Def_SscGreedySchedule
import Definitions.hex_a1.hex_40.Def_SscBlockOutput

namespace Ssc.D1

namespace RingCode

/-- Accumulate the two Boolean branches successively, keeping a single output block. -/
def foldBits {X : Type} (ops : RingCode X) : (n : ℕ) → ((Fin n → Bool) → X) → X → X
  | 0, term, acc => ops.add acc (term Fin.elim0)
  | n+1, term, acc =>
    let first := foldBits ops n (fun bits => term (Fin.cons false bits)) acc
    foldBits ops n (fun bits => term (Fin.cons true bits)) first

/-- Read each vertex's incident bits in port order and multiply its encoded entry into
the current assignment's product. -/
def leafProduct {X : Type} {l e : ℕ} (ops : RingCode X) (one : X) (ports : Fin l → List (Fin e))
    (entry : Fin l → List Bool → X) (x : Fin e → Bool) : X :=
  (List.finRange l).foldr (fun v b => ops.mul (entry v ((ports v).map x)) b) one

def leafSum {X : Type} {l r e : ℕ} (ops : RingCode X) (one : X)
    (lp : Fin l → List (Fin e)) (rp : Fin r → List (Fin e))
    (left : Fin l → List Bool → X) (right : Fin r → List Bool → X) : X :=
  ops.foldBits e (fun x => ops.mul (ops.leafProduct one lp left x) (ops.leafProduct one rp right x)) ops.zero

end RingCode

/-- Direct leaf using just finite-precision entry arrays, their products and the streaming
assignment fold. The integral vertex functions specify what each entry read returns. -/
noncomputable def leafBlock {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ)
    (low : Vector (ZMod (2^p)) (d+1)) (G : PortNetwork (integralTower f (k+1))) : SampleBlock d k p :=
  let ops := RingCode.tower (t:=k) p low
  let arr := fun x => RingCode.encodeTower d k mon p (towerTransfer (residueHom p) f (k+1) x)
  ops.leafSum (RingCode.towerScalar low 1) G.leftPort G.rightPort
    (fun i args => arr (G.leftEntry i args)) (fun i args => arr (G.rightEntry i args))

/-- The graph incidences select the unique proposed placement. Leaves enumerate assignments;
internal nodes compute packet coefficients, fold children and interpolate their array values. -/
noncomputable def finiteTree {f : Polynomial ℤ} (mon : f.Monic) (d k : ℕ)
    (low : ∀ p, Vector (ZMod (2^p)) (d+1)) (s depth : ℕ)
    (G : PortNetwork (integralTower f (k+1))) (p : ℕ) : SampleBlock d k p :=
  match greedySchedule s depth G with
  | none => leafBlock mon d k p (low p) G
  | some P =>
    if 0<p ∧ G.edges*(2*2^P.a-1)<2^(d+1) then
      P.blockRecover mon low p (fun H _ v => finiteTree mon d k low s (depth+1) H v)
    else leafBlock mon d k p (low p) G
termination_by G.edges

/-- Select the modulus directly from the scale and read the final array in the original
bit order. At zero precision or zero length the output word is empty. -/
noncomputable def runContraction (C : ℕ) (I : Input) (entry : Entry I) : List Bool := by
  classical
  let d := extensionDegree C I.s-1
  let k := I.ell-1
  exact if len : I.ell=k+1 then
    match selectModulus (d+1) with
    | none => []
    | some word =>
      let f := wordPolynomial (R:=ℤ) word
      if mon : f.Monic then
        let G : PortNetwork (integralTower f (k+1)) := len ▸ rootNetwork I entry mon
        let result := finiteTree mon d k (fun p => RingCode.bitVector (p:=p) word) I.s 0 G I.prec
        (List.finRange (k+1)).flatMap (fun j => (List.finRange I.prec).map (fun b =>
          (((result.get j).get 0).val).testBit b.val))
      else []
  else []

end Ssc.D1



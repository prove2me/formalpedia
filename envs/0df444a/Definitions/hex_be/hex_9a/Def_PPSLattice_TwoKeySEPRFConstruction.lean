-- Prove2me | Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
-- name    : PPSLattice_TwoKeySEPRFConstruction
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:00:18.249376+00:00
-- url     : https://prove2.me/theorems/be9aa13b-7414-5955-94e7-006e4a575ff3
-- title:
--   Fixed-coin two-key tree and multi-bit somewhere-equivocal PRF
-- statement:
--   A concrete binary masked tree generates paired keys and packages independent such pairs into a multi-bit somewhere-equivocal PRF. The final tag is the evaluation bit, so exact equivocation uses a fixed finite coin space. The uniform expansion condition is stated in the mission’s adversary model.
-- source:
--   Hemenway, Jafargholi, Ostrovsky, Scafuro, Wichs, Adaptively Secure Garbled Circuits, Appendix B.2, Algorithms 1–8 and Claims 3–9, https://eprint.iacr.org/2015/1250.pdf#page=29. Goyal–Yadugiri, Theorem 4.3, https://prove2.me/theorems/7d3de116-cd05-403c-9216-d8db58da7694.

import Definitions.hex_e0.hex_9c.Def_PPSLattice_OWFExists
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF

set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

namespace TwoKeyBundle

structure Family where
  keyGen : ℕ → PMF Str
  pairGen : ℕ → Str → PMF (Str × Str)
  eval : Str → Str → Bool

noncomputable def independent {α : Type} (law : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n+1 => law.bind fun a => (independent law n).map (a :: ·)

def normalKey (ks : List Str) : Str := BeyondDS.tup ([false] :: ks)

def pairCode (p : Str × Str) : Str := BeyondDS.tup [p.1,p.2]

def pairDecode (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

def equivKey (xs : Str) (pairs : List (Str × Str)) : Str :=
  BeyondDS.tup [[true], xs, BeyondDS.tup (pairs.map pairCode)]

def getPairs (fs : List Str) : List (Str × Str) :=
  (BeyondDS.untup (fs.getD 2 [])).map pairDecode

def keys (w : Str) : List Str :=
  let fs := BeyondDS.untup w
  if fs.getD 0 [] = [true] then (getPairs fs).map Prod.fst else fs.tail

def chooseKey (T : Family) (xs : Str) (p : Str × Str) (y : Bool) : Str :=
  if T.eval p.1 xs = y then p.1 else p.2

def equivocate (T : Family) (ek ys : Str) : Str :=
  let fs := BeyondDS.untup ek
  normalKey ((getPairs fs).zipWith (chooseKey T (fs.getD 1 [])) ys)

noncomputable def scheme (T : Family) : SEPRF where
  setup lam lo := (independent (T.keyGen lam) lo).map normalKey
  eval key x := (keys key).map (fun k => T.eval k x)
  sim1 lam lo xs := (independent (T.pairGen lam xs) lo).map (equivKey xs)
  sim2 ek ys := PMF.pure (equivocate T ek ys)

end TwoKeyBundle

end PPSLattice

namespace PPSLattice

namespace TwoKeyTree

abbrev Seed (n : ℕ) := Fin n → Bool

abbrev Node (n : ℕ) := Seed n × Bool

abbrev Mask (n : ℕ) := Bool → Bool → Node n

abbrev Expand (n : ℕ) := Seed n → Bool → Node n

abbrev LayerCoins (n : ℕ) := Node n × Seed n × Node n

variable {n : ℕ}

def xorNode (a b : Node n) : Node n := (fun i => xor (a.1 i) (b.1 i), xor a.2 b.2)

def step (g : Expand n) (s : Node n) (m : Mask n) (b : Bool) : Node n :=
  xorNode (g s.1 b) (m b s.2)

def targetRight (r : LayerCoins n) : Node n := (r.2.1, !r.1.2)

def layer (g : Expand n) (s t : Node n) (target : Bool) (r : LayerCoins n) : Mask n :=
  fun branch tag =>
    let raw := g (if tag = s.2 then s.1 else t.1) branch
    let dest := if branch = target then (if tag = s.2 then r.1 else targetRight r) else r.2.2
    xorNode raw dest

def defaultCoins : LayerCoins n :=
  ((fun _ => false, false), (fun _ => false), (fun _ => false, false))

def masks (g : Expand n) (s t : Node n) : Str → List (LayerCoins n) → List (Mask n)
  | [], _ => []
  | b :: tail, coins =>
    let r := coins.headD defaultCoins
    layer g s t b r :: masks g r.1 (targetRight r) tail coins.tail

def follow (g : Expand n) (s : Node n) : List (Mask n) → Str → Node n
  | m :: ms, b :: bs => follow g (step g s m b) ms bs
  | _, _ => s

def evalBit (g : Expand n) (s : Node n) (ms : List (Mask n)) (input : Str) : Bool :=
  (follow g s ms input).2

def keyBits (s : Node n) (ms : List (Mask n)) : Str :=
  let nodeBits := fun p : Node n => List.ofFn p.1 ++ [p.2]
  nodeBits s ++ ms.flatMap fun m =>
    nodeBits (m false false) ++ nodeBits (m false true) ++
    nodeBits (m true false) ++ nodeBits (m true true)

end TwoKeyTree

end PPSLattice

namespace PPSLattice

namespace TwoKeyTree

def nodeWord {n : ℕ} (p : Node n) : Str := List.ofFn p.1 ++ [p.2]

def parseNode (n : ℕ) (w : Str) : Node n :=
  (fun i => w.getD i.val false, w.getD n false)

def layerWord {n : ℕ} (m : Mask n) : Str :=
    BeyondDS.tup [nodeWord (m false false), nodeWord (m false true),
      nodeWord (m true false), nodeWord (m true true)]

def parseLayer (n : ℕ) (w : Str) : Mask n :=
  let fs := BeyondDS.untup w
  fun x t => parseNode n (fs.getD (2*x.toNat+t.toNat) [])

def carrier {n : ℕ} (p : Node n) (ms : List (Mask n)) : Str :=
  BeyondDS.tup (nodeWord p :: ms.map layerWord)

def readCarrier (n : ℕ) (w : Str) : Node n × List (Mask n) :=
  let fs := BeyondDS.untup w
  (parseNode n (fs.getD 0 []), fs.tail.map (parseLayer n))

abbrev ExpansionFamily := (n : ℕ) → Expand n

def evalCarrier (g : ExpansionFamily) (key x : Str) : Bool :=
  let p := readCarrier x.length key
  evalBit (g x.length) p.1 p.2 x

abbrev HonestCoins (n : ℕ) := Node n × (Fin n → Mask n)

abbrev PairCoins (n d : ℕ) := Seed n × Seed n × Bool × (Fin d → LayerCoins n)

noncomputable def honest (n : ℕ) : PMF Str :=
  (PMF.uniformOfFintype (HonestCoins n)).map (fun cs => carrier cs.1 (List.ofFn cs.2))

def pairFromCoins (g : ExpansionFamily) (n : ℕ) (target : Str) (r : PairCoins n target.length) :
    Str × Str :=
  let s : Node n := (r.1, r.2.2.1)
  let t : Node n := (r.2.1, !r.2.2.1)
  let shared := masks (g n) s t target (List.ofFn r.2.2.2)
  (carrier s shared, carrier t shared)

noncomputable def equiv (g : ExpansionFamily) (n : ℕ) (target : Str) : PMF (Str × Str) :=
  (PMF.uniformOfFintype (PairCoins n target.length)).map (pairFromCoins g n target)

noncomputable def family (g : ExpansionFamily) : TwoKeyBundle.Family where
  keyGen := honest
  pairGen := equiv g
  eval := evalCarrier g

end TwoKeyTree

end PPSLattice

namespace PPSLattice.TwoKeyTree

/-- Serialize the two children including their tags, with seed length given by the input word. -/
def expansionWord (g : ExpansionFamily) (w : Str) : Str :=
  let s : Seed w.length := fun i => w.getD i.val false
  nodeWord (g w.length s false) ++ nodeWord (g w.length s true)

/-- The fixed-stretch expansion property in the mission's uniform one-activation experiment. -/
noncomputable def ExpansionPseudorandom (g : ExpansionFamily) : Prop :=
  ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible fun n =>
    |(((AvgPHETH.uniformDist n).bind fun seed =>
      (A.activate n [] (expansionWord g seed)).map fun r => r.2.headD false) true).toReal -
      (((AvgPHETH.uniformDist (2*(n+1))).bind fun word =>
        (A.activate n [] word).map fun r => r.2.headD false) true).toReal|

end PPSLattice.TwoKeyTree



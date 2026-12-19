-- Prove2me | Definitions.hex_1b.hex_5d.Def_QuantumXYFastCheck
-- name    : QuantumXYFastCheck
-- status  : Definition
-- author  : @alingalatan
-- created : 2026-12-18T19:59:02.374113+00:00
-- url     : https://prove2.me/theorems/1b5d6aaf-0cf9-5e31-945f-86f3effdd845
-- title:
--   Primitive recursion for fast evaluation of the XY interval certificate
-- statement:
--   For a natural number $n$, a five-dimensional box $b$ with integer endpoints and a natural number $w$, $\operatorname{checkFast}(n,b,w)$ is a Boolean test of a binary subdivision encoded in $w$, with recursion bounded by $n$. The optimized recursion takes ten integer endpoints separately and distinguishes terminal tests from five coordinates of subdivision using the three low bits of the word. Rewriting the arithmetic and case analysis with primitive operations allows Lean's kernel to evaluate large certificates directly.
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/FastCheck.lean#L19-L417

import Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck

namespace QuantumXY.Refined.Cert
noncomputable section

def maxF (a b : Nat) : Nat := Nat.add a (Nat.sub b a)

def minF (a b : Nat) : Nat := Nat.sub a (Nat.sub a b)

def sel {α : Type} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a

def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a

/-- Evaluate `x` before `k` reads it: the recursor reduces `x+1` to a literal and passes its
predecessor. Calls with equal arguments then become equal terms, which the kernel
computes once in each theorem. -/
def forceN {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k n) (Nat.succ x)

def cDenF (a b : Nat) : Nat :=
  Nat.mul 4450000000 (Nat.add (Nat.add (Nat.mul 2 U) a) b)

def cPlusF (a b : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.mul 1904688279 (Nat.add U a)) (Nat.add U b)) (Nat.mul (Nat.mul
  7921000000 U) U)

def cMinusF (a b : Nat) : Nat :=
  Nat.mul (Nat.mul 3657900000 U) (Nat.add (Nat.add (Nat.mul 2 U) a) b)

def creditAtF (a b : Nat) : Nat :=
  Nat.div (Nat.sub (cPlusF a b) (cMinusF a b)) (cDenF a b)

/-- The part of the numerator of the debt that does not depend on q. -/
def debtBaseF (a b : Nat) : Nat :=
  Nat.add (Nat.mul U (cDenF a b)) (cMinusF a b)

def debtAtF (a b q : Nat) : Nat :=
  Nat.add 1 (Nat.div (Nat.sub (Nat.add (debtBaseF a b) (Nat.mul 15842000000000000 q)) (cPlusF a
  b)) (cDenF a b))

def creditLoF (l h : Nat) : Nat :=
  minF (creditAtF l l) (minF (creditAtF l h) (creditAtF h h))

def debtHiF (l h q : Nat) : Nat :=
  maxF (debtAtF l l q) (maxF (debtAtF l h q) (debtAtF h h q))

def denF (a b t : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul 2 U) U) (Nat.mul (Nat.add a b) U)) 1) (Nat.mul
  (Nat.add a b) t)

def capAtF (a b t : Nat) : Nat :=
  Nat.add 1 (Nat.div (Nat.mul U (Nat.sub (Nat.add (Nat.add (Nat.mul U U) (Nat.mul 40 U)) 1)
  (Nat.mul a b))) (denF a b t))

def capF (l h t : Nat) : Nat :=
  minF (Nat.add 1 (Nat.div (Nat.add U h) 2)) (maxF (capAtF l l t) (maxF (capAtF l h t) (capAtF h h t)))

def phAtF (x : Nat) : Nat :=
  Nat.div (Nat.mul 6366197 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 1091475
  (Nat.pow U 10)) (Nat.mul (Nat.mul 363825 (Nat.pow x 2)) (Nat.pow U 8))) (Nat.mul (Nat.mul
  97020 (Nat.pow x 4)) (Nat.pow U 6))) (Nat.mul (Nat.mul 44352 (Nat.pow x 6)) (Nat.pow U 4)))
  (Nat.mul (Nat.mul 25344 (Nat.pow x 8)) (Nat.pow U 2))) (Nat.mul 16384 (Nat.pow x 10))))
  (Nat.mul 10914750000000 (Nat.pow U 9))

def phF (l h : Nat) : Nat := phAtF (maxF (Nat.sub l U) (Nat.sub U h))

def slopeNumF (r : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 527071776342016
  (Nat.pow U 14)) (Nat.mul (Nat.mul 197651916128256 (Nat.pow r 2)) (Nat.pow U 12))) (Nat.mul
  (Nat.mul 123532447580160 (Nat.pow r 4)) (Nat.pow U 10))) (Nat.mul (Nat.mul 90075743027200
  (Nat.pow r 6)) (Nat.pow U 8))) (Nat.mul (Nat.mul 70934647633920 (Nat.pow r 8)) (Nat.pow U
  6))) (Nat.mul (Nat.mul 58521084297984 (Nat.pow r 10)) (Nat.pow U 4))) (Nat.mul (Nat.mul
  49812589610784 (Nat.pow r 12)) (Nat.pow U 2))) (Nat.mul 43363638277245 (Nat.pow r 14))

def dropNumF (r : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 131767944085504
  (Nat.pow r 3)) (Nat.pow U 12)) (Nat.mul (Nat.mul 98825958064128 (Nat.pow r 5)) (Nat.pow U
  10))) (Nat.mul (Nat.mul 77207779737600 (Nat.pow r 7)) (Nat.pow U 8))) (Nat.mul (Nat.mul
  63053020119040 (Nat.pow r 9)) (Nat.pow U 6))) (Nat.mul (Nat.mul 53200985725440 (Nat.pow r
  11)) (Nat.pow U 4))) (Nat.mul (Nat.mul 45980851948416 (Nat.pow r 13)) (Nat.pow U 2)))
  (Nat.mul 40472729058762 (Nat.pow r 15))

def endpointF (r x : Nat) : Nat :=
  Nat.div (Nat.mul 333544 (Nat.sub (Nat.add (Nat.mul 43687870464000 (Nat.pow U 15)) (Nat.mul
  (slopeNumF r) x)) (Nat.add (dropNumF r) (Nat.mul (Nat.mul 627400769536000 (Nat.pow U 14))
  x)))) (Nat.mul (Nat.mul 100000 671088640000000) (Nat.pow U 14))

def positiveAtF (r a b : Nat) : Nat := minF (endpointF r a) (endpointF r b)

def positiveF (a b : Nat) : Nat := positiveAtF (maxF a (minF 616400 b)) a b

def negativeF (l : Nat) : Nat :=
  Nat.div (Nat.mul 217137144 l) 1000000000

def exF (l h : Nat) : Nat :=
  sel (Nat.ble h U) (negativeF l) (sel (Nat.ble U l) (positiveF (Nat.sub l U) (Nat.sub h U))
    (minF (negativeF l) (positiveF (Nat.sub l U) (Nat.sub h U))))

def dkF (k : Nat) : Nat :=
  Nat.add 1000000 (Nat.mul k k)

def slkF (k : Nat) : Nat :=
  Nat.sub (Nat.mul (Nat.mul 2 (dkF k)) 9349) (Nat.mul 10000 (Nat.mul k k))

def mkF (k : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.mul 2 (dkF k)) 651) U

def pyF (k yh : Nat) : Nat :=
  Nat.add (Nat.mul (slkF k) yh) (Nat.mul (Nat.mul (Nat.mul 10000 U) k) k)

def cPosF (k yh u : Nat) : Nat :=
  sel (Nat.ble (mkF k) (pyF k yh))
    (Nat.add 1 (Nat.div (Nat.mul U (Nat.sub (pyF k yh) (mkF k))) (Nat.mul (Nat.mul 20000 (dkF k)) u))) 0

def cNegF (k yh a : Nat) : Nat :=
  sel (Nat.ble (mkF k) (pyF k yh)) 0
    (Nat.div (Nat.mul U (Nat.sub (mkF k) (pyF k yh))) (Nat.mul (Nat.mul 20000 (dkF k)) a))

def bonusAtF (r k : Nat) : Nat :=
  Nat.div (Nat.mul (Nat.mul 7 (Nat.mul (Nat.mul 2 k) k)) (Nat.sub (Nat.mul U U) (Nat.mul r r)))
  (Nat.mul (Nat.mul 10 (dkF k)) U)

def bonusF (l h k : Nat) : Nat := bonusAtF (maxF (Nat.sub U l) (Nat.sub h U)) k

def gainAtF (p l u a yh w b vh k : Nat) : Nat :=
  Nat.div (Nat.sub
    (Nat.add (Nat.mul (Nat.mul (Nat.mul 20000000 k) (dkF k)) p) (Nat.mul (Nat.mul (Nat.mul 2 k) k) (Nat.add (Nat.add (Nat.mul (Nat.mul 10000 (dkF k)) (Nat.add (cNegF k yh a) (cNegF k vh b))) (Nat.mul (slkF k) l)) (Nat.mul (Nat.mul (Nat.mul 20000 U) k) k))))
    (Nat.mul (Nat.mul (Nat.mul 2 k) k) (Nat.add (Nat.mul (Nat.mul 10000 (dkF k)) (Nat.add (cPosF k yh u) (cPosF k vh w))) (Nat.mul (Nat.mul 20000 (dkF k)) U))))
    (Nat.mul (Nat.mul 10000 (dkF k)) (dkF k))

def gainF (p l u a yh w b vh k : Nat) : Nat :=
  sel (Nat.beq u 0) 0 (sel (Nat.beq w 0) 0 (sel (Nat.beq k 0) 0 (sel (Nat.ble 270 k) 0
    (gainAtF p l u a yh w b vh k))))

def specLoF (sc : Nat) : Nat :=
  Nat.add (Nat.div (Nat.mul (Nat.mul 401024 U) sc) 250000) (Nat.mul 280000 U)

def shareLoF (i j u : Nat) : Nat :=
  Nat.div (Nat.mul (Nat.sub (Nat.mul 189 U) (Nat.mul 89 i)) u) (Nat.sub (Nat.add (Nat.mul 100
  U) 890) (Nat.mul 89 j))

/-- The same bound in the form that the kernel evaluates directly . -/
def tiltLoF (i j k u w : Nat) : Nat := minF (shareLoF i j u) (shareLoF i k w)

/-- The same product in the form that the kernel evaluates directly . -/
def cutLoF (p sc : Nat) : Nat :=
  Nat.div (Nat.mul (Nat.mul 562976 p) sc) 500000

def tPos (d f x : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul 2 d) f) x

def tNeg (d n X : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul 2 d) n) X

def tCost (d f n : Nat) : Nat := Nat.mul d (Nat.add (Nat.mul f f) (Nat.mul n n))

def tUp (d f a : Nat) : Nat := Nat.mul (Nat.mul d f) a

def tDn (d n u : Nat) : Nat := Nat.mul (Nat.mul d n) u

def tLeast (d f u : Nat) : Nat := Nat.mul (Nat.mul d f) u

def tMost (d n a : Nat) : Nat := Nat.mul (Nat.mul d n) a

def tBonus (d l u x n f : Nat) : Nat :=
  Nat.div (Nat.mul (Nat.mul d l) (Nat.pow (Nat.sub (Nat.add (Nat.add u x) n) f) 2)) (Nat.mul 2
  U)

def tCapAt (d l e bonus : Nat) : Nat :=
  sel (Nat.ble (Nat.mul (Nat.mul 2 l) e) (Nat.mul U U))
    (Nat.div (Nat.mul (Nat.mul d l) (Nat.pow e 2)) (Nat.mul 2 U)) bonus

def tCap (d l a x n f bonus : Nat) : Nat := tCapAt d l (Nat.sub (Nat.add (Nat.add a x) n) f) bonus

def tRisk (d l u : Nat) : Nat :=
  Nat.add 1 (Nat.div (Nat.mul (Nat.mul d l) (Nat.pow (Nat.sub U u) 2)) (Nat.mul 4 (Nat.sub U
  l)))

def clearsT (l pos neg cost up dn least most bonus capBonus risk
    l' pos' neg' cost' up' dn' least' most' bonus' capBonus' risk' D W S Z : Nat) : Bool :=
  band (Nat.ble (Nat.succ l) U) (band (Nat.ble (Nat.succ l') U)
  (band (Nat.ble (Nat.mul 2 (Nat.add most most'))
    (Nat.add (Nat.add (Nat.mul 2 (Nat.add least least')) bonus) bonus'))
  (band (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add up up') cost) cost') risk) risk')
    (Nat.add (Nat.add (Nat.mul (Nat.add W Z) U) dn) dn'))
  (band (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul D U) neg) neg') cost) cost')
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul W U) pos) pos') capBonus) capBonus'))
  (Nat.ble
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul D U) neg) neg') cost) cost') (Nat.mul 2 (Nat.add up up')))
    (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.add W S) U) pos) pos') (Nat.mul 2 (Nat.add dn dn'))))))))

def clearsF (u a d x X f n l u' a' d' x' X' f' n' l' D W S Z : Nat) : Bool :=
  clearsT l (tPos d f x) (tNeg d n X) (tCost d f n) (tUp d f a)
    (tDn d n u) (tLeast d f u) (tMost d n a) (tBonus d l u x n f)
    (tCap d l a x n f (tBonus d l u x n f)) (tRisk d l u)
    l' (tPos d' f' x') (tNeg d' n' X') (tCost d' f' n') (tUp d' f' a')
    (tDn d' n' u') (tLeast d' f' u') (tMost d' n' a') (tBonus d' l' u' x' n' f')
    (tCap d' l' a' x' n' f' (tBonus d' l' u' x' n' f')) (tRisk d' l' u')
    D W S Z

def limitF (m x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) U (fun _ _ => Nat.add 1 (Nat.div m x)) x

/-- The first value if f is even, the second otherwise. -/
def evenF (f a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) (Nat.mod f 2)

def valueF (tl th u a yh rl d vh k : Nat) : Nat :=
  (fun g => sel (Nat.beq k 511) (sel (Nat.ble 1300000 tl) (sel (Nat.ble 400000 u)
    (sel (Nat.ble vh 50000) 100000 g) g) g) g)
    (gainF (Nat.add (phF tl th) (bonusF tl th k)) tl u a yh rl d vh k)

def owedF (yl yh vl vh a d : Nat) : Nat :=
  Nat.mul (Nat.sub (Nat.add (debtHiF yl yh a) (debtHiF vl vh d)) 2004000) U

def cutF (tl th yl yh vl vh u a rl d k : Nat) : Nat :=
  cutLoF (tiltLoF th yl vl u rl) (valueF tl th u a yh rl d vh k)

/-- The last test of a leaf that pays the whole price from the matching budget. -/
def plainF (tl th yl yh vl vh u a rl d k : Nat) : Bool :=
  Nat.ble (Nat.sub (owedF yl yh vl vh a d) (cutF tl th yl yh vl vh u a rl d k))
    (Nat.add (Nat.mul U (exF tl th)) (cutF tl th yl yh vl vh u a rl d k))

/-- The triplet test with the two shifts and the two multipliers of the witness. -/
def witnessF (tl th yl yh vl vh u a rl d k f g l l' : Nat) : Bool :=
  clearsF
    u a (lower yl yh) (mid yl yh) (midHi yl yh)
      (evenF f (Nat.div f 2) 0) (evenF f 0 (Nat.div f 2)) l
    rl d (lower vl vh) (mid vl vh) (midHi vl vh)
      (evenF g (Nat.div g 2) 0) (evenF g 0 (Nat.div g 2)) l'
    (Nat.sub (owedF yl yh vl vh a d) (cutF tl th yl yh vl vh u a rl d k))
    (Nat.add (Nat.mul U (exF tl th)) (cutF tl th yl yh vl vh u a rl d k))
    (specLoF (valueF tl th u a yh rl d vh k))
    (Nat.mul (Nat.add (creditLoF yl yh) (creditLoF vl vh)) U)

/-- The last test of a leaf with a triplet witness at each endpoint. -/
def tripletF (tl th yl yh vl vh u a rl d code k : Nat) : Bool :=
  forceN (Nat.mod (Nat.shiftRight code 12) 2097152) fun f =>
  forceN (Nat.mod (Nat.shiftRight code 33) 2097152) fun g =>
  forceN (Nat.mod (Nat.shiftRight code 54) 1048576) fun l =>
  forceN (Nat.mod (Nat.shiftRight code 74) 1048576) (witnessF tl th yl yh vl vh u a rl d k f g l)

/-- The three kinds of leaf. Tag 0 fixes the profile 0. -/
def plainZero (tl th yl yh vl vh u a rl d _code : Nat) : Bool := plainF tl th yl yh vl vh u a rl d 0

def plainAt (tl th yl yh vl vh u a rl d code : Nat) : Bool :=
  forceN (Nat.mod (Nat.shiftRight code 3) 512) (plainF tl th yl yh vl vh u a rl d)

def tripletAt (tl th yl yh vl vh u a rl d code : Nat) : Bool :=
  forceN (Nat.mod (Nat.shiftRight code 3) 512) (tripletF tl th yl yh vl vh u a rl d code)

def tailF (tl th yl yh vl vh u a rl d code : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) plainZero
    (fun t _ => Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) plainAt
      (fun t _ => Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) tripletAt (fun _ _ => plainAt) t) t)
    (Nat.mod code 8) tl th yl yh vl vh u a rl d code

def narrowF (tl th yl yh vl vh rl code m u a d : Nat) : Bool :=
  bor (Nat.ble (Nat.succ a) u) (bor (Nat.ble (Nat.succ d) rl)
    (bor (Nat.ble (Nat.succ m) (Nat.mul u rl)) (tailF tl th yl yh vl vh u a rl d code)))

def leafF (tl th yl yh vl vh ql qh rl rh code : Nat) : Bool :=
  band (Nat.ble yh U) (band (Nat.ble vh U) (band (Nat.ble th (Nat.mul 2 U))
    (forceN (maxF ql rl) fun u =>
      forceN (minF qh (minF (capF yl yh th) (limitF (Nat.mul yh vh) rl))) fun a =>
      forceN (minF rh (minF a (minF (capF vl vh th) (limitF (Nat.mul yh vh) u))))
        (narrowF tl th yl yh vl vh rl code (Nat.mul yh vh) u a))))

/-- A verifier of the subtrees below a node. -/
abbrev Walk : Type := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

def cut3 (ih : Walk) (tl th yl yh vl vh ql qh rl rh p wl wr : Nat) : Bool :=
  band (ih tl p yl yh vl vh ql qh rl rh wl) (ih p th yl yh vl vh ql qh rl rh wr)

def cut4 (ih : Walk) (tl th yl yh vl vh ql qh rl rh p wl wr : Nat) : Bool :=
  band (ih tl th yl p vl vh ql qh rl rh wl) (ih tl th p yh vl vh ql qh rl rh wr)

def cut5 (ih : Walk) (tl th yl yh vl vh ql qh rl rh p wl wr : Nat) : Bool :=
  band (ih tl th yl yh vl p ql qh rl rh wl) (ih tl th yl yh p vh ql qh rl rh wr)

def cut6 (ih : Walk) (tl th yl yh vl vh ql qh rl rh p wl wr : Nat) : Bool :=
  band (ih tl th yl yh vl vh ql p rl rh wl) (ih tl th yl yh vl vh p qh rl rh wr)

def cut7 (ih : Walk) (tl th yl yh vl vh ql qh rl rh p wl wr : Nat) : Bool :=
  band (ih tl th yl yh vl vh ql qh rl p wl) (ih tl th yl yh vl vh ql qh p rh wr)

/-- Read the cut, then split along the axis i+3. Every axis above 6 is read as 7. -/
def splitF (i : Nat) (ih : Walk) (tl th yl yh vl vh ql qh rl rh w : Nat) : Bool :=
  forceN (Nat.mod (Nat.shiftRight w 3) 2097152) fun p =>
    Nat.rec (motive := fun _ => Walk → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) cut3
      (fun i _ => Nat.rec (motive := fun _ => Walk → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) cut4
        (fun i _ => Nat.rec (motive := fun _ => Walk → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) cut5
          (fun i _ => Nat.rec (motive := fun _ => Walk → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) cut6
            (fun _ _ => cut7) i) i) i) i
      ih tl th yl yh vl vh ql qh rl rh p (Nat.shiftRight w 40)
      (Nat.shiftRight w (Nat.add 40 (Nat.mod (Nat.shiftRight w 24) 65536)))

def leafW (_ih : Walk) (tl th yl yh vl vh ql qh rl rh w : Nat) : Bool := leafF tl th yl yh vl vh ql qh rl rh w

def nodeF (ih : Walk) (tl th yl yh vl vh ql qh rl rh w : Nat) : Bool :=
  Nat.rec (motive := fun _ => Walk → Walk) leafW
    (fun i _ => Nat.rec (motive := fun _ => Walk → Walk) leafW
      (fun i _ => Nat.rec (motive := fun _ => Walk → Walk) leafW (fun i _ => splitF i) i) i)
    (Nat.mod w 8) ih tl th yl yh vl vh ql qh rl rh w

/-- The recursor is applied directly: the kernel then needs one reduction for each level. -/
def checkF (n : Nat) : Walk :=
  Nat.rec (motive := fun _ => Walk) (fun _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ ih => nodeF ih) n

/-- The verifier that the generated files call. It evaluates the ten coordinates of the box
and then follows the tree. -/
def checkFast (n : Nat) (b : Box) (w : Nat) : Bool :=
  forceN b.tl fun tl => forceN b.th fun th => forceN b.yl fun yl => forceN b.yh fun yh =>
  forceN b.vl fun vl => forceN b.vh fun vh => forceN b.ql fun ql => forceN b.qh fun qh =>
  forceN b.rl fun rl => forceN b.rh fun rh => checkF n tl th yl yh vl vh ql qh rl rh w

end
end QuantumXY.Refined.Cert



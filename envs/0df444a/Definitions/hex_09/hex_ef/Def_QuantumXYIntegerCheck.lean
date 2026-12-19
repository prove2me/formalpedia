-- Prove2me | Definitions.hex_09.hex_ef.Def_QuantumXYIntegerCheck
-- name    : QuantumXYIntegerCheck
-- status  : Definition
-- author  : @alingalatan
-- created : 2026-12-18T19:58:19.161818+00:00
-- url     : https://prove2.me/theorems/09ef1494-0669-5e18-bf96-42fe73ec5d2b
-- title:
--   Integer subdivision certificates for the weighted XY edge inequality
-- statement:
--   The verifier works with five coordinates $(1+t,y,v,q,r)$ scaled by $U=10^6$. A box stores a lower and an upper integer endpoint for each coordinate. The root is
--   $$
--   [0,2U]\times[0,U]^4.
--   $$
--   The integer tests either exclude a box from the constraints or check the bounds used to pay for the edge. A terminal word supplies the candidate witnesses, including a profile when required. An internal word specifies an axis, a cut and the length of the first child's code.
--
--   The predicate $\mathrm{Cover}(b)$ has two constructors. The first requires the bounded recursive checker on $b$ to return true. The second requires covers of both closed children formed at a common cut. A separate soundness proof relates these integer operations to the real inequality. The verifier uses natural-number arithmetic throughout. See [Galatan, v2, §7](https://doi.org/10.5281/zenodo.25395811).
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/IntegerCheck.lean#L1-L249

/-! The integer certificate checker depends only on Lean's core library.
The bounds on the real expressions are proved separately. The kernel checks each
subtree using only natural-number arithmetic. -/
namespace QuantumXY.Refined.Cert

-- In this file all arithmetic is on naturals. Dispatch directly to the kernel
-- primitives instead of unfolding the typeclass projections at every leaf.
local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:80 (priority := high) " ^ " => Nat.pow
local infixl:75 (priority := high) " >>> " => Nat.shiftRight

def U : Nat := 1000000

/- Endpoint bounds. See StarBounds for soundness. -/
def lower (_l h : Nat) : Nat := 3560000*U/(U+h)
def mid (l _h : Nat) : Nat := (29901*U+118901*l)/178000
def midHi (_l h : Nat) : Nat := 1+(29901*U+118901*h)/178000

def cDen (a b : Nat) : Nat := 4450000000*(2*U+a+b)
def cPlus (a b : Nat) : Nat := 1904688279*(U+a)*(U+b)+7921000000*U*U
def cMinus (a b : Nat) : Nat := 3657900000*U*(2*U+a+b)

def creditAt (a b : Nat) : Nat := (cPlus a b - cMinus a b) / cDen a b
def debtAt (a b q : Nat) : Nat :=
  1 + (U*cDen a b + 15842000000*q*U + cMinus a b - cPlus a b) / cDen a b

def creditLo (l h : Nat) : Nat :=
  min (creditAt l l) (min (creditAt l h) (creditAt h h))

def debtHi (l h q : Nat) : Nat :=
  max (debtAt l l q) (max (debtAt l h q) (debtAt h h q))

-- Adding one to both numerator and denominator is safe since q ≤ 1.
-- This includes the singular endpoint y = t = 1.
def den (a b t : Nat) : Nat := 2*U*U + (a+b)*U + 1 - (a+b)*t
def capAt (a b t : Nat) : Nat :=
  1 + U * (U*U + 40*U + 1 - a*b) / den a b t

def cap (l h t : Nat) : Nat :=
  min (1+(U+h)/2) (max (capAt l l t) (max (capAt l h t) (capAt h h t)))

/- Angular moments. See PhaseBounds for soundness. -/
/-- The even degree-10 polynomial at the point nearest zero, rounded down. -/
def ph (l h : Nat) : Nat :=
  let x := max (l-U) (U-h)
  6366197 * (1091475*U^10 + 363825*x^2*U^8 + 97020*x^4*U^6 +
    44352*x^6*U^4 + 25344*x^8*U^2 + 16384*x^10) / (10914750000000*U^9)

/- For k = 0,...,7 multiply (31415926/40000000)*coeff k by the
common denominator 671088640000000. The (2k+1) and 2k factors give
the slope and minus the intercept of the tangent to t^(2k+1). -/
def slopeNum (r : Nat) : Nat :=
  527071776342016*U^14 + 197651916128256*r^2*U^12 +
  123532447580160*r^4*U^10 + 90075743027200*r^6*U^8 +
  70934647633920*r^8*U^6 + 58521084297984*r^10*U^4 +
  49812589610784*r^12*U^2 + 43363638277245*r^14

def dropNum (r : Nat) : Nat :=
  131767944085504*r^3*U^12 + 98825958064128*r^5*U^10 +
  77207779737600*r^7*U^8 + 63053020119040*r^9*U^6 +
  53200985725440*r^11*U^4 + 45980851948416*r^13*U^2 +
  40472729058762*r^15

def endpoint (r x : Nat) : Nat :=
  333544 * ((43687870464000*U^15 + slopeNum r*x) -
    (dropNum r + 627400769536000*U^14*x)) / (100000*671088640000000*U^14)

def positive (a b : Nat) : Nat :=
  let r := max a (min 616400 b)
  min (endpoint r a) (endpoint r b)

def negative (l : Nat) : Nat := 217137144*l / 1000000000

/-- Lower bound for J θ times the phase excess. -/
def ex (l h : Nat) : Nat :=
  if h ≤ U then negative l else if U ≤ l then positive (l-U) (h-U)
  else min (negative l) (positive (l-U) (h-U))

/- Profile scores. See ScoreBounds for soundness. -/
def dk (k : Nat) : Nat := 1000000 + k*k
def slk (k : Nat) : Nat := 2 * dk k * 9349 - 10000 * (k*k)
def mk (k : Nat) : Nat := 2 * dk k * 651 * U

def cPos (k yh u : Nat) : Nat :=
  let py := slk k * yh + 10000 * U * k*k
  if mk k ≤ py then 1 + U * (py - mk k) / (20000 * dk k * u) else 0

def cNeg (k yh a : Nat) : Nat :=
  let py := slk k * yh + 10000 * U * k*k
  if mk k ≤ py then 0 else U * (mk k - py) / (20000 * dk k * a)

/-- The extra angular reward is smallest at the endpoint farthest from zero.
Intervals are stored in the shifted coordinate 1+t. -/
def bonus (l h k : Nat) : Nat :=
  let r := max (U-l) (h-U)
  7*(2*k*k)*(U*U-r*r)/(10*dk k*U)

def gain (p l u a yh w b vh k : Nat) : Nat :=
  if u == 0 || w == 0 || k == 0 || 269 < k then 0 else
    let d := dk k
    let kk2 := 2*k*k
    let n := 20000000*k*d*p +
      kk2*(10000*d*(cNeg k yh a + cNeg k vh b) + slk k * l + 20000*U*k*k)
    let m := kk2*(10000*d*(cPos k yh u + cPos k vh w) + 20000*d*U)
    (n - m) / (10000*d*d)

def specLo (sc : Nat) : Nat := 401024*U*sc/250000 + 280000*U

/- Edge shares. See TiltBound for soundness. -/
def shareLo (i j u : Nat) : Nat :=
  (189*U-89*i)*u / (100*U+890-89*j)

def tiltLo (i j k u w : Nat) : Nat := min (shareLo i j u) (shareLo i k w)

/- Matching contribution. See TiltPot for soundness. -/
def cutLo (p sc : Nat) : Nat := 562976*p*sc/500000

/- Supporting planes. See TripletPay for soundness. -/
/-- u ≤ q ≤ a, d ≤ scale, x ≤ center ≤ X. The shift is (f−n)/U. -/
structure Tile where
  u : Nat
  a : Nat
  d : Nat
  x : Nat
  X : Nat
  f : Nat
  n : Nat
  l : Nat

namespace Tile

def pos (b : Tile) := 2*b.d*b.f*b.x
def neg (b : Tile) := 2*b.d*b.n*b.X
def cost (b : Tile) := b.d*(b.f*b.f+b.n*b.n)
def up (b : Tile) := b.d*b.f*b.a
def dn (b : Tile) := b.d*b.n*b.u
def least (b : Tile) := b.d*b.f*b.u
def most (b : Tile) := b.d*b.n*b.a
def bonus (b : Tile) := b.d*b.l*(b.u+b.x+b.n-b.f)^2/(2*U)

/-- At the middle corner, use the upper transition endpoint when the
projection coefficient increases no faster than the edge price. -/
def capBonus (b : Tile) :=
  let e := b.a+b.x+b.n-b.f
  if 2*b.l*e ≤ U*U then b.d*b.l*e^2/(2*U) else b.bonus

def risk (b : Tile) := 1+b.d*b.l*(U-b.u)^2/(4*(U-b.l))

end Tile

def clearsBox (b g : Tile) (D W S Z : Nat) : Bool :=
  decide (b.l < U) && decide (g.l < U) &&
  decide (2*(b.most+g.most) ≤ 2*(b.least+g.least)+b.bonus+g.bonus) &&
  decide (b.up+g.up+b.cost+g.cost+b.risk+g.risk ≤ (W+Z)*U+b.dn+g.dn) &&
  decide (D*U+b.neg+g.neg+b.cost+g.cost ≤ W*U+b.pos+g.pos+b.capBonus+g.capBonus) &&
  decide (D*U+b.neg+g.neg+b.cost+g.cost+2*(b.up+g.up) ≤
    (W+S)*U+b.pos+g.pos+2*(b.dn+g.dn))

/-- Adjacent closed rectangles may overlap at a cut. The first coordinate is 1+t. -/
structure Box where
  tl : Nat
  th : Nat
  yl : Nat
  yh : Nat
  vl : Nat
  vh : Nat
  ql : Nat
  qh : Nat
  rl : Nat
  rh : Nat

def root : Box := ⟨0,2*U,0,U,0,U,0,U,0,U⟩

def leftBox (b : Box) (i p : Nat) : Box :=
  if i = 3 then {b with th := p} else if i = 4 then {b with yh := p}
  else if i = 5 then {b with vh := p} else if i = 6 then {b with qh := p}
  else {b with rh := p}

def rightBox (b : Box) (i p : Nat) : Box :=
  if i = 3 then {b with tl := p} else if i = 4 then {b with yl := p}
  else if i = 5 then {b with vl := p} else if i = 6 then {b with ql := p}
  else {b with rl := p}

def limit (m x : Nat) : Nat := if x = 0 then U else 1+m/x

def tile (u a yl yh f l : Nat) : Tile :=
  let v := f/2
  ⟨u, a, lower yl yh, mid yl yh, midHi yl yh,
    if f%2 = 0 then v else 0, if f%2 = 0 then 0 else v, l⟩

/-- Evaluate a natural argument before passing it on. The kernel reduces
`Nat.add x 1` to a numeral on closed inputs, then uses its predecessor in `k`.
Thus boxes with the same endpoint share reductions such as `ph tl th` even
when they reached it by different paths. On variables this is just `k x`
by definition, as checked by `leaf_eq` in LeafSound. -/
private def withNat (x : Nat) (k : Nat → Bool) : Bool :=
  Nat.casesOn (motive := fun _ => Bool) (Nat.add x 1) false k

private def accept (tl th yl yh vl vh ql qh rl rh code k : Nat) : Bool :=
  withNat (max ql rl) fun u =>
  withNat (min qh (min (cap yl yh th) (limit (yh*vh) rl))) fun a =>
  withNat (min rh (min a (min (cap vl vh th) (limit (yh*vh) u)))) fun d =>
  let owed := (debtHi yl yh a + debtHi vl vh d - 2004000)*U
  let value := if k = 511 ∧ 1300000 ≤ tl ∧ 400000 ≤ u ∧ vh ≤ 50000 then 100000
    else gain (ph tl th + bonus tl th k) tl u a yh rl d vh k
  let cut := cutLo (tiltLo th yl vl u rl) value
  let due := owed - cut
  let cash := U*ex tl th + cut
  decide (yh ≤ U) && decide (vh ≤ U) && decide (th ≤ 2*U) &&
  (decide (a < u) || decide (d < rl) || decide (yh*vh < u*rl) ||
    if code % 8 = 2 then
      withNat ((code >>> 12)%2097152) fun f => withNat ((code >>> 54)%1048576) fun l =>
      withNat ((code >>> 33)%2097152) fun g => withNat ((code >>> 74)%1048576) fun m =>
      clearsBox (tile u a yl yh f l) (tile rl d vl vh g m)
        due cash (specLo value) ((creditLo yl yh + creditLo vl vh)*U)
    else decide (due ≤ cash))

def leaf (b : Box) (code : Nat) : Bool :=
  withNat b.tl fun tl => withNat b.th fun th =>
  withNat b.yl fun yl => withNat b.yh fun yh =>
  withNat b.vl fun vl => withNat b.vh fun vh =>
  withNat b.ql fun ql => withNat b.qh fun qh =>
  withNat b.rl fun rl => withNat b.rh fun rh =>
  withNat (if code % 8 = 0 then 0 else (code >>> 3) % 512) fun k =>
  accept tl th yl yh vl vh ql qh rl rh code k

/-- The code suggests an axis and a cut, or witnesses for a single box.
No assumptions on the encoding, the producer or the cut are required. -/
def check : Nat → Box → Nat → Bool
  | 0, _, _ => false
  | Nat.succ n, b, w =>
    let i := w % 8
    let p := (w >>> 3) % 2097152
    let len := (w >>> 24) % 65536
    if i < 3 then leaf b w else
      check n (leftBox b i p) (w >>> 40) &&
      check n (rightBox b i p) (w >>> (40+len))

/-- Small subtrees can be evaluated independently. An outer split has
the same semantics as one read by the recursive verifier. -/
inductive Cover : Box → Prop
  | verified {b : Box} (n w : Nat) (h : check n b w = true) : Cover b
  | join {b : Box} (i k : Nat) (hl : Cover (leftBox b i k)) (hr : Cover (rightBox b i k)) : Cover b

end QuantumXY.Refined.Cert



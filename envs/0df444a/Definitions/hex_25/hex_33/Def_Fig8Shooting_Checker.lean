-- Prove2me | Definitions.hex_25.hex_33.Def_Fig8Shooting_Checker
-- name    : Fig8Shooting_Checker
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-12T15:15:33.956027+00:00
-- url     : https://prove2.me/theorems/2533021b-1daf-5a79-b535-3ab28330b402
-- title:
--   Interval shooting checker for the figure-eight (kernel-evaluable)
-- statement:
--   Kernel-evaluable data structures and algorithms (core Lean only, no Mathlib) for a computer-assisted existence proof of the figure-eight choreography of the planar three-body problem with unit masses.
--
--   **Interval arithmetic.** An interval `IV` is a pair of integers $(\ell, h)$ read as the real interval $[\ell/2^{80}, h/2^{80}]$. Addition, subtraction, negation, multiplication (with outward rounding by floor/ceiling division by $2^{80}$), squaring, reciprocal, square root (integer Newton iteration with verified lower/upper roots), hull and inflation are defined exactly on integers. `P2` is a pair of intervals (a box in $\mathbb{C}$), `St` is a box for the state $(q_0,q_1,q_2,v_0,v_1,v_2)\in\mathbb{C}^6$.
--
--   **Integrator.** `step` performs one time step of length $h = \tau_0/400$, $\tau_0 = 6.32591398/12$: it searches for an a-priori box `B` (Picard enclosure check `findBox`) on which every pair of bodies is at distance $> 1/2$, then returns the third-order Taylor enclosure with jerk remainder, and evaluates a user check on `B`. `run` iterates it.
--
--   **Secant layer.** `Row` / `SM` hold interval matrices whose rows enclose the difference of two trajectories as a linear form in the difference $w = z - z'$ of shooting parameters $z \in \mathbb{R}^4$; `stepS` / `runS` propagate them along with the boxes.
--
--   **Concrete data.** `Xinit r` is the box of initial Euler configurations $q = (0, p, -p)$, $v = (-2u, u, u)$ with $(\operatorname{Re}p, \operatorname{Im}p, \operatorname{Re}u, \operatorname{Im}u)$ within $r/2^{80}$ of the centre `Z0..Z3` $\approx (0.97000, -0.24309, -0.46620, -0.43237)$; `chkNear` / `chkFar` are the lobe-shape checks (signs of real parts and of $\operatorname{Im}(\bar q\,\dot q)$) evaluated on each a-priori box.
--
--   These definitions carry no mathematical claims; the soundness of the arithmetic and of the integrator is proved in the solution of `Figure8.chenciner_montgomery`.
-- source:
--   Own computer-assisted proof of Chenciner, A. & Montgomery, R., "A remarkable periodic solution of the three-body problem in the case of equal masses", Annals of Math. 152 (2000) 881-901, https://arxiv.org/abs/math/0011268 (existence of the figure-eight); method in the spirit of Kapela, T. & Zgliczyński, P., "The existence of simple choreographies for the N-body problem - a computer assisted proof", Nonlinearity 16 (2003) 1899-1918, https://arxiv.org/abs/math/0304404

/-!
# Interval-arithmetic shooting checker for the figure-eight (computational part)

Exact integer fixed-point interval arithmetic (scale `2^80`), a Taylor-model integrator with
a-priori enclosures for the regularized planar three-body problem (`step`, `run`), a secant
(sensitivity) layer (`stepS`, `runS`) and the concrete initial box / checks used in the
computer-assisted proof of the Chenciner--Montgomery figure-eight. No Mathlib: everything here is
kernel-evaluable with `decide +kernel`. Soundness is proved elsewhere.
-/


/-! Int fixed-point interval arithmetic (scale 2^80) and its soundness. -/

namespace Fig8C

def S : Int := 2 ^ 80
def S2 : Int := 2 ^ 160

structure IV where
  lo : Int
  hi : Int
deriving Repr, DecidableEq

def IV.add (a b : IV) : IV := ⟨a.lo + b.lo, a.hi + b.hi⟩
def IV.sub (a b : IV) : IV := ⟨a.lo - b.hi, a.hi - b.lo⟩
def IV.neg (a : IV) : IV := ⟨-a.hi, -a.lo⟩
def fdiv (x : Int) : Int := x / S
def cdiv (x : Int) : Int := -((-x) / S)
def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)
def IV.mul (a b : IV) : IV :=
  ⟨fdiv (min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)),
   cdiv (max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi))⟩
def IV.sq (a : IV) : IV :=
  if 0 ≤ a.lo then ⟨fdiv (a.lo * a.lo), cdiv (a.hi * a.hi)⟩
  else if a.hi ≤ 0 then ⟨fdiv (a.hi * a.hi), cdiv (a.lo * a.lo)⟩
  else ⟨0, cdiv (max (a.lo * a.lo) (a.hi * a.hi))⟩
/-- `1/a`, meaningful for `0 < a.lo` -/
def IV.inv (a : IV) : IV := ⟨S2 / a.hi, -((-S2) / a.lo)⟩

def newton : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | k + 1, n, r => newton k n ((r + n / r) / 2)
def nsqrt (n : Nat) : Nat := if n = 0 then 0 else newton 12 n (2 ^ (Nat.log2 n / 2 + 1))
def sqLo (n : Nat) : Nat := if nsqrt n * nsqrt n ≤ n then nsqrt n else 0
def sqHi (n : Nat) : Nat := if n ≤ (nsqrt n + 1) * (nsqrt n + 1) then nsqrt n + 1 else n + 1
def IV.sqrt (a : IV) : IV :=
  ⟨(sqLo (a.lo.toNat * S.toNat) : Int), (sqHi (a.hi.toNat * S.toNat) : Int)⟩
def IV.hull (a b : IV) : IV := ⟨min a.lo b.lo, max a.hi b.hi⟩
def IV.infl (a : IV) (e : Int) : IV := ⟨a.lo - e, a.hi + e⟩
def IV.inside (a b : IV) : Bool := decide (b.lo < a.lo) && decide (a.hi < b.hi)

end Fig8C


/-! The kernel-evaluable checker (definitions only). -/

namespace Fig8C

structure P2 where
  x : IV
  y : IV
deriving Repr, DecidableEq

def P2.add (a b : P2) : P2 := ⟨a.x.add b.x, a.y.add b.y⟩
def P2.sub (a b : P2) : P2 := ⟨a.x.sub b.x, a.y.sub b.y⟩
def P2.neg (a : P2) : P2 := ⟨a.x.neg, a.y.neg⟩
def P2.smul (c : IV) (a : P2) : P2 := ⟨c.mul a.x, c.mul a.y⟩
def P2.hull (a b : P2) : P2 := ⟨a.x.hull b.x, a.y.hull b.y⟩
def P2.infl (a : P2) (e : Int) : P2 := ⟨a.x.infl e, a.y.infl e⟩
def P2.inside (a b : P2) : Bool := a.x.inside b.x && a.y.inside b.y

def r2 (d : P2) : IV := d.x.sq.add d.y.sq
def r3 (d : P2) : IV := (r2 d).mul (r2 d).sqrt
/-- the pair is separated by more than 1/2, and the denominators are positive -/
def pairOK (d : P2) : Bool := decide (S / 4 < (r2 d).lo) && decide (0 < (r3 d).lo)
def force (d : P2) : P2 := d.smul (r3 d).inv
def three : IV := ⟨3 * S, 3 * S⟩
def jforce (d e : P2) : P2 :=
  let ri := (r3 d).inv
  let c := (three.mul ((d.x.mul e.x).add (d.y.mul e.y))).mul (ri.mul (r2 d).inv)
  ⟨(e.x.mul ri).sub (d.x.mul c), (e.y.mul ri).sub (d.y.mul c)⟩

structure St where
  q0 : P2
  q1 : P2
  q2 : P2
  v0 : P2
  v1 : P2
  v2 : P2
deriving Repr, DecidableEq

def St.map (f : P2 → P2) (s : St) : St := ⟨f s.q0, f s.q1, f s.q2, f s.v0, f s.v1, f s.v2⟩
def St.zip (f : P2 → P2 → P2) (s t : St) : St :=
  ⟨f s.q0 t.q0, f s.q1 t.q1, f s.q2 t.q2, f s.v0 t.v0, f s.v1 t.v1, f s.v2 t.v2⟩
def St.inside (s t : St) : Bool :=
  s.q0.inside t.q0 && s.q1.inside t.q1 && s.q2.inside t.q2 &&
  s.v0.inside t.v0 && s.v1.inside t.v1 && s.v2.inside t.v2

def okSt (B : St) : Bool :=
  pairOK (B.q1.sub B.q0) && pairOK (B.q2.sub B.q0) && pairOK (B.q2.sub B.q1)

def acc0 (B : St) : P2 := (force (B.q1.sub B.q0)).add (force (B.q2.sub B.q0))
def acc1 (B : St) : P2 := (force (B.q2.sub B.q1)).sub (force (B.q1.sub B.q0))
def acc2 (B : St) : P2 := ((force (B.q2.sub B.q0)).add (force (B.q2.sub B.q1))).neg

def jrk0 (B : St) : P2 :=
  (jforce (B.q1.sub B.q0) (B.v1.sub B.v0)).add (jforce (B.q2.sub B.q0) (B.v2.sub B.v0))
def jrk1 (B : St) : P2 :=
  (jforce (B.q2.sub B.q1) (B.v2.sub B.v1)).sub (jforce (B.q1.sub B.q0) (B.v1.sub B.v0))
def jrk2 (B : St) : P2 :=
  ((jforce (B.q2.sub B.q0) (B.v2.sub B.v0)).add (jforce (B.q2.sub B.q1) (B.v2.sub B.v1))).neg

/-- one Picard map `x + [0,h] f(B)` -/
def picard (h0 : IV) (x B : St) : St :=
  ⟨x.q0.add (B.v0.smul h0), x.q1.add (B.v1.smul h0), x.q2.add (B.v2.smul h0),
   x.v0.add ((acc0 B).smul h0), x.v1.add ((acc1 B).smul h0), x.v2.add ((acc2 B).smul h0)⟩

def findBox : Nat → IV → St → St → Option St
  | 0, _, _, _ => none
  | k + 1, h0, x, B =>
    if okSt B && x.inside B && (picard h0 x B).inside B then some B
    else findBox k h0 x (((picard h0 x B).zip P2.hull B).map (fun p => p.infl (2 ^ 40)))

/-- Taylor polynomial with jerk remainder -/
def taylor (h h2 h3 : IV) (x B : St) : St :=
  ⟨(((x.q0.add (x.v0.smul h)).add ((acc0 x).smul h2)).add ((jrk0 B).smul h3)),
   (((x.q1.add (x.v1.smul h)).add ((acc1 x).smul h2)).add ((jrk1 B).smul h3)),
   (((x.q2.add (x.v2.smul h)).add ((acc2 x).smul h2)).add ((jrk2 B).smul h3)),
   ((x.v0.add ((acc0 x).smul h)).add ((jrk0 B).smul h2)),
   ((x.v1.add ((acc1 x).smul h)).add ((jrk1 B).smul h2)),
   ((x.v2.add ((acc2 x).smul h)).add ((jrk2 B).smul h2))⟩

/-- time-step data: `h`, `h²/2`, `h³/6` and `[0,h]` as intervals -/
structure HD where
  h : IV
  h2 : IV
  h3 : IV
  h0 : IV

/-- one validated step; `chk` is an extra property demanded of the a priori box -/
def step (d : HD) (chk : St → Bool) (x : St) : Option (St × St) :=
  match findBox 30 d.h0 x (x.map (fun p => p.infl (2 ^ 40))) with
  | none => none
  | some B => if okSt x && chk B then some (B, taylor d.h d.h2 d.h3 x B) else none

def run (d : HD) (chk : St → Bool) : Nat → St → Option St
  | 0, x => some x
  | k + 1, x => match step d chk x with
    | none => none
    | some (_, y) => run d chk k y

end Fig8C


/-! Secant (sensitivity) layer of the checker: definitions. -/

namespace Fig8C

structure Row where
  c0 : IV
  c1 : IV
  c2 : IV
  c3 : IV
deriving Repr, DecidableEq

def Row.zip (f : IV → IV → IV) (a b : Row) : Row := ⟨f a.c0 b.c0, f a.c1 b.c1, f a.c2 b.c2, f a.c3 b.c3⟩
def Row.add (a b : Row) : Row := Row.zip IV.add a b
def Row.sub (a b : Row) : Row := Row.zip IV.sub a b
def Row.neg (a : Row) : Row := ⟨a.c0.neg, a.c1.neg, a.c2.neg, a.c3.neg⟩
def Row.smul (c : IV) (a : Row) : Row := ⟨c.mul a.c0, c.mul a.c1, c.mul a.c2, c.mul a.c3⟩
def Row.hull (a b : Row) : Row := Row.zip IV.hull a b
def Row.infl (a : Row) (e : Int) : Row := ⟨a.c0.infl e, a.c1.infl e, a.c2.infl e, a.c3.infl e⟩
def Row.inside (a b : Row) : Bool :=
  a.c0.inside b.c0 && a.c1.inside b.c1 && a.c2.inside b.c2 && a.c3.inside b.c3
def IV.ne (a : IV) : Bool := decide (a.lo ≤ a.hi)
def Row.ne (a : Row) : Bool := a.c0.ne && a.c1.ne && a.c2.ne && a.c3.ne

structure PR where
  x : Row
  y : Row
deriving Repr, DecidableEq

def PR.add (a b : PR) : PR := ⟨a.x.add b.x, a.y.add b.y⟩
def PR.sub (a b : PR) : PR := ⟨a.x.sub b.x, a.y.sub b.y⟩
def PR.neg (a : PR) : PR := ⟨a.x.neg, a.y.neg⟩
def PR.smul (c : IV) (a : PR) : PR := ⟨a.x.smul c, a.y.smul c⟩
def PR.hull (a b : PR) : PR := ⟨a.x.hull b.x, a.y.hull b.y⟩
def PR.infl (a : PR) (e : Int) : PR := ⟨a.x.infl e, a.y.infl e⟩
def PR.inside (a b : PR) : Bool := a.x.inside b.x && a.y.inside b.y
def PR.ne (a : PR) : Bool := a.x.ne && a.y.ne

structure SM where
  q0 : PR
  q1 : PR
  q2 : PR
  v0 : PR
  v1 : PR
  v2 : PR
deriving Repr, DecidableEq

def SM.map (f : PR → PR) (s : SM) : SM := ⟨f s.q0, f s.q1, f s.q2, f s.v0, f s.v1, f s.v2⟩
def SM.zip (f : PR → PR → PR) (s t : SM) : SM :=
  ⟨f s.q0 t.q0, f s.q1 t.q1, f s.q2 t.q2, f s.v0 t.v0, f s.v1 t.v1, f s.v2 t.v2⟩
def SM.inside (s t : SM) : Bool :=
  s.q0.inside t.q0 && s.q1.inside t.q1 && s.q2.inside t.q2 &&
  s.v0.inside t.v0 && s.v1.inside t.v1 && s.v2.inside t.v2
def SM.ne (s : SM) : Bool :=
  s.q0.ne && s.q1.ne && s.q2.ne && s.v0.ne && s.v1.ne && s.v2.ne

/-- the 2×2 symmetric block `I/|d|³ - 3 d dᵀ/|d|⁵` -/
structure Blk where
  b11 : IV
  b12 : IV
  b22 : IV

def blk (d : P2) : Blk :=
  let ri := (r3 d).inv
  let r5 := ri.mul (r2 d).inv
  ⟨ri.sub ((three.mul d.x.sq).mul r5), ((three.mul (d.x.mul d.y)).mul r5).neg,
   ri.sub ((three.mul d.y.sq).mul r5)⟩

def bapp (b : Blk) (D : PR) : PR :=
  ⟨(D.x.smul b.b11).add (D.y.smul b.b12), (D.x.smul b.b12).add (D.y.smul b.b22)⟩

def G01 (B : St) (T : SM) : PR := bapp (blk (B.q1.sub B.q0)) (T.q1.sub T.q0)
def G02 (B : St) (T : SM) : PR := bapp (blk (B.q2.sub B.q0)) (T.q2.sub T.q0)
def G12 (B : St) (T : SM) : PR := bapp (blk (B.q2.sub B.q1)) (T.q2.sub T.q1)
def AT0 (B : St) (T : SM) : PR := (G01 B T).add (G02 B T)
def AT1 (B : St) (T : SM) : PR := (G12 B T).sub (G01 B T)
def AT2 (B : St) (T : SM) : PR := ((G02 B T).add (G12 B T)).neg

def secPic (h0 : IV) (B : St) (N T : SM) : SM :=
  ⟨N.q0.add (T.v0.smul h0), N.q1.add (T.v1.smul h0), N.q2.add (T.v2.smul h0),
   N.v0.add ((AT0 B T).smul h0), N.v1.add ((AT1 B T).smul h0), N.v2.add ((AT2 B T).smul h0)⟩

def findT : Nat → IV → St → SM → SM → Option SM
  | 0, _, _, _, _ => none
  | k + 1, h0, B, N, T =>
    if T.ne && N.inside T && (secPic h0 B N T).inside T then some T
    else findT k h0 B N (((secPic h0 B N T).zip PR.hull T).map (fun p => p.infl (2 ^ 40)))

/-- intermediate enclosure of the position block over the step -/
def tq2 (d : HD) (h2I : IV) (B : St) (N T : SM) : SM :=
  ⟨(N.q0.add (N.v0.smul d.h0)).add ((AT0 B T).smul h2I),
   (N.q1.add (N.v1.smul d.h0)).add ((AT1 B T).smul h2I),
   (N.q2.add (N.v2.smul d.h0)).add ((AT2 B T).smul h2I), N.v0, N.v1, N.v2⟩

def nstepN (d : HD) (h2I : IV) (B : St) (N T : SM) : SM :=
  let U := tq2 d h2I B N T
  ⟨((N.q0.add (N.v0.smul d.h)).add ((AT0 B T).smul d.h2)),
   ((N.q1.add (N.v1.smul d.h)).add ((AT1 B T).smul d.h2)),
   ((N.q2.add (N.v2.smul d.h)).add ((AT2 B T).smul d.h2)),
   N.v0.add ((AT0 B U).smul d.h), N.v1.add ((AT1 B U).smul d.h), N.v2.add ((AT2 B U).smul d.h)⟩

/-- combined step: box state and secant matrix -/
def stepS (d : HD) (h2I : IV) (chk : St → Bool) (x : St) (N : SM) : Option (St × St × SM) :=
  match step d chk x with
  | none => none
  | some (B, y) =>
    match findT 30 d.h0 B N (N.map (fun p => p.infl (2 ^ 40))) with
    | none => none
    | some T => some (B, y, nstepN d h2I B N T)

def runS (d : HD) (h2I : IV) (chk : St → Bool) : Nat → St → SM → Option (St × SM)
  | 0, x, N => some (x, N)
  | k + 1, x, N => (stepS d h2I chk x N).bind fun r => runS d h2I chk k r.2.1 r.2.2

end Fig8C


/-! Concrete data for the figure-eight certificate. -/

namespace Fig8C

def ivp (n : Int) : IV := ⟨n, n⟩
def Z0 : Int := 1172663311588454870914153
def Z1 : Int := -293874793209446951086167
def Z2 : Int := -563605672953951426503349
def Z3 : Int := -522698095150837148160326
def RR : Int := 604462909807314587353

/-- initial box for parameters in `[Zk - R, Zk + R]` (scale `2^80`) -/
def Xinit (r : Int) : St :=
  ⟨⟨ivp 0, ivp 0⟩, ⟨⟨Z0 - r, Z0 + r⟩, ⟨Z1 - r, Z1 + r⟩⟩, ⟨⟨-Z0 - r, -Z0 + r⟩, ⟨-Z1 - r, -Z1 + r⟩⟩,
   ⟨⟨-2 * Z2 - 2 * r, -2 * Z2 + 2 * r⟩, ⟨-2 * Z3 - 2 * r, -2 * Z3 + 2 * r⟩⟩,
   ⟨⟨Z2 - r, Z2 + r⟩, ⟨Z3 - r, Z3 + r⟩⟩, ⟨⟨Z2 - r, Z2 + r⟩, ⟨Z3 - r, Z3 + r⟩⟩⟩

def X0 : St := Xinit RR
def Xpt : St := Xinit 0

def erow (k : Nat) (c : Int) : Row :=
  ⟨ivp (if k = 0 then c else 0), ivp (if k = 1 then c else 0), ivp (if k = 2 then c else 0),
   ivp (if k = 3 then c else 0)⟩
def zrow : Row := ⟨ivp 0, ivp 0, ivp 0, ivp 0⟩
def N0 : SM := ⟨⟨zrow, zrow⟩, ⟨erow 0 S, erow 1 S⟩, ⟨erow 0 (-S), erow 1 (-S)⟩,
  ⟨erow 2 (-2 * S), erow 3 (-2 * S)⟩, ⟨erow 2 S, erow 3 S⟩, ⟨erow 2 S, erow 3 S⟩⟩

/-- `h = τ/400`, `τ = 6.32591398/12` -/
def hd : HD := ⟨⟨1593241821475654355997, 1593241821475654355998⟩,
  ⟨1049865699165990220, 1049865699165990221⟩, ⟨461205562741431, 461205562741432⟩,
  ⟨0, 1593241821475654355998⟩⟩
def h2I : IV := ⟨0, 1049865699165990221⟩

def imcI (p v : P2) : IV := (p.x.mul v.y).sub (p.y.mul v.x)
def IV.sub' (a b : IV) : Bool := decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)
def P2.sub' (a b : P2) : Bool := a.x.sub' b.x && a.y.sub' b.y

def allChk (B : St) : Bool :=
  decide (0 < B.q1.x.lo) && decide (B.q2.x.hi < 0) && decide ((imcI B.q1 B.v1).hi < 0) &&
    decide (0 < (imcI B.q2 B.v2).lo)
def chkFar (B : St) : Bool :=
  allChk B && decide (0 < B.q0.x.lo) && decide ((imcI B.q0 B.v0).hi < 0)

def Vlit : P2 := ⟨⟨1125984308214077320953572, 1150548857354393461733432⟩,
  ⟨1015872636824203040655916, 1046610238654983775022704⟩⟩
def Jlit : P2 := ⟨⟨3204336107111883256068728, 4087676091169682523643920⟩,
  ⟨-5427317256265494033190932, -4915285490228569084676316⟩⟩
def chkNear (B : St) : Bool := allChk B && B.v0.sub' Vlit && (jrk0 B).sub' Jlit

end Fig8C



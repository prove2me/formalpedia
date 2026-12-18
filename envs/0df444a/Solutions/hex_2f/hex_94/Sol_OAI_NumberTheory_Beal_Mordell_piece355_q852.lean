-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece355_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:46.173773+00:00
-- url     : https://prove2.me/submissions/a90c2773-a2c5-4bcb-adb7-dfbdee74c8eb

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_f1.hex_aa.Thm_OAI_NumberTheory_Beal_Mordell_Check_fast_eq_q852
import Theorems.hex_5d.hex_75.Thm_OAI_NumberTheory_Beal_Mordell_Check_sound_q852

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificate

Kernel-checked proof of the finite exclusion. Each large integer literal
below is a tape of witness data for a piece of the search. We rely on Lean
kernel reduction on naturals. Each piece certifies that the optimized
checker returned exactly 1 (success) on its interval and tape: this proof
of equality is just reflexivity.

The Python in the comment is for reproducibility of the data; **not**
used by Lean and **not** needed to trust the proof.

### How the data was found (explanation only)

The checker proofs don't depend on any of this. To find a witness for a
form, exponent, and line information (if applicable), the idea is:

* Look for a projective root of the cubic mod T (respecting the line
  mod 3 when supplied). Use Newton lifting. For a simple starting value,
  use coordinates adapted to the Hessian, which should have rank one
  mod |z|: take a basis v,w with H(v) a unit and w in the kernel.
  One can then expect F(v+xw) to look quite linear mod |z|. If 3 divides
  z, divide out a 3 and use the line for any ambiguity.
* Take the lattice of vectors aligned with the root mod T (mod T/3 if
  divisible by 3). We choose a short vector in the lattice in a suitable
  metric via binary lattice reduction, and take the primitive part.
  This is to trade off good archimedean behavior against large gcd of
  F with T (still giving a good lower bound on the determinant).
* For a radial witness, use the same positive metric as in Reduction.
  For angular witnesses targeting L < H(t) ≤ U, seek vectors near each
  real projective root r. Heuristic: write x = h(r,p), y = det(p,r).
  By the bracket and syzygy,

      H(p) = (x² − z y²) / H(r),
      F(p)² = y² (3 x² + z y²)² / H(r)³.

  Near r, dividing the left side of the angular test inequality by
  2 H(p)² gives approximately

      (T² x² + 9 U L² y²) / H(r).

  Thus a natural metric for the shortest-vector call. Limit the band
  width by trial and error, to have the checks pass.
-/

/-
Python 3.10+. Prints the section between BEGIN/END markers below.

from math import gcd, isqrt

TOP = 93750000000
DIRS = ((1,0), (0,1), (1,1), (1,-1))
BIAS = 2**19

def add(p, n, q):
    return p[0] + n*q[0], p[1] + n*q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def dehom(p):
    x, y = p
    n = gcd(x, y) * (-1 if x < 0 else 1)
    return x//n, y//n

def gauss(p, q, dot):
    # Shorten q by p; repeat until reduced.
    a, b, c = dot(p,p), dot(p,q), dot(q,q)
    for _ in range(1000):
        if a > c:
            a, c, p, q = c, a, q, p
        if 2*abs(b) <= a:
            return p, q
        k = (2*b + a) // (2*a)
        q = add(q, -k, p)
        c += k*(k*a - 2*b)
        b -= k*a
    raise ValueError("reduction")

def lattice(Z, F, dot, T, line):
    # Find F(v + Xw) = 0 mod T. Adapt the basis to make this easy.
    v = next((1,y) for y in range(Z) if gcd(Z, dot((1,y), (1,y))) == 1)
    k = dot(v,(0,1))*pow(dot(v,v), -1, Z) % Z
    w = add((0,1), -k, v)
    g = gcd(Z,3)
    # Interpolate F(v + Xw)/g. Then linear start and Newton lift.
    a, d = F(v)//g, F(w)//g
    plus, minus = F(add(v,1,w))//g, F(add(v,-1,w))//g
    b, c = (plus-minus)//2 - d, (plus+minus)//2 - a
    s = Z//g
    x = -a*pow(b, -1, s) % s
    if line and s % 3:
        x = next(t for t in range(x,3*s,s) if det(add(v,t,w), line) % 3 == 0)
        s *= 3
    while s < T//g:
        # All prime factors now present.
        s = gcd(s*s, T//g)
        deriv = b + x*(2*c + x*3*d)
        x = (x - (a+x*(b+x*(c+x*d)))*pow(deriv, -1, s)) % s
    return add(v,x,w), add((0,0),s,w)

def roots(a,b,c,d,z):
    # Integer approximations to real roots used to aim witnesses.
    D = 2**180
    if a == 0:
        yield (1,0)
        if z < 0:
            v = isqrt((9*c*c - 12*b*d)*D*D)
            yield (-3*c*D-v, 6*b*D)
            yield (-3*c*D+v, 6*b*D)
        return
    extrema = []
    if z < 0:
        v = isqrt((b*b - a*c)*D*D)
        extrema = [(-b*D-v)//a, (-b*D+v)//a]
    stop = (2 + 3*b + 3*abs(c) + abs(d))*D
    b,c,d = 3*b*D, 3*c*D**2, d*D**3
    up = True
    for lo,hi in zip([-stop]+extrema, extrema+[stop]):
        while hi-lo > 1:
            x = (lo+hi)//2
            if (d+x*(c+x*(b+x*a)) >= 0) == up:
                hi = x
            else:
                lo = x
        yield (hi,D)
        up = not up

def solve(tape, z, roots, F, dot, m, T, line):
    Z, weight = abs(z), z + abs(z)

    def metric(r,s,t):
        return lambda p,q: s*dot(p,r)*dot(q,r) + t*det(p,r)*det(q,r)

    radial_metric = dot if z < 0 else metric(roots[0], 1, z)
    p,q = gauss(*lattice(Z, F, dot, T, line), radial_metric)

    def stats(v):
        f,h = F(v), dot(v,v)
        k = 1 if line and det(v,line) % 3 == 0 else 3
        n = gcd(T,f)
        return f,h, n//gcd(n, 3*(k*h)**m), h**3 + weight*f*f

    def emit(b, vectors):
        tape.append((7,b))
        for x,y in vectors:
            n = max(x.bit_length()-1, y.bit_length())
            tape.extend([(6,n), (n+1,x), (n+1,y + 2**n)])

    def band(L,U):
        vs = []
        for r in roots:
            t,_ = gauss(p,q, metric(r, T*T, 9*U*L*L))
            v = dehom(t)
            f,h,M,S = stats(v)
            if 2*(L*L*U*f*f + T*T*S) >= (M*L*h)**2:
                return
            vs.append(v)
        if z < 0:
            r,s,t = vs
            if dot(r,s)*dot(s,t)*dot(t,r) > 0:
                return
        return vs

    v = dehom(p)
    f,h,M,S = stats(v)
    b = next(i for i in range(64,-1,-1)
             if S*(2**(3*i) + weight*T*T) < (Z*M*M)**3)
    emit(b, [v])
    while b < 64:
        for i in range(64,b,-1):
            vs = band(2**b, 2**i)
            if vs:
                emit(i, vs)
                b = i
                break
        else:
            raise ValueError("band")

def leaf(a,b,c,d,tape):
    # Mirrors 'form', 'sieve'. If no tape, just for chunk cost.
    if (b*c-a*d) % 2:
        return 2
    A,B,C = b*b-a*c, (b*c-a*d)//2, c*c-b*d
    z = B*B-A*C
    Z = abs(z)
    cost = 4
    if Z<2 or 3*A*A > 4*Z or 27*a**4 > 256*Z or gcd(A,B,C) != 1:
        return cost

    def F(p):
        x,y = p
        return a*x**3 + 3*x*y*(b*x+c*y) + d*y**3

    def dot(p,q):
        (x,y),(u,v) = p,q
        return A*x*u + B*(x*v+y*u) + C*y*v

    aims = None
    for m in range(5,84):
        T = Z**m
        if T*T*Z > 2**167:
            break
        cost += 5
        if Z % 3:
            lines = [None] if any(F(v)%9 in (T%9, -T%9) for v in DIRS) else []
        else:
            lines = [v for v in DIRS if F(v)%9 == 0 and dot(v,v)%3]
        for r in lines:
            cost += 9 if T.bit_length() > 60 else 25
            if tape is not None:
                if aims is None:
                    aims = list(roots(a,b,c,d,z))
                solve(tape, z, aims, F, dot, m, T, r)
    return cost

def digit_info(pref):
    if not pref:
        return 3750000000, 25, lambda a: a
    if len(pref)==1:
        a, = pref
        return 150000000, (a or 14), lambda b: b-(a==0)
    if len(pref)==2:
        a,b = pref
        return 300000, (445 if a else 2*b), lambda c: 222-(b*b-a*c) if a else c
    a,b,c = pref
    bound = 37169 if a else min(37169, 204*b*b)
    A = b*b-a*c

    def digit(d):
        t = b*c-a*d
        if 2*b*A-a*t < 0:
            return -1
        return max(-1, 4*bound + t*t - 4*A*(c*c-b*d))

    return 1, 8*bound+1, digit

def scan(left, right, tape, pref=(), key=0):
    # Mirrors 'search'. Emit tape and yield cost events.
    if len(pref)==4:
        yield key, leaf(*pref,tape)
        return
    w,n,digit = digit_info(pref)

    def lower(k):
        x,y = -BIAS, BIAS-1
        while y-x > 1:
            m = (x+y)//2
            if digit(m) < k:
                x = m
            else:
                y = m
        return y

    yield key, 8
    i = lower(min(n, max(0,(left-key)//w)))-1
    j = lower(min(n, (right-key+w-1)//w))
    if tape is not None:
        tape.extend([(20,i+BIAS), (20,j+BIAS)])
    for x in range(i+1,j):
        yield from scan(left, right, tape, pref+(x,), key+w*digit(x))

def chunks():
    left = cost = 0
    for key,c in scan(0, TOP, None):
        if cost+c > 3000 and key > left:
            yield left,key
            left,cost = key,0
        cost += c
    yield left,TOP

def join(i,j,depth=0):
    if i+1 == j:
        return f"piece{i}"
    m = (i+j)//2
    sep = ("\n" + "  "*(depth+2)) if j-i > 4 else " "
    return "(Chunk.join" + sep + join(i,m,depth+1) + sep + join(m,j,depth+1) + ")"

def generate():
    for i,(left,right) in enumerate(chunks()):
        tape = []
        for _ in scan(left, right, tape):
            pass
        n = 1
        for b,x in reversed(tape):
            n = n*2**b + x
        print(f"private theorem piece{i} : Chunk {left} {right} :=\n"
              f"  certify {hex(n)} (by inline_nat_rfl)\n")
    print("public theorem exclusion : Exclusion :=")
    print("  Chunk.all\n  " + join(0,i+1))

generate()

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

private theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) :
    Chunk l r := by
  rw [Check.fast_eq_q852] at h
  exact Check.sound_q852 ⟨tape, h.symm ▸ Nat.one_ne_zero⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem piece355_q852_oai : Chunk 11600178252 11602100932 :=
  certify 0x5db4d20c779b4ada1f815d0ca27bcb7e6880fc0992f14828d1513a33a566811c65d70e111df20bd01b1fa6bba0de067dd81b5c447afb527cf0ec0978c5315dd77ae382080c74c592199a640ecf8823d500eead8fc87d2bd69ff3aee2721f89784f49140d5602427fc0370efdf2481b333bd4e4d0a4b3ff0c0d68e7993a75b1bbdbf869e05f15d65d50662342b85112166fe5107d1ec5a0fce54e6cf63341285e7ce1b479c453f4403fa536f7316d05a7ba0c0d060701b3c97f4b6eea758c70177bc71d565d544ba72381379a7e76ab9dd7e3d019eb7f67ebed6c5a26092065b8ee3785c691403f02833633c1b39a30cc989205168469f6065390e4077b39e1ec34940eb7e062e23c3e43ec4c4c9040179148a3ddf56a59608100d9476f27e78430fc0f05c4220c0d0766017f991062e2af58c2c303492d9ceb0000007200f81f531f0776d8d1040e96affedb49f18147e06f65f4a1b0ef5a9ff43027696a233272eb072061ec6c4ed22937f78c3025d3488784a2011bc98a005637de8f91e47e064301a4df9d6dd5d61317a0400263fff0422fdc7faf7c8f9597b240c4de38c6be157eb9fa69605638206a588eab987d140f17424a1f8d8759d52280f32fd07eeb514e32745039b7be5d6ee060d9161818b76395dc8518cf1b0c0ac87e1e93b2140e6f67e681efa075be976f0b8ec0d9b8f5cb7ae17f4a222805f175964a5a0678cb0c0b3666c4aea832257607eabb32ca6b2a11744c7032ee3b924fd312637a0735dfa2bb6de21523f03fc4a1fb3b2038e2d0c92019d66823132ea608f40de127faec50789e6e0803c3302db7f34953901a749d437d02253eae18110476c25666d7f422c501bf416179225f71b819ac0d325a1cf7bdd4c502697a45ff8f3a51b80ee90bc55f4ed6a95af1c0800787ffdecc04d5352b8c3c10efb9604495a70f17944741fc89340a1c36f2f3a059617ce59606591bd37ce49a28dfdbcb0210b596fe7ac85bf7cc920688c49426fa0a90fc09240a34b17d5f721297c75648118f2720acaa0e4cb10c0dae345008960d3fc018e05060bb422ca695053040a5215f719ab99cd47e0627a0c7daf7ddeffb0403eb7dcba04d6aa71e816b64f6c2b31df087c103aa40502afd38676f1479a0692b910742ffa3419664b0353063d9d6c455893409205476b6eb3c32cf03b03dbabe081be156063ee3818b42198bc20db96ec0e23325e27f809685af2480dca1d1384b02fe390097dec6307fee0be5f8046f794fcf8ec14b12a490330e3963b12a3c747a06b8ceede70b26317e4300ba4dac0057bbc5a182065717695c73fe1543f017f6717ed818032db218152e01a5c7f53d0ef24503c7c411a594d2775e88a02f23f15b31d87bd8e43007b2586a98362c7bc48a06e3b8cca4247dbc810403d67e2dcd27051c7062810d4d607d5a70de3903bac6c6f582bf5bb328a013c761b5508bc65b011408007a7ffef7fff27ffee80003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11600178252) (instOfNatNat (nat_lit 11600178252))) (@OfNat.ofNat Nat (nat_lit 11602100932) (instOfNatNat (nat_lit 11602100932))) (@OfNat.ofNat Nat (nat_lit 894235628666368378225619951711075149424406026884757542367079608942445519279275647244013695483622947609730099725291494469459776382911618564867659779154141373303738279623472586988826096293777760250543192341579647772115122412700372055797074829579001601887379445371036540526360656602763668517311052355182037508951894974862812923003570225301972998831289250186307673254006702739013091276626660990818262770026342600597825069003632799157777458947770956751353371547977538030447324349624964314873390961903337187504587317196103682522106337944888907587662998160737148802226369927997439514563165495918702545138617061760365199513865361940315281314420784514047233491426384555433370699906457521182956801189857656310450849512575955064767753523031978701073593400890083501852106039804284205223910089285119608082204438871054188562793266503506722910069934939924275261913566672415583426952922525352635668358015379075660011779319627646968402021578767160210331825001682300659923411455120868695805262407003467729760180102248824949134753796320300096363794510370986818224480748381494653482739617470095779520744465325916672774143815533202173723981475119997108839746419644048206922554920076140868482950352804347909311160150581025223735305877871883153499757584021576907936662581554626074792141406560222156616167737406270997356146119343278252560456895829798506378712083926399742535924955971582273965478517215785258701784050116608687088334746538055982874869319017710078428095088670105217326184323421677315564522302350345842556970767771211023440144356178185106201686898513871790276686136258574191299357915735203456677591146229809263200754893498627475143568402608968838385275511486418313267276263128843323859269569576586358009106670166434479439887011844732342402180411068548760694659367845457218836755130715004913503943734892410108832180618148765595498485292253069761271488032958050831509254334384906999470632294558712181363156212331624057717124850074766699827782899098162179612693043112936615632996723257869572557039789377275046067594501121988447929877336296042782372983960362136961645830180630634751473292031322635597277421787160495826055431988056404731749597985386109395536865305870938822212493732495950922297852127223386624630194143095217107364219870618610533245986873123805627902563506911622999799728904378332573964221976996077896730925945325335930437454758107669695094214255128736384765469992556711717661102519458089056794782036318700364681035995363101294237847294691951341334262719808610768960542777298494872978229229641415601707637474982743906833605078529907909311164055135732765779186990710786) (instOfNatNat (nat_lit 894235628666368378225619951711075149424406026884757542367079608942445519279275647244013695483622947609730099725291494469459776382911618564867659779154141373303738279623472586988826096293777760250543192341579647772115122412700372055797074829579001601887379445371036540526360656602763668517311052355182037508951894974862812923003570225301972998831289250186307673254006702739013091276626660990818262770026342600597825069003632799157777458947770956751353371547977538030447324349624964314873390961903337187504587317196103682522106337944888907587662998160737148802226369927997439514563165495918702545138617061760365199513865361940315281314420784514047233491426384555433370699906457521182956801189857656310450849512575955064767753523031978701073593400890083501852106039804284205223910089285119608082204438871054188562793266503506722910069934939924275261913566672415583426952922525352635668358015379075660011779319627646968402021578767160210331825001682300659923411455120868695805262407003467729760180102248824949134753796320300096363794510370986818224480748381494653482739617470095779520744465325916672774143815533202173723981475119997108839746419644048206922554920076140868482950352804347909311160150581025223735305877871883153499757584021576907936662581554626074792141406560222156616167737406270997356146119343278252560456895829798506378712083926399742535924955971582273965478517215785258701784050116608687088334746538055982874869319017710078428095088670105217326184323421677315564522302350345842556970767771211023440144356178185106201686898513871790276686136258574191299357915735203456677591146229809263200754893498627475143568402608968838385275511486418313267276263128843323859269569576586358009106670166434479439887011844732342402180411068548760694659367845457218836755130715004913503943734892410108832180618148765595498485292253069761271488032958050831509254334384906999470632294558712181363156212331624057717124850074766699827782899098162179612693043112936615632996723257869572557039789377275046067594501121988447929877336296042782372983960362136961645830180630634751473292031322635597277421787160495826055431988056404731749597985386109395536865305870938822212493732495950922297852127223386624630194143095217107364219870618610533245986873123805627902563506911622999799728904378332573964221976996077896730925945325335930437454758107669695094214255128736384765469992556711717661102519458089056794782036318700364681035995363101294237847294691951341334262719808610768960542777298494872978229229641415601707637474982743906833605078529907909311164055135732765779186990710786)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece355_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece355_q852_oai

-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece370_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:04.431598+00:00
-- url     : https://prove2.me/submissions/d3b4cbda-3f24-4278-905a-08b67773a195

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
private theorem piece370_q852_oai : Chunk 11629145528 11632775032 :=
  certify 0xa0dc1886edb86cf1124700bacc0c292f0c6219eb92030a07c5ef7cab4597784b01dd3dc1efeb10489bb0e5812130f9b4307c4f5ce91c08459b46ff17e3863a08139427fc7fec25e80fdc9017dc593f06dd00c5dc2380bff22bc92efc564aec50273a353e8321738386492062ef32064cd6ec3444c7023875d117bbf5df71d638070f880d8f2c52116c849017a843d10b151a285e6381bbc4ba1d209616fb691c02f5040ae560b8a1f288e0611904a5e405581c44301b9f5623f9f88dc81f810fa6fbc9b48d8a62bd1c07f2f67fdb56e29ccd2280a9c254923ed344d1c71c0085691146aeaba006228182485b17ca998b56cc500fd288528e09fd001e181197384ef575a99dcfc03cb2a9ca4802680f7e01921b6a9bc5bcb470447029359a766b03409b81000ed000494324db4230fb5b94ec500f294a6b6aabb3708f06580c68a707a1d790480a8f2c0995ab1596c3bee932e648094c0d89ad8f51549994902ed05d3e6ef4aca106e380d8ce4370393dcdc777c9020c88846ee3b076dad238128cd0701d307bfd0271c0594aa45e58fc7fd8418e018708740c0d27ca4b2c700f4453edcd406e539523807933285be0ff7c287c500d64faad9ca1a732808a039f34e061c32be9032470200222000887df77c1b4a843dc66180348307ff6a75770bfd32c0c2965b44080e64d0a02481b6d307f87c025b358c500d0e575af3fb6dace392580a6f9b9aae4e9fcf0c832c029f885c39da7b61f82248066f1bed35f3103738450254ba5577f6c4fe717692018080475f59d84482430253a1d45265f8f81b6a380e3a71816fac4dc14711c02ca52ebe9e55cb9e038e069e40e9831c21d4b5c3030fec6b5e5adf97ea32380daa759d7d04b3dc6171c01fb4e0ac82d5079e208052b8239743826191a71c07bfc09e96a0166ed486004ffd635329db54729140b621f5f431d261a8163d565667a0c1b4b145017de7c676e6cecc12f2380cd6c9985e39cb8512c50252f67c41e081110bd8a028e2e6b53d963876911408d34a0ff49cbcce1e80c7b6f7c0cf78ef1490c0bec7008c73ea57827860283005496288e186c2c87a0686e496c76df9168c4303b8f5b5592ee3f91d802fb1a20bb6b8cc7670c08008b8002076b9bdc53a18a030e9b9603a72a9d5bbbe0873023240c89ea89abb5c0bb318e4810847ffb0e9ee10ca09c9021fa403693585b15d8125fdf0f5dc071d31df1c0b142debddb9876b40628161be731ba803839f3c500fdc4218f196b58a982067a465a5c5f1d677cc300fd6ece299a0a95d748a005106a5c9ec301757040710fc5cca12fa9b33860177f876fa7331e3430409513e4a95c740e4c608114484c8cde18eb76c10348daf8ca8bd6be55f810011d0003d927c67f9d99e4b3a0112c0b7e1f4e22eddbea1cf496018a2338e5cfbf4d6724701b2f20983d47656514139a069a85db295b53dbd8412403dc13ca72c6cf65dcd8e00a6e5176eceb64ef6a32404bb47ef9fa2daa06648e0596585145fd65266df1408008f80071800148000e80003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11629145528) (instOfNatNat (nat_lit 11629145528))) (@OfNat.ofNat Nat (nat_lit 11632775032) (instOfNatNat (nat_lit 11632775032))) (@OfNat.ofNat Nat (nat_lit 204931659537129554560946670885699766804799638843788735520907976085043603513178678972041383360370285287784177215489823768539807858210547394000068897087992108366411885005554338061191673305415333021837689387985826556504128565944202480507383267086133496302677914612240680259435020746518306687726737609360262197639929457111529049985360739365852980638081674601214272683138373508134726766423578993608819352639084062201419215932904080317256454591868016175147981589264161655219903906174741024534790237237044799368826006617860626651919772002823248320631053787965262754357165994019815339797175928437890845319251835967200836845808592616332545746563325539399883038814407141339150951147103010089063309238856287110448734025525371632980037604412221117201730924268491625705894705979219584063972066833241913187323379882358445654488537296727036717010514604346186950686448505981666869417419510717667488275055758035679711517989427895448378542851575737847014779574019798888863856537625898671701771923673326691012631292970795570040260380684221639156647991436527113840190697511840317436425427612144154238803929320786106355165424986275037726180335926863279079324690639218200726676488924841963480034469636806832075847489559901784402658706474581514501198428829734085872036252383835620172933786238896826840428908460236301398970650379636014677479524795458632758514730200337616156968809048247055140948936794527041800272606752384997488838959584799756376753587499400956940957746388159713798830682377240774044384648761517046991236212993221548933965679499259560184535636229374370415672210521328214952635198732930717788193964549310428897015872805700596047478908803402489593093778872991026592673786203561006529206309023780264996245746886716248120251048350454316258915645359894265536683178198741442477113655060369879753660678336353573844416991202652042996540900768120487099748128685875025287065868444273917899056506530874161670551910099321472288466687218797517028703649785605641733970326712699723501390280651773561025415763153713940199859917414333113152287575453673081021895853669376638651281696306761932004196639278422397297315661377652653867046752874906626569686844616023728850173722166613355038552819641537669235133455221501441824121969564480282556901597083425605466162395042341120745792736762119419513441267480008431833637833005060227115522019346428235101681245470255756737881374035724128154554697756394423068064909035677547829360220143742085058068742865906394036833902930888174621015452139934290124096863258025708696132991279022963079294010643618767491171934341978586041465950560217258238847416243081434043355658156247906953355768644822604648860777168752808183557526030743056366913553472527269890) (instOfNatNat (nat_lit 204931659537129554560946670885699766804799638843788735520907976085043603513178678972041383360370285287784177215489823768539807858210547394000068897087992108366411885005554338061191673305415333021837689387985826556504128565944202480507383267086133496302677914612240680259435020746518306687726737609360262197639929457111529049985360739365852980638081674601214272683138373508134726766423578993608819352639084062201419215932904080317256454591868016175147981589264161655219903906174741024534790237237044799368826006617860626651919772002823248320631053787965262754357165994019815339797175928437890845319251835967200836845808592616332545746563325539399883038814407141339150951147103010089063309238856287110448734025525371632980037604412221117201730924268491625705894705979219584063972066833241913187323379882358445654488537296727036717010514604346186950686448505981666869417419510717667488275055758035679711517989427895448378542851575737847014779574019798888863856537625898671701771923673326691012631292970795570040260380684221639156647991436527113840190697511840317436425427612144154238803929320786106355165424986275037726180335926863279079324690639218200726676488924841963480034469636806832075847489559901784402658706474581514501198428829734085872036252383835620172933786238896826840428908460236301398970650379636014677479524795458632758514730200337616156968809048247055140948936794527041800272606752384997488838959584799756376753587499400956940957746388159713798830682377240774044384648761517046991236212993221548933965679499259560184535636229374370415672210521328214952635198732930717788193964549310428897015872805700596047478908803402489593093778872991026592673786203561006529206309023780264996245746886716248120251048350454316258915645359894265536683178198741442477113655060369879753660678336353573844416991202652042996540900768120487099748128685875025287065868444273917899056506530874161670551910099321472288466687218797517028703649785605641733970326712699723501390280651773561025415763153713940199859917414333113152287575453673081021895853669376638651281696306761932004196639278422397297315661377652653867046752874906626569686844616023728850173722166613355038552819641537669235133455221501441824121969564480282556901597083425605466162395042341120745792736762119419513441267480008431833637833005060227115522019346428235101681245470255756737881374035724128154554697756394423068064909035677547829360220143742085058068742865906394036833902930888174621015452139934290124096863258025708696132991279022963079294010643618767491171934341978586041465950560217258238847416243081434043355658156247906953355768644822604648860777168752808183557526030743056366913553472527269890)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece370_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece370_q852_oai

-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece690_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:49:01.922367+00:00
-- url     : https://prove2.me/submissions/4c7f6e49-8f90-4a08-b233-f87621078577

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
private theorem piece690_q852_oai : Chunk 38910455328 38940468412 :=
  certify 0x18001d8001c8003f80019764a75325ca14b64ce2802ebef264635b1db65b32c0395697f44007a71d77648027d79c3278da578d264900626fb98c3432df42d8a014a369b3b88764f664301375d226a87af3826e180709b467504ca4d4fc114d00e8301c0a4e788ac08206388541aefe4fb26b4300b92b6965ce7441b80c42745695074369bab1c0257f62b9cf3661dc810007b0002f00077000296ff2ad0654ca7fe4e31c074b37cf22a647b13798e0491bfbb9a42b2dbef0403e4da2f6b38963cf7e0353a5b68a0c34a63304075c3669d557b4504bd16680e17817ba10417bfbd0052223d70817febeb66380731f2156f4a2a515a072c03f46c1c4e5806eca1f8e06b079efd451dd3562c300f2e8050eb3001bbb3d79a015e63f2b3e60ccdfbf00390924f61253f6b75aa09db206e33a59d874fec3e2dbffdc129b990ecb58e014e566a52b01f1d0bf02000e600046000da0003c1ac0369b6426659ffb65818d5b2cac829869de04c9008f779ff78b6fa30382038be7c5e3dc563355c303afc078f6d192095ea8a061e6447f5a15c79447c703a49428baa8276a3a88a0763c2e7ab792d93bd430175f40a19d53e197c218014ad44f9ffc22c4790c08eb481d9b49a673b7e02314a38be38069e9e154b016fa93e4ddb99eab7b265807bf5530cc85b8ab9005f84b4b130668afb563813b02f34cdc97438ec0ea20739f9f66505d1860204e6344ec8abb2ac3c700f09ea002e9867c37a01b9142b7a3e0825cfec700dd23efbf171ee322e1805f8f8c6e4db23c813bb4d00b0114734099bf64b82018832c9af9cc14e09be3eb5703164bc58795beadb78633404eb3cfb3da52072c03490fe4e0a8c1e49e805ef7f5a6f7d777be4449037f58830c4ebe9add80150fc2328016dc9e4f40ef5c0759f9e42060ad875000670001900063000123e24aaac9311886508b2c06e4d365aea86347f18596021d7e302fa6adcefbf724034ad51f950be64502d64807b85a8a9c512fce7571c0ee54bd44ab434d65e8038bcbff6ad52ad2bc1031243d8d6503396001b59a06bf4ec329dea1b52f4083676450d50ddee07e280a2bd39bbaebd94dbd013f553a4d37660a5d8055f705fc8d6a50c6c91439d901774195683bcf88dd7e719768b00998deeec01ceff1dd339a504460805bbad8c655e96fdaa30b55d90077b9d242f653597b0005d0000f0005700008c3672f4a37b8774bd51c04cec1b57afe8f30f136480c6a408f13d915a990c501f96beb796682bbb1820096881fbc3f577116472404af562c68e12cbd186e480c9768d0ce32ed42ec0c76fcaba807c362bb18e0156d53e71c202ed67040124aec6c9cea4bf73d296029b0b778e4b9f0093040800298000980011800058000a800088000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38910455328) (instOfNatNat (nat_lit 38910455328))) (@OfNat.ofNat Nat (nat_lit 38940468412) (instOfNatNat (nat_lit 38940468412))) (@OfNat.ofNat Nat (nat_lit 248579209735858113130185087822015893863718440521601304956867452241575942105908080205909617646566125230672944753848642485699354886639439368737193686532233738048087462644287253576891122466456399541855052378220468409541212334236270052867500816685824234292579930410615873663366296216932617457420258794591670508217066877237143324561120660701443106301064373047314234764811900212173252411610205780278446111649723001240731111270633336834544077100247738832656390739040930415878016683470461847412060012802355604526900460552210958692733327857779440986543167169106586650371686492392167276038315894152671708126954956545978599081218972916743346014535495422545403145108701462396009696828760026841065162698490475781567091702872466831112921994982205516576565474966822309790587965286137877278562075083396510651983824532905298979236612247277654205514107752690998094869009621230555359738163935864737676509871344916854353716318008081272241380182691650066324493635863451208480744412834202078703505196374983825112191811391676936093432797135551282923092429713064210991573064123404078849233292585277779801528140205099159414519255529416941848498544782585410444835943102008248573769856653824687986035365890154222407139272600417593478032817605280232144763993245584580731638746674964962240747259878230222064424594777630502758780217532847842839118666192656331096657432660740665354661473392075666796650885603368870666412164679746047406880738175241233802274307993622373139515455455067708799284143082408395014739765459169489389042909526672764349928004731109533243790597696800770923013038613017896509871152622913163628695769143849050283338305671453208217602636704950706476712536266155526526098741845611544957176025263346679203840523492167126156448122394480769217390235909902322941288319386746753966400794836272720020545268458257624413950962967293691631855843567894072555740418681861892123958677630419261885969819546882989566852891766170667818209648993503605712285438020395165297750228091702975813450093098945334361415858314928107521836503457383917577404516828838938404434596379487639322031732732533104410656158140935508757675232705069637960042277795454978051125447020566498236277871782532794946002438677705334024632455233472509772666294134217175013259015569610981503727657798253122074925995337259722624936884557469571514807773601149277943600242622154303528337037265686873387273520961636091490111208949347989116239748791927958082472640521) (instOfNatNat (nat_lit 248579209735858113130185087822015893863718440521601304956867452241575942105908080205909617646566125230672944753848642485699354886639439368737193686532233738048087462644287253576891122466456399541855052378220468409541212334236270052867500816685824234292579930410615873663366296216932617457420258794591670508217066877237143324561120660701443106301064373047314234764811900212173252411610205780278446111649723001240731111270633336834544077100247738832656390739040930415878016683470461847412060012802355604526900460552210958692733327857779440986543167169106586650371686492392167276038315894152671708126954956545978599081218972916743346014535495422545403145108701462396009696828760026841065162698490475781567091702872466831112921994982205516576565474966822309790587965286137877278562075083396510651983824532905298979236612247277654205514107752690998094869009621230555359738163935864737676509871344916854353716318008081272241380182691650066324493635863451208480744412834202078703505196374983825112191811391676936093432797135551282923092429713064210991573064123404078849233292585277779801528140205099159414519255529416941848498544782585410444835943102008248573769856653824687986035365890154222407139272600417593478032817605280232144763993245584580731638746674964962240747259878230222064424594777630502758780217532847842839118666192656331096657432660740665354661473392075666796650885603368870666412164679746047406880738175241233802274307993622373139515455455067708799284143082408395014739765459169489389042909526672764349928004731109533243790597696800770923013038613017896509871152622913163628695769143849050283338305671453208217602636704950706476712536266155526526098741845611544957176025263346679203840523492167126156448122394480769217390235909902322941288319386746753966400794836272720020545268458257624413950962967293691631855843567894072555740418681861892123958677630419261885969819546882989566852891766170667818209648993503605712285438020395165297750228091702975813450093098945334361415858314928107521836503457383917577404516828838938404434596379487639322031732732533104410656158140935508757675232705069637960042277795454978051125447020566498236277871782532794946002438677705334024632455233472509772666294134217175013259015569610981503727657798253122074925995337259722624936884557469571514807773601149277943600242622154303528337037265686873387273520961636091490111208949347989116239748791927958082472640521)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece690_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece690_q852_oai

-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece252_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:40.741954+00:00
-- url     : https://prove2.me/submissions/52afac8b-0b7a-4302-9bda-8011d35139aa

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
private theorem piece252_q852_oai : Chunk 7572158108 7572761300 :=
  certify 0xcb5162938e782ed3fb140a3bee2b9a7d97d6e06d284bee54c8de6df04033c1e06c37607cf861e66802b2cccc70b83f789d4291b5c0da07ecb873247da7b185dbdaa52651dc21b6cd0053985ce401361b63820400113ffffbf9a01e569b7610cae593405c6095dc3bec00a4dc396065f7718c9be2bccc7fccb01cbb326283d1a2e344c89a03f5b0c74ae35510c25470352ed100fcc0e5ce78203aaff8262d91863f3f613400fcdcdda68915c89e4a481092aff231684bb1d1a84d01111421e758794680bee580df8e659c5fe27c2fd312c0aadce56e371d018b14c96054178d386b43b7534bd4b00be1355be7a3b696ee180cf2f5fe859c080d6edc90220c63b049eeb25abcba58055eba3b4ef327bdb391c0592954456e15f10d918e03de89c5b83d190be9724b0229c73e4d3beb465c48258198c473ee69e8e72e651c0796291f05e9e2c8ec5c9604cc13ad676d21a112832406feb72f48f8b066398a480586367147a4fffac111c07bd1c5149237ce473bf9601eda1fa5b32b1a4fee7240cb4b7a41e8a94197dd2480ce3dcc406766db5b94503dbcbe60084697f7e6181dabc7c8bfcbbd963c101d70b93c57fb0ea01229202d8f6c45de10a49d724701657e20b1795433414e381b59de7f493552ca92b1c0591b8f533a0f7901288e02e432a5b83910dfbb009dd6a9e7d668fdf17e38026d3cd11dd54c01ff0c05cd1f7b11e9cb5ddaa8e025195fa58fd314664047037fa31ee340076c2221806eaaf1d3e3a853e9f51c0aa3e4e3bd92c65327c8e0115770527344decf5d14092a1bd396c6cee3c1f8e04953fc1f3c6a4ba5431402c58ecadf44c29d4a080afabf87ee5c903056450195cb0eecedd1c0f6ce3811039e48ad3f3d6e19b1c0e3302e53f1867a0f08602cc1944c3d59963d65140370d2c5396e5e5b2f8601a90b4b9a497f15e2b1403849a42c8ae3373ca080e1459126c50edc6ec0e3738169678a5664486069e73562e57a6c007c3017bbf7537ee121e93218078ba4c9db6c2059dd0c01dc4dfafacfb2e30d860646673422b2bfb90fc3020da36b4ecd0c8609f81a017235027851c3900d9ab92d7534c9f13e1811d20d625cef74bccc101c1e18a9fbf0522588206e73b8bec2138a73504052b333fca18bff7cb8603945bfe06da5a2ed90407dab58fdd54cd7427e01987e21eec7cf9fa104044b486edc76000942081faf21a7930a70932fc017c6193b4c1cc0b1e8112c735460520d453d033225e21dc890697b5519a004a2b5602d1c545af402fd9e76cec7ae0488a996043615b3aee4f19eef402a53925f81b30f09e8105c64aee5b47678ec07883ab9f18c359b9e818757b3ec363fac5afc0986cb3212646b5be540960354329b3fa20de503f00de1819c03921abbfa0a58185c9bdc4cbde5350308d9b1dc3a8ea161f8044d4159e733b7a3903a80d49457e7479b803448238e60d0af0ec0e716fe9fedbf4ee4662808cec2eff2f464db3d023007a661f901402c7d92052d2b0e7a147e60bb0138552696d1675981cad57ea409deb10083703f7a65b30db806bf73b71c074a56ec037df7b95bc413fcea28e04be3dd6f755d7353b00a4fdd6f3991c687a48a00e599c415d63358d1919944073eea57837a8b06dfbb65e703afbc440bb00b440be9a7596317201259cd7786aefdb43d3b4530378f957fd2e3aa1b7e224ebe8547c5cd36ab1254c072e7e246ba44c1e75f23ae7eb4bfff78cebd1406efb1cd4e19cc35c814a7191a2eaa772f9dc500eab12e0ee925184e86f356ed807c2cf3f10598a3b8fce3caf4ccba8c2ed68489a02ebb1ca79754fb4e3e31f40f8b01aaa0cc7a1482a808bb76c59f2ccf038f48d175a09236624905afc43ed81a597cb6197e6b8dbf800bd8001d8000b80008800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7572158108) (instOfNatNat (nat_lit 7572158108))) (@OfNat.ofNat Nat (nat_lit 7572761300) (instOfNatNat (nat_lit 7572761300))) (@OfNat.ofNat Nat (nat_lit 548590594796781256886120329217271707123054588640202111045707475489536862297902295472263801294215248248734566300008941673630024972653897147579618370485427809611318300847975232641453948664283877371168811792722077728015064470029789153469631336404990898753602690230772287922333812660538116609145741349157994929077553222456530311868686591810370637155107059098900774562695543667184888993605827017097679091736468447029275235349822966061880364695417315393656495033431299262722235940223009516078502396419620197776795059711906183396189410310262578809875043529580636903797253475640521446679615096740832004047206657754133558128818128490827534479805556333976883799171499382680211014386024367601297003027213452205807034846239514405642699217870268446967507368141110941744958517698629523404551239651447007607761867870427664958330664570642943940178371017134903695436917843843703003512996276372123741420349771406789090862688317550859667789588676207565707373128029073200708879329274277291345807099087386219813696459587036719375142915805817927101319811960310470765273808653775685445932255645076159776552718026685858497529671828350402416059645957277333850202220057359816927534318420025280149105141801634038771315831955046273189639102205383558758710875119199436553652741451435333323734243788098295535932048717270743460024375284007047404663237893755305212277155866947691693108362202175966982379449289028728768346490566793729952906804936661856700770198534405873865820352488475591521053903963231500055460988125760309752521414474375292503708380900872205442426870636876704068913704978771470361977355445005597612370648857522145966868651335455872526670349397580908814039804634412455678574423441245849048435186607218750076045178461261730849700311827062069340076462616437674081391422939530505240585283643480366517340924090856881570250418561567548258283168849645264327414765397355962610276050006549616649768004265369658503585829310939947090190259080659280117630460113270563594710629641034314073017145463870062569975624484999298903231154937430808888952071685275148189352550269882271409195583450700733008048643569421219770965749890230618318979518796425798588375006079815927637585548417557363858817424598035612305109750465795553813571073817109386051394158899887998372293198883610808024040793986920984564273875878688017675737356698291065282223941628216093008511512094687612085775880113777823203769525404309284345621978555877764659157820416527471638915450481291497330057445555130515102648868211879078890619231506418585912694765174005247494968348231212946191666928719213109440091183346933600535913598248587166826755222154820149208659047553162820074394213784962840817808759556963583509967945961456392925280769911158731774052794309429209133788092994805474702331128333099230183204862971640784488244000238994976998225298469954365252565986185988090414722126465345354186890931177521893749393358242518072552232282880031390239240143208410109210105497541963506445238812604315599149087645391497551304716151651747373079612953103563801546112524822868397898795642721725315288640479883558381366611519285520527188466995907760336523857367677784422252091215523509221503783131049837291562377479682876119431473086486687656377547587008991807227471688669357738358294903799836288413128684760972583933799661111168471789743211557390047511873847297) (instOfNatNat (nat_lit 548590594796781256886120329217271707123054588640202111045707475489536862297902295472263801294215248248734566300008941673630024972653897147579618370485427809611318300847975232641453948664283877371168811792722077728015064470029789153469631336404990898753602690230772287922333812660538116609145741349157994929077553222456530311868686591810370637155107059098900774562695543667184888993605827017097679091736468447029275235349822966061880364695417315393656495033431299262722235940223009516078502396419620197776795059711906183396189410310262578809875043529580636903797253475640521446679615096740832004047206657754133558128818128490827534479805556333976883799171499382680211014386024367601297003027213452205807034846239514405642699217870268446967507368141110941744958517698629523404551239651447007607761867870427664958330664570642943940178371017134903695436917843843703003512996276372123741420349771406789090862688317550859667789588676207565707373128029073200708879329274277291345807099087386219813696459587036719375142915805817927101319811960310470765273808653775685445932255645076159776552718026685858497529671828350402416059645957277333850202220057359816927534318420025280149105141801634038771315831955046273189639102205383558758710875119199436553652741451435333323734243788098295535932048717270743460024375284007047404663237893755305212277155866947691693108362202175966982379449289028728768346490566793729952906804936661856700770198534405873865820352488475591521053903963231500055460988125760309752521414474375292503708380900872205442426870636876704068913704978771470361977355445005597612370648857522145966868651335455872526670349397580908814039804634412455678574423441245849048435186607218750076045178461261730849700311827062069340076462616437674081391422939530505240585283643480366517340924090856881570250418561567548258283168849645264327414765397355962610276050006549616649768004265369658503585829310939947090190259080659280117630460113270563594710629641034314073017145463870062569975624484999298903231154937430808888952071685275148189352550269882271409195583450700733008048643569421219770965749890230618318979518796425798588375006079815927637585548417557363858817424598035612305109750465795553813571073817109386051394158899887998372293198883610808024040793986920984564273875878688017675737356698291065282223941628216093008511512094687612085775880113777823203769525404309284345621978555877764659157820416527471638915450481291497330057445555130515102648868211879078890619231506418585912694765174005247494968348231212946191666928719213109440091183346933600535913598248587166826755222154820149208659047553162820074394213784962840817808759556963583509967945961456392925280769911158731774052794309429209133788092994805474702331128333099230183204862971640784488244000238994976998225298469954365252565986185988090414722126465345354186890931177521893749393358242518072552232282880031390239240143208410109210105497541963506445238812604315599149087645391497551304716151651747373079612953103563801546112524822868397898795642721725315288640479883558381366611519285520527188466995907760336523857367677784422252091215523509221503783131049837291562377479682876119431473086486687656377547587008991807227471688669357738358294903799836288413128684760972583933799661111168471789743211557390047511873847297)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece252_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece252_q852_oai

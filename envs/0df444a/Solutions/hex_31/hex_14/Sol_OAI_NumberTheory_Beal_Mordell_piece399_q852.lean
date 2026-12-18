-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece399_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:59.951877+00:00
-- url     : https://prove2.me/submissions/436f8d4c-01d8-474b-915c-3943de09809b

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
private theorem piece399_q852_oai : Chunk 15216452336 15218860104 :=
  certify 0x11784dc8f851cb5a80b9cd660ae1c4f54b3c5007d7e754b9ff64a96bd70cfb206c87296c46876936fe1657273fbf7f2e2242d9a060a1dad1294eb9df7c30083d14899636a7bf3769a5eb817499d755bac8dedbcd638b2414b260cc9a98e01f1213884a39e16f15e4cf03d84f0c8e634fd978757950fca9d1acbc1372c02e284b29c29954e97e017afae7ae8032613140cb00d3bd64acc0fe5256c743a2036b2f1c9fbe146d3a1afa24eeaa432a1cdf24802dc604e50d742e7f46b2c032d5a6e090b021a725053903184744d253f1c0df4f05794f0e8b6de81954bfbdb26b79e71bc503176d064796a5075d805533af508b211a2781ca3d5017ea1a4b031159e1110beb4dc81691e863f3402214958472074d228a28077f48bf37359af34184f85503482a4d65a6e577080ee4b4a32f9a8c6a4fcd03f27abf8b63f9ab72000b2a3a40d65cef6ae0903d701a7fcd694aa8ff171f11454890c1224d5a5742b4405500c496edc55db69b3c3f8ba3253dfc75cb00899dcdbcae70b25df8004fed01f0d654e2061a73c04123fb9fb9475d9aed3b42b22061a04f04003882d57bc956928a30736a80b0c8c1905be91edbc2f1c15413c52d464e78e047def323f8ddb073b001f19fb05cfafcd78e8a024f048abb14eb30425e2121103a0398b628028a1fbf2dd7c14ce2d0b83b6c0099dced1bc99ee5c7e6d63ad8e8b1639fc6607ad500c03868cc974d61c295e95dcfc044e46f403413fabeef22b9d512f8ab6c8054123e48801546b8ecbddb8c5745c87a091a65803f8096f8ca9acb03be6f002cc14747939602681fe597890157dac301d4961b3c7e6e929d807640607faf8949166154135c0256f243b958dada706dc0d862114edde75429d1020b6d4c7a79f5991eb5b679ba3e7ab3dc470338700c4c7d352a0c05060283014180a0c0505b8068ec256018b8337a6cb00e92bd4d1be11b1b807495ea68df08d8dc033a4998dc6a2c7675f8f68807495ea68df08d8dba31f84bbb2ca38a7c9866a8807b1b8b0d6324bb32e72dfdad92928830ed9601d7dbd87596a2c32663019e8d61bbb7e281189ec171ca421faa21a2b1c734f18a0611707620cb8b6f2bf00c82e37e5f0fbf7fd18ce781fb20902ccdeacdced4da5b61bbf14db38a01cc5256fc2a6b828364dd43317d3b936e93eb8070d33ec39d8ce1b8f7f4f0ccccf430003900003000c50000062734d9be397a16a8172c0c12d10c5430023cf418e046aad4a75d8f7f3fbf47005f8c05a900ece6d4479203f34902b49444d49731408c69ea58482b054f098e0453ae2580551862900c7026be3eeede01cc02462381e7112eee3c64ce6070c0455e5bd65c164e5fe0807bcc06baa593db4b90c0d7db664617c8af7d6081c2203008ff6bfefafc002c6ed56b36a5de563e4806272cae2595c4feec067d2f1bd3597426e052dee4934d778728b31403df3c5920c71939926c7bea81a2064841a850f34f5d1760501920ef8ec9792003011bf7e9f51a603d8cb020104d4cb5818d9762253469ce50a437be9c90266bddf978b6d21b5f811a854f80947ac1d3fb1c03a53ce4830a1556e00c4bf53431e42c37800618000e800037ffff80002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15216452336) (instOfNatNat (nat_lit 15216452336))) (@OfNat.ofNat Nat (nat_lit 15218860104) (instOfNatNat (nat_lit 15218860104))) (@OfNat.ofNat Nat (nat_lit 14712661292741143098480567114423970741026888049370436226302240444998692169979493140363263898327416657153720592390258541267101554413296128059699668921236647240299153318245590540173914131121910134380466961353229443958761428565962301219280554727570520847390029256285005263798890347976717322802346949104588375808490404666677208644062002648447044431972295549214878809508870790265032976248595690302396511341129395216934421624691107745959079342904382659743148532227366936251579024602859584218270502905197544617473399126577604620212771100407240876391757152051269548466552349534573087136916715441064000779286320928967657565446584450926976392174405332163696284356060180667395067660122777172976226234339897167535680355496950972561363276070304024669332646203815530373068133094346081898299900682333582178538874674495223575980705054240934572948514180319555963323832475914236029989795974506453921219298854951334676197787731747976994598903005452576186088225687868851260523030166217834817744214846086729853916334373142305263554602054059301580056986909820471390726582661810053859350400590188006813448301395370139841962878538275960963710251358895666758569467319843455346824201659556412144418611733814820758597850809654815275473249536960566702277943091253863932758488841096508369619358673288146686133753224187729621530453193151130923520023032987594322691140565247744230830921018660966321855505752288118673912060718292803108752343335246531800660050058687919014486412886435878104270640205798132018761534578397125858820538316115011414610828366294143267386787996351017747126865832451712774722987152618912619938155772243948687207366533029678984537000660325197600341960272493308063002199004188002242841153514983940653622033038750058051199318359929634741070189354881679333760826621263749985749084934988142704408502226274188628070345534771881792876672905747012228482111359885182278244804677335990199464497658499011985830867805314391569164578494101473521510588289579058312159088382374232445645872182304597338181875647644766341709733024511785477883206003252972364250116747828846047269388781678954446128903014167825362406116294399298317666134015210686250725430287781613045033441127812362462387685194793076681173182291426404004971948313271484087843459090017778253754183397813700274729425647781513017696887970935945783567659212938150276582581688561682365132274513630950731812120207170591322688457044438423658082854311495412817901300483615248790141187975221568983959565565176847494452104665019758241460288759589288211867714806994518546387221455003677099010297366407382813058683874154881513761209407533431083760807341329398241755116229481053843109491273469918946587968971282788551304224084693763865575969167769071987746159911526284743395328359374832808288142864560058293353795819676339180903301627016381641473380666834947) (instOfNatNat (nat_lit 14712661292741143098480567114423970741026888049370436226302240444998692169979493140363263898327416657153720592390258541267101554413296128059699668921236647240299153318245590540173914131121910134380466961353229443958761428565962301219280554727570520847390029256285005263798890347976717322802346949104588375808490404666677208644062002648447044431972295549214878809508870790265032976248595690302396511341129395216934421624691107745959079342904382659743148532227366936251579024602859584218270502905197544617473399126577604620212771100407240876391757152051269548466552349534573087136916715441064000779286320928967657565446584450926976392174405332163696284356060180667395067660122777172976226234339897167535680355496950972561363276070304024669332646203815530373068133094346081898299900682333582178538874674495223575980705054240934572948514180319555963323832475914236029989795974506453921219298854951334676197787731747976994598903005452576186088225687868851260523030166217834817744214846086729853916334373142305263554602054059301580056986909820471390726582661810053859350400590188006813448301395370139841962878538275960963710251358895666758569467319843455346824201659556412144418611733814820758597850809654815275473249536960566702277943091253863932758488841096508369619358673288146686133753224187729621530453193151130923520023032987594322691140565247744230830921018660966321855505752288118673912060718292803108752343335246531800660050058687919014486412886435878104270640205798132018761534578397125858820538316115011414610828366294143267386787996351017747126865832451712774722987152618912619938155772243948687207366533029678984537000660325197600341960272493308063002199004188002242841153514983940653622033038750058051199318359929634741070189354881679333760826621263749985749084934988142704408502226274188628070345534771881792876672905747012228482111359885182278244804677335990199464497658499011985830867805314391569164578494101473521510588289579058312159088382374232445645872182304597338181875647644766341709733024511785477883206003252972364250116747828846047269388781678954446128903014167825362406116294399298317666134015210686250725430287781613045033441127812362462387685194793076681173182291426404004971948313271484087843459090017778253754183397813700274729425647781513017696887970935945783567659212938150276582581688561682365132274513630950731812120207170591322688457044438423658082854311495412817901300483615248790141187975221568983959565565176847494452104665019758241460288759589288211867714806994518546387221455003677099010297366407382813058683874154881513761209407533431083760807341329398241755116229481053843109491273469918946587968971282788551304224084693763865575969167769071987746159911526284743395328359374832808288142864560058293353795819676339180903301627016381641473380666834947)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece399_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece399_q852_oai

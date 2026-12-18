-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece156_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:51.9199+00:00
-- url     : https://prove2.me/submissions/1866ffb2-6291-41fc-9cc7-2cd34a10bb2a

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
private theorem piece156_q852_oai : Chunk 3814711820 3814968261 :=
  certify 0x1270b43df645cb97c7e0485050a8df0fb73b3f021eb69554484127d0d9e580fb2f0ef03a1fffe40ec901031f06eb6c9f4ebe98a01844425f8eefcf66f71407ac2bc562a25e2ef978e0343ba2caacca36e6a55e24f640961563f3342aa8b75f7ad532d56f4fbcfb0c30194a2d35081940e4c3d8f2bb202f5836daaa6b932e3f75bdbac5b39490fe062813a3c5e80640e9536845020370cbcc3d10a9bdab49a031b69f329618c623ec30250300e99ed373e6277e58109abe8dbeacb922d4103a774859df24d05e0d6381b5ea94aeb3dccdf2fc04ffd02f67d1a8ca24d8e049e63c55ae536c66f405d6373b684305cf3beaeda60522e5ee9c5a8aed37f9f07faa5515cc31ae281dc02f9bd3c5ca6eec05f3eecec9b2d548172077a6017dab2aaec522c367ac7d8ba6d39fad76009adc89fd677fed40c629a02049a091a66080c4c996235079ee6d8e238c5903f81d327c16f549b7978b26f805de47be52512c07d7d80eb81d7326de80ad060c2bd7ecd75fd700f4c0a40ae338c15ef1a710f0ea880ae6326719852c059d6c488fcfe2e9b04a6ca2c815db62186ee1c346ebe5c4ca82cc5b9120d72359e044378b173dc81b2d6e1cbddcd3d0abb6066a581a8468df2875067233b1c0c092734464f373dc80b48dae6ca3f7d26633d9a15c09ad6db2e208376dc7cb7c2f7a5c36cf151063f3c0505a8663f8f2d86ca70f6e7e782a1f584c503e78ecd72bb555cc4d58291255cdb411c5023ef95c417493f9f3959e4dfbf162a25cb00d2bf0a73a53aa828820401a00ebca293dbef405751322cabe5593a2018a880be0f92f114456cdbb645e4b42d0c4d5ed18b2a8812f813354438cecb45b1d6c668dbe339eeb64816db03ab2312acb93ee04023c2375835f8156f0163c0e9a756672d839e80d721e81df97cc1c7a2cf4a9da9b02ef50e0e8e06b5d59bc4a91bf4d3c302f2466ee0f48bbd043147576dd4e47fc4f84499c26f20676c5bb08cfde0e57c7d9213f66c8122c571fc42017b4f2c69f93290299f96d47dae9d91d139ee7d351476d6c56a58a2da8f8ddf299be8892881569e876104e31b4d6d63ca6465309fea998b6d96c88c67a004b3be3644f8f722178307f986038c37ce6ec92ab2a8717b73a29e321a2ec3e0c17dddb41d8a04de8823fc8c76b77605284b6c0a2291c282e5d40e9f11c917b9a06f6081d073dc1613f040c360001ba9bdc94e7e78045eecb7d650dcdb59b867a22a9db58af32f275298b309877af8ad81722a643e5264bd83cfb00ef1f004b67f7ba74a67d5b316471074cbb0c2e19d508a1ffbbf4297f9602678152068c01058ab2bce857f659d68c0c1e2ea12d3b05908ff682a8d9305b5936065cc4622380be5af4914a9ab3a0785f5fc0d402e28196072fbbad29cd99add7040bb64257d367c123d43a6daac54abc2f0d86fd55750356a5bd7ec0e02e9791eab5b3a603a7f94f82edf2ed37b9dda9c39ed66b5a62a4da29185d23073b5754dd465824662f3c7ea99a004058664bd2aac266615c5dbf30008c4ae581cabe386896a4a6a410c0a889c5596bb9f5fd882966af43b193657d96e2ae001d6a957e8ea948fbcfa7c0b92e980e2e98367f9a3034eae0edec4caee89aa8f479bc427f47a33fef8f45ce554a7a9241f0bb4349b496041fdaa9688f6b339f1e414734f52ec7606c0eee93084e39811b140f10ef39539da32a76053792aa412fe8c1d6d5ab3b66225b3b7e1641e5fbe06971622afaccd069fbee4b35907540eb4b51d320a15de56dd3430e2dfb53e220e4f8d825611000fbbea35773aca1188bd8d33d1cef32cf0039dbcef0eb51955faf7faf6e011dc44d260c4825a83a4b278beab3ec8f8cb61a008dbc902ab873102353570011effffecc957ec4b648b20c05dcd038b754e9ab55cffb4e692009c8829c0d3bd3a13552405d2f70d62fe82cead52481268bc7548ebd25823d34d0287ee105bf6d1e093149201c36aea67c76975351524044bb10c25c8015f3c3a481e8fff954c805452e8b1c0e6a8d67675de3102f28e02fcab8657c7971ac274701e23849dc1945c76bfca5812631b3492ee6ad6c93c90285f7fd78bbc1a551e180ea8a0e7418d310992d4901dec4b61277c9dee66a920292aff9c1e1bddda45470287385662e183475b58a06651eadd1b3c2d90f4080184800fd7fffb7fff8800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3814711820) (instOfNatNat (nat_lit 3814711820))) (@OfNat.ofNat Nat (nat_lit 3814968261) (instOfNatNat (nat_lit 3814968261))) (@OfNat.ofNat Nat (nat_lit 37115258481865288930361785347306198756981865320012612939049224989126712817810206120366850962427158424626708503765486034845614821574733791458279193338436688987819227211853979913157406462828254350812266731004727001575062492182710237427741340460475205992853557500384253792935416429184332852940453091298297786223459960822516662769636740411794300173807716955390885209485916211765143919750316023573920188856671885470577306131131770962383327849823135765345702991823782268782095600659511328479597528040080539172165496170309146775702654793700824803915201503904735290844293531079790400208921266635648587176091033672668190833460690041628804000046390235661941836514333385262906600474931410231103431953415995851197592705430836864584874687449482444324742798864588055150214991988960749665166731828706757619866611401542357410542195451908100941382696724810148265286520795210316178947747103513874272266107293668679185546075820187666274262754101582208542882207720209940506533788575465598361697867371126245607716296615992630427126061157807000947030269941686450499962263842885656148933226650360401561729928579882694238683717397769601204348285967111699538132250030699344239089070575405050697905690436991554259060181528045390837011999746889241663879594145402630852027480102701574235646459920631640566202012909165456384641081667858762664534063956340998449988303692430289539789013441695646127289832463073091607198596066487799761587659461851506315588450520452818521095116259417353992496927447476767556993009986783771894020815106354209813303543560878782760759757898318305665302302161834236082204348991913133159476443297144830287653870000276737016659556959024599634086525562966599274541968292182486006743127080567567492042195811106708980779556251406463104536323988009664222969557634460414821969900532762305947064384978307381655691168394163377321736929316366629278398805289965476394399731659979453353322446966699610481652520246387787316856426819303385163068217762659716257953014561503118363367568787938895114314640022641041195456567360515450822967702113719949487462917191438164245016899941428067036012497808994341190612069340286507433144460391144916594139912505903905121420372253148245336062529888072137961401563519425335164351431508913730934521307638679083501229372655589035839795180980649568157419564850668745097503891668853705309144117490676950305615528970783407765218276680871723408196592564153207000843572203229516481404165829072157490976842664402523869499236031532568327452187837741712758135459414860614999743647051517924288709600817077560304803844408127625408025665359469472374478909197462440526160049779654761198955731219378109099796195729889147762739700617699146266276227010473587772269943352438613907167915714355913988138297914890741275272615710799902526030835556316433299106588677458933582174471625981923812551467836060828288340204664134982495041740924877058352759932896361742169284692965860625667609077134401107578813345082922017433937335587493730328882513751445255353300889141442191697051119564889399772616789124206425830879948355177620839401568140918635512356771101777088957982699888752359613122911945942721227193618900732709556944437231145642617512976324694735615857116754533992480327867732178933414584835415904023742164155292907342015125627108526040839139598889987113835524309767448911055400863078867936137661526308067706611705114328220527140147994417600667797190542024490899584248476815444680710338202586754291072344054903985822485901098500872891917711859289678501493930794018491035122164022661527518422522772472121722550973476763674842044356685158300025206242144710305333475289288253089083637064950829817476407927598883893612256712566096648448066566278639904076578547174753211479355715376940703603648374274620108936326082605258328583198943014958387235220756033805953237361835475730432) (instOfNatNat (nat_lit 37115258481865288930361785347306198756981865320012612939049224989126712817810206120366850962427158424626708503765486034845614821574733791458279193338436688987819227211853979913157406462828254350812266731004727001575062492182710237427741340460475205992853557500384253792935416429184332852940453091298297786223459960822516662769636740411794300173807716955390885209485916211765143919750316023573920188856671885470577306131131770962383327849823135765345702991823782268782095600659511328479597528040080539172165496170309146775702654793700824803915201503904735290844293531079790400208921266635648587176091033672668190833460690041628804000046390235661941836514333385262906600474931410231103431953415995851197592705430836864584874687449482444324742798864588055150214991988960749665166731828706757619866611401542357410542195451908100941382696724810148265286520795210316178947747103513874272266107293668679185546075820187666274262754101582208542882207720209940506533788575465598361697867371126245607716296615992630427126061157807000947030269941686450499962263842885656148933226650360401561729928579882694238683717397769601204348285967111699538132250030699344239089070575405050697905690436991554259060181528045390837011999746889241663879594145402630852027480102701574235646459920631640566202012909165456384641081667858762664534063956340998449988303692430289539789013441695646127289832463073091607198596066487799761587659461851506315588450520452818521095116259417353992496927447476767556993009986783771894020815106354209813303543560878782760759757898318305665302302161834236082204348991913133159476443297144830287653870000276737016659556959024599634086525562966599274541968292182486006743127080567567492042195811106708980779556251406463104536323988009664222969557634460414821969900532762305947064384978307381655691168394163377321736929316366629278398805289965476394399731659979453353322446966699610481652520246387787316856426819303385163068217762659716257953014561503118363367568787938895114314640022641041195456567360515450822967702113719949487462917191438164245016899941428067036012497808994341190612069340286507433144460391144916594139912505903905121420372253148245336062529888072137961401563519425335164351431508913730934521307638679083501229372655589035839795180980649568157419564850668745097503891668853705309144117490676950305615528970783407765218276680871723408196592564153207000843572203229516481404165829072157490976842664402523869499236031532568327452187837741712758135459414860614999743647051517924288709600817077560304803844408127625408025665359469472374478909197462440526160049779654761198955731219378109099796195729889147762739700617699146266276227010473587772269943352438613907167915714355913988138297914890741275272615710799902526030835556316433299106588677458933582174471625981923812551467836060828288340204664134982495041740924877058352759932896361742169284692965860625667609077134401107578813345082922017433937335587493730328882513751445255353300889141442191697051119564889399772616789124206425830879948355177620839401568140918635512356771101777088957982699888752359613122911945942721227193618900732709556944437231145642617512976324694735615857116754533992480327867732178933414584835415904023742164155292907342015125627108526040839139598889987113835524309767448911055400863078867936137661526308067706611705114328220527140147994417600667797190542024490899584248476815444680710338202586754291072344054903985822485901098500872891917711859289678501493930794018491035122164022661527518422522772472121722550973476763674842044356685158300025206242144710305333475289288253089083637064950829817476407927598883893612256712566096648448066566278639904076578547174753211479355715376940703603648374274620108936326082605258328583198943014958387235220756033805953237361835475730432)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece156_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece156_q852_oai

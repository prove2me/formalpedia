-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece286_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:50.940485+00:00
-- url     : https://prove2.me/submissions/cb18550c-01ec-4903-a4aa-417be1fe434a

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
private theorem piece286_q852_oai : Chunk 7711683364 7712851520 :=
  certify 0x7221ca0ae6ab414c16180abb2fc05e93b4863fbc16b59039fcfac553ea821b7b904187fcb38623a310c0cefe01a83cc939d5e80bb685217f2453e71644cd039cf03f59781563f10bac9138766ab7a2490131a087d1916c131a6795baa0666026a8f88836b6f9847f0e08b6056ad2bf1a7811f29c383cb4fb0d23903a0b9569f541131920725e1c05f85f3b4f9e65005668f45a27e9fe46241bfb86b5abcb1eb3eb4fc2fdbaf767236c0253920beb499386dee9ec94a3ebac27e17d4336043e0c1772374258870952b8c405e6038dcddee3c8d103ee3cc37548ae61a1d995cadc0d6e6410f140bf5bc42ef2d62b485531128b77ee39e316c31644dc12c702d4af8492ec03404adf37efa6058d6488d8ccace14f3fe8cd89aa1f9681dfd869724b973bcf1106644c3655cbdb5118714b083cca6681e2cfdac2dc2aaf7bbf9d6da5b732769db19e06428d3380fc6853702fb57ac1cf790f799c3ae69c1138c78b8f03a69881494ad4aa8f52ca6af233619f1e981b166bd6d9d402b4e2be67b83e96d4e31df81742b09178fe2fa35bf968d475e260632003c5d92e7bb4aa9cae1652f450d64f29f5300ea99d043f0a809b750f84744d182f7459b44903e386795cc74c0531f8170405e364318a0eb87e3389698b8de41d40e345f332de0ee8c39874279ec3134073d433bbc8a1665b0d1199b6d3c6c7efc0cafd853368f06e4025bcba432e766c7fb9861d771452a9328ebd2ed177fcd45443a2014ce28616b9e8eb6ee00069fffda002e1fffd214a572419664f85a99d9a06a6099f9af26121a731407199dd86d4d591c86764812b8f6b44af2ff4c9f2c90070362e1e9d1275a2e6380fda8d5cf2adfe223e4acd03ee5427e940cdb0047d9204883eee016a49fdac517340bc903b06f4ead7b77e011fe14a3978b422112c7025d994a9fa997fbbcbe3803c18486eecacdae35dc90044f08db8507f1f858202a6e5bb19d5614b71edcb03aa0939e61767c7dd8186f1c100d31d58cb1f1c009874ffaeeb780da4f8e04c9afd387a2e7a7729f2408848fda05812117b26280d6ab9803ab4769be96c902da95bc9655f67110bd9205415f5430a547a379fb2406ac6267d96e36219a364814cc5dae069645c4b83c901ef9eae9ed4c9ff781792018f254f74237c5f3ac301eb23390d700b77b782074049a0bc31c780d7c302d5c85083af3bf577be3804b93863700cff8e4f0c09fb95c895de7d1936081587de88ddff1d30c2f1c0becfd163eab5aeb9ab8e069575c9ebd9a3aaf30408297ef6568dd1b3a6f8e01d50b98d22c9819a8b14071a1e705ac39bf4d6d8e046ba4995ba2524ea6a72407127b32dee08aec2a78e07600a7d26b9db272f40dcd7bdcc87e9ae44986051e5495954344ce64c302dffa2b5ef3474572049fec22b7ff37147bf02ecf0b81766293db338a06b7b1757a47a578670406d71674af5465880b6cc6eccaa164b978c5022f8030c34217bdaa78a03f9d04914dbb1050bf01b0b5160a8172d3556180dd7b3f9734508f2ec096324ca4d02bd2612e2813b55e8e94ba5a006b0c0be056b36ceb372ab7e02e79e0374ad39a03bf02294754ba8ba308edf809e50c938b3f718dc0556e69ff6f4b49dce0812d6b130d611d4203b0c0800b8800567fffb7fff780002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7711683364) (instOfNatNat (nat_lit 7711683364))) (@OfNat.ofNat Nat (nat_lit 7712851520) (instOfNatNat (nat_lit 7712851520))) (@OfNat.ofNat Nat (nat_lit 11670409369083363300570986972044701865388247741252704768332233284442414156296223915942656208995683517777601331608555417208032770883450786208295404887441093261694282287492382952153115914750696039272376263873500607338103098765597540743688948914204457999799016785251473105165973035385838850785766801031097158259560213962034783155089291910493200981971740523513722766727183381183831791054781609266060390017966920151445135467000033381015775879199695713124208306583864254786250903125169026844553861999009152339637672448039670528583024241088439582349964736856869989023898740490520362722621832339448374960846786206710290516635161582523335176326611948542957701767325819115156612263318047636236335456171919390428629508205278902500280990242539059278856927422557390371097727449703326281332655231714215727365439690247030291262184665768308254407035613712813678207558406702717778852660454684568219340614513637102786899335298703761107421213553746376432165967423780360463359527432232806885379565342110702264768417086098633835957678047957002496630227168746937631225002799539404672835613350265993001246780071269047121857884534643712563858528928728941096003553530765287340419335649194761088030820399111622272170805200919498454486105903481032584776804304967442641754977446906558272762773895061471870252550551594309202985153817759465694474411533284094284553098469270719277004083442901989301872709847359608511862468701206064109942663696071669399588165439242231569989314667155963826882217522205450857976587324256866182504165557952212826051509167997838440929629038168709348310978899439492130223812324194780593014125010931518715318140884736587315424668081966537033435807539755743414120196895153152033546029045255389965448241069411988554738085135863006467616671674071326924467205547070470595410033396578411056750533872376383565908362640981160835117330574867557330361584954473852766373267824000450250611143492647076732070035969721859892977277141207740785578729812055076883319976075139643790122457700338746227705794605852000492019350867591749298917808605938043804304823967774581652891504138768534586013119034134081584395233088277793122008801088854777526778887104178439857538464280604313208239862639991153485220560592520779840517454471930136589055462907346304139255066132351670140895536769375441928463595461195326791462334981793622251608445137173765636262986268516741951120432096778648076393137147245699696311383465565623367689971511950163132611204112343118441219649415253592877051727393217631133138966794669416942817885295882396080302861888398626937880648998201677771331320527212479804646707422733212761783810811332944638187986345971586749818674046338430627600503786822442696201179570196668694776497332382765237258698006178875866503458593855748509886160851342809001401260699045102549428407960281881158577772787677302540489155239656533435966713994628237774552793044652893165516267073850479746450194433) (instOfNatNat (nat_lit 11670409369083363300570986972044701865388247741252704768332233284442414156296223915942656208995683517777601331608555417208032770883450786208295404887441093261694282287492382952153115914750696039272376263873500607338103098765597540743688948914204457999799016785251473105165973035385838850785766801031097158259560213962034783155089291910493200981971740523513722766727183381183831791054781609266060390017966920151445135467000033381015775879199695713124208306583864254786250903125169026844553861999009152339637672448039670528583024241088439582349964736856869989023898740490520362722621832339448374960846786206710290516635161582523335176326611948542957701767325819115156612263318047636236335456171919390428629508205278902500280990242539059278856927422557390371097727449703326281332655231714215727365439690247030291262184665768308254407035613712813678207558406702717778852660454684568219340614513637102786899335298703761107421213553746376432165967423780360463359527432232806885379565342110702264768417086098633835957678047957002496630227168746937631225002799539404672835613350265993001246780071269047121857884534643712563858528928728941096003553530765287340419335649194761088030820399111622272170805200919498454486105903481032584776804304967442641754977446906558272762773895061471870252550551594309202985153817759465694474411533284094284553098469270719277004083442901989301872709847359608511862468701206064109942663696071669399588165439242231569989314667155963826882217522205450857976587324256866182504165557952212826051509167997838440929629038168709348310978899439492130223812324194780593014125010931518715318140884736587315424668081966537033435807539755743414120196895153152033546029045255389965448241069411988554738085135863006467616671674071326924467205547070470595410033396578411056750533872376383565908362640981160835117330574867557330361584954473852766373267824000450250611143492647076732070035969721859892977277141207740785578729812055076883319976075139643790122457700338746227705794605852000492019350867591749298917808605938043804304823967774581652891504138768534586013119034134081584395233088277793122008801088854777526778887104178439857538464280604313208239862639991153485220560592520779840517454471930136589055462907346304139255066132351670140895536769375441928463595461195326791462334981793622251608445137173765636262986268516741951120432096778648076393137147245699696311383465565623367689971511950163132611204112343118441219649415253592877051727393217631133138966794669416942817885295882396080302861888398626937880648998201677771331320527212479804646707422733212761783810811332944638187986345971586749818674046338430627600503786822442696201179570196668694776497332382765237258698006178875866503458593855748509886160851342809001401260699045102549428407960281881158577772787677302540489155239656533435966713994628237774552793044652893165516267073850479746450194433)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece286_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece286_q852_oai

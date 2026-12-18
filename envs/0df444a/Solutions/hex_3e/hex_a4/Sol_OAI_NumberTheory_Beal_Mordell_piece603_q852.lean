-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece603_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:09.1883+00:00
-- url     : https://prove2.me/submissions/ce942ee0-9cd2-41d7-9e87-511d1e919498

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
private theorem piece603_q852_oai : Chunk 30657146884 30669197108 :=
  certify 0x5d2e56abdba0bbffd21807065d00b891f9217b0c0593426c35c46679ec3a4801fd35692161954f4fc01308c286f9896ec11f8e01fb0a969540a1072f406defb6726be0beff08600ed1696772f9bfda6ca1215402c91856ef0e9ec1c7e77c646e80817c90686f2c0cc8cb4cb0ca8f7dc80792c3dafdd6c7b3a54aefb5c002017ecbbd9ed65e1dc7af7553771d7c1d140f39b67dff7117e6e000b997ad1eac4a19eb524088faaed79c2f986b0003d000050006500000465858cfccace319f8d2c0e08bb8caac0c2673c4996041af27378e2f42b118c700ef71ddb16758a223189200af0929b979f787c9f140047fac1a620c2aff5e281b7c0e3256ecac413fd1c0c136e16f76b7f320608e00829945f10612d7d5f1403db3bb8ee6e0fc6aaa28019305313c002cf55a450352940f2d25865d5761807d208170b4704962f0c030f3e823dbdeb5dca080c655dd879146a725c10329f90746e9e728317c920168661400115a40ca1c7340c27c93b18f5dedf37e00d633f453dd4a6ee3d14006d9bdb96e49149d8e2804d3a0f183342077df84903dac58113e080941d80d6961864b0b6d22ad71c00dac4c52d72b431d9e8e05ce25c9fa44d134e40c77b53c3cb37c865b8601def6df8f462d6d400d67f44f802c87f120802b4d42f757158cc039cd3f2cf50b0b75d0f96079bf714bc281b966bf03b0c9bd96c9ec2c00da38070d6abda81e9c47d50c01ba57dfa25f56f18741f7aa805340c6e79ef3dcdbb16e6a094ae1c7937ed648033547f6d3d0dc5dbd03c57faf85c17ea85862380142a0bbd211aa30ec02836c9ebaa1a9c2d33ce680603e4023d05850d24c500415bb3ca7db34dff5c22e9815b8f10b31ec386dbe0214458e728d0e9af8603fa0ffec418b2c353f81a3f74bd73d7368600af3b5a75fa62d796f25340d69de528274bc99c7dbbb83d3f485f2fcccc5012ef426efbb247db806a626c7b49ae3e4958b5535c00dddc7b0c1cb7f6dc8222bf8c05bc764ace03340d92aa5f04526700060fffff0005effffba11dc5bc742d3f116ca4d01b372a7b56b014fe376381e40d6592e65c65b9f71c07059c375dc6b19c6b28e04a6c57ac655c8149d040eb16f16be82fca25608028c0a55a648ad17ec51c09446fec07df7f5825a64805a7262b13346ecebc1006dc6bd1b27f8b4cee181c930a04d35441bf40f49001270ccb344325c11d2380a0f60a3dffb59b8ec0d2dd8aece24249a74e280bce8dde593373ac5c100fd29e481e4178dc25e62781e664be0c57377843d00d6b3d4e1d9138612ce2580499f08bf2b0abe06809635b7fc84c3aa2819dc07a9c6755bff3d0330941bd5cd36752916381f510ac334dc4c4b9001b59a94f2e0cdc0ce181e905d3090321d7aec03163c6257263c17e86785a601863afa42e2f4b2e4df999f9f832db5d0e180753f761c4edebb08002d7fffc8002c7fffc800047fffd80005800038000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30657146884) (instOfNatNat (nat_lit 30657146884))) (@OfNat.ofNat Nat (nat_lit 30669197108) (instOfNatNat (nat_lit 30669197108))) (@OfNat.ofNat Nat (nat_lit 11223566123230702203097792210085883823726479755406263186000305350025163779746337234394824352587779540276946550892475826325465090460304662007648975276093458700262116775884017293158991934303729741029415536534537489719879326260740205383672020884650365864565980989058046204828749045677033997162114757311268514562799201242749561657841231058084104599889983590399610690722395762144618362808562034270131098824229257950410651195012630486184412882986548282530088429449966269295389341970159379888257906170356485872857011027608617663827103711282782597043686985026565319285826508625446447467498536457651057069456441364769660756691718582103093996035770069916613759020600309331386118971534820334209956189699610468982882222213903651353304924912373817189539902762853460207800707388612077472965535213867177561469523644318671932722032323193261963818875922450869352555483456136467714664556090313024527675356559758631648057284492379656597511859715864397978492400546181773888587091686504542330831379327831848403375458434761963871271687660299453360875965280844919251902285714207473287214064707602866831201885441334691543781157200070818752707190904696809180032472437668855875674606834050931580095911408409840718070934596695304037602525374823175103235864187818091554394813545294018796696611079160432011812624950037532640519598562555820285544487645705602459973557101138408172373059198957948399645884149600785399839136050091028739756260668638336582123239165020424042426346977050151713795146591136395416515129220306529831466857306186739645305197919812437093808094054262891948057836069208225410268573784988511267969632728823984335576022841487938262136021856102599843156288415715425378450262444073085215257539240916031740091108944101146161748314824170635014824379050733687532537699294234534700015622885537347585801361184137891620562109676465256119675754269815640200753089716732192075187838469891788001824735285567596355575403673596821039509009179910813916551446651231370387591821444123654581030851466933961866241040969065082776958839505822517206526314483391119533261918623771959741278159270727259157168614888992837709285258485598435552171042685685953198156889423270505355328329423070433651768080552695683592805878119541004587687776535681023718325636747809306422475566121331346593538267373333112618307396677071593795835574449807976650068762404092152887512079072427068643004830240102897433076690477109484593954581994639953536090582866363874677070701922603227240566416011015517183768686663251150822933942497453228622298324528634582201399675792013777014107971687617538818055) (instOfNatNat (nat_lit 11223566123230702203097792210085883823726479755406263186000305350025163779746337234394824352587779540276946550892475826325465090460304662007648975276093458700262116775884017293158991934303729741029415536534537489719879326260740205383672020884650365864565980989058046204828749045677033997162114757311268514562799201242749561657841231058084104599889983590399610690722395762144618362808562034270131098824229257950410651195012630486184412882986548282530088429449966269295389341970159379888257906170356485872857011027608617663827103711282782597043686985026565319285826508625446447467498536457651057069456441364769660756691718582103093996035770069916613759020600309331386118971534820334209956189699610468982882222213903651353304924912373817189539902762853460207800707388612077472965535213867177561469523644318671932722032323193261963818875922450869352555483456136467714664556090313024527675356559758631648057284492379656597511859715864397978492400546181773888587091686504542330831379327831848403375458434761963871271687660299453360875965280844919251902285714207473287214064707602866831201885441334691543781157200070818752707190904696809180032472437668855875674606834050931580095911408409840718070934596695304037602525374823175103235864187818091554394813545294018796696611079160432011812624950037532640519598562555820285544487645705602459973557101138408172373059198957948399645884149600785399839136050091028739756260668638336582123239165020424042426346977050151713795146591136395416515129220306529831466857306186739645305197919812437093808094054262891948057836069208225410268573784988511267969632728823984335576022841487938262136021856102599843156288415715425378450262444073085215257539240916031740091108944101146161748314824170635014824379050733687532537699294234534700015622885537347585801361184137891620562109676465256119675754269815640200753089716732192075187838469891788001824735285567596355575403673596821039509009179910813916551446651231370387591821444123654581030851466933961866241040969065082776958839505822517206526314483391119533261918623771959741278159270727259157168614888992837709285258485598435552171042685685953198156889423270505355328329423070433651768080552695683592805878119541004587687776535681023718325636747809306422475566121331346593538267373333112618307396677071593795835574449807976650068762404092152887512079072427068643004830240102897433076690477109484593954581994639953536090582866363874677070701922603227240566416011015517183768686663251150822933942497453228622298324528634582201399675792013777014107971687617538818055)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece603_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece603_q852_oai

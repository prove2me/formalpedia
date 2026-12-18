-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece276_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:39.441345+00:00
-- url     : https://prove2.me/submissions/c06a5c39-791e-41a4-8edc-0705db2a0e7f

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
private theorem piece276_q852_oai : Chunk 7703279352 7704427716 :=
  certify 0x1cf271b92f71fce557e05125d39b33e230d40bb4ef84d5399ddfde811c5b86846ae7b2607dc901deecbbf21475b50818d9a04055092a71b1bc6e4066841a865be9c0348fb96031c58cea4ab9a1050c32405ffd3ffae72694797e06d09cd7ca1e5e4ed3040d175ea2b4752c015e0813034943944afba0c30c0deebead57d4d0a2560818520c5ab4b93cb3a70c0eebcd8332c0e4a14e081451cdd26d061a55fc1026bfe2b3d26dcbcc78206782f092ad2e137f30408d00804f5019bb34862819586e19712be82c770c0e2b6ad57a0a6a5cab86065efa225094b4e36bf02e8ca4ad751d71997a0351dc124d278a0949c302a621a6f72a1ca377a048be24c3525291356c303e67c8506d51355f6e18180a677de8f399d7dcc5031c8a432d6c1275d3820496d0b015d85a0de4c302252a34e94e0ab5b8190db92fc9de27436ec501b91dd17bbab514edf81831b2f9891a478000c501de77d546e376be17e1807ff0ea58e11a00ebd01fdf8e33d40bdb9f258a05f883514378515b700ed1e5ae039b350dd81a7706ff49d902b660c502b7910c3d559a028198a01247f433414bd5c20c300ca2b0b150ef8d32d8205647b923b4e724dacbc7007525c96e674194efe1812539973911bfeb39009fb62b6f64c38694f8a054a810c95fd09b5c6c303cdf0e2f5936068dd818f0e8756b35257c92c501f3c5fe1af93dfee26180a9e031dfd208029cdf1c002f72fc6aeb1f3ef7e000bd9a316559910bdf140c0605c08381d6f07dc3d7f140e8f98df6d81e6363ae281983fd970b6c6a8f02c502940fd9de888e22f9e1811509cdd71b8ed5aec0cd39236edfdaebe70e2808c3a01c7d43d63b2ff1c099f8302ee63ae4b37e03995062df72f182a9bc703841a0f862cbfe6a5e181838d78f49fe35502fc0ab1e9e255c53964a4628129cd710aa0a461fe4c501fd4d6be74b6518c5f8a067109ca3c7e768b75c3033d64d3ba5f05960d618169be6bd2520d94dfc31c0a75ec391a28bffafb86061baf4cdee3356260f14009efe1f29f5a034b7e040027bfff0c0067bffeff35a0ada6342e63407acb037453647fe447ecc7259200e6a1cb6b3d7e636657240a12272d2336427372d2e681552c1d265f8de719c752c09712e50eeda0827683248170fcf3fdfb631f36034900f947e4d6812e1f87b59203542ffff2b51588eab54b019ccaf2781febb2cdef9205079cba03336a7363444b00744eda33aaa2574ad8a05c179ada983d69cadd140b22c41babed285d3d149603b10d0ad0f018ce5e3d2403f59798bf8875ed2f08e06a1fd23433cd8b6a9a7240961f55ff17f018e3d0e4801970c49628590c2cac5036f600dcf79cb5fc9e181099e63e936829e96611c0c8dc0ed6a3081007598e0551fd64aaeca799932c7021a4d7ac3f0c54ab7323813dbe0d7df901d27a2fc902e6a18ce4629fd42298a048e94232b4e71a212c303e7c8d7aa9c5613d8e181386cbb74e192bd1244501e2ed564444bbd1a4f8a0662646198ed8e0a373140fa3c2803edaf7310a081420ca64ecbc4686b30c093b0de7472df48b5a8603a44d877d172891acc3036ea69ecdd5b3af4df814afcfa01436ecad870c0800d48008c7ffed7ffe980002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7703279352) (instOfNatNat (nat_lit 7703279352))) (@OfNat.ofNat Nat (nat_lit 7704427716) (instOfNatNat (nat_lit 7704427716))) (@OfNat.ofNat Nat (nat_lit 449701049359463043662836117237616735514904008636348988991524373758807814462160352039441699320910971675017076950096208592040847081171199823501511955296317877172632835041374223267858534441779428359834434550861100173595916995724349667808611804057543458005409279220770237433693308106883107924945604513951440096937389587101688855398107320251847440378091613026153126135816819390403854058945338849142807059988594105107926691832682992562650012350875055150939456662312764794569225370830857009838542125609290219466825398127071575479657478481352760640065233898701079452515505363715426216116049084828253730131791716834621242116246083035721795171523622106260891889404662498796406895556347839132747719298006371291258144495363921114725280929781092778443542528324400768417613107563716698542354662605555749301769794944257558406144220368352702701408582086384242666241996608960734669316651819609309569319152482271362641380551125559050289655253273670451137273883826796413757804679275577136735726787666143551924745567561176761391118898469656541626837592655694872077150159095540632065394094342481280333603567768393204091906141071946380465987653581858827877787980801617655948524757033606992061679010555951012013257931897960441675514952338434752518420981204251764311680023722341966359093203634433126023610899408446083240557507273966642685648880273353200356295529804109851035914827187177625412486916473590786217725144308876543218911087019229289264609193006188057399928973798609252244711549991992877373871481721303505350398910463586651790612347920524203880022362357371205235711898324880603740075541285190957717758935210852670334034416466317462812994428348474078546288807101450016121447144690196104061332902738731533998419049254765956569571562870359385585986173532142483583917146977169281176732244537110845615584208418668493417157813570479285080318590018677886348510052486176046473522498668909170498739639869611357033712521465806253024695501692037485226574585517641275493221975962917933183040509629576144784689809936693591525398627208189461634442302363965615806587793578354489547057014194748894600656400010241626329798152473046514011135452091837259862051394067423505957047048519220751081037500225079483586967708422689414823282410442099123662212857276603898897305106568578049311452763860112372998562501852150882483857135727950751973534926242863994346318752934735286101712001774167174845260236777405455559156624311071736288085211307916380209782009431232172743838932726012355962803882165428832548262113173160457448317947455420623786077863205485543326882711441727499453860859654419478464295273370428778200379857228187516678687217601926640513270746502576941517841541579731536940888435250855212358924629226540604483529422540272783086034046521170859274726493442623275623199230521184848487006495851198352310343729801019784918531681774206977) (instOfNatNat (nat_lit 449701049359463043662836117237616735514904008636348988991524373758807814462160352039441699320910971675017076950096208592040847081171199823501511955296317877172632835041374223267858534441779428359834434550861100173595916995724349667808611804057543458005409279220770237433693308106883107924945604513951440096937389587101688855398107320251847440378091613026153126135816819390403854058945338849142807059988594105107926691832682992562650012350875055150939456662312764794569225370830857009838542125609290219466825398127071575479657478481352760640065233898701079452515505363715426216116049084828253730131791716834621242116246083035721795171523622106260891889404662498796406895556347839132747719298006371291258144495363921114725280929781092778443542528324400768417613107563716698542354662605555749301769794944257558406144220368352702701408582086384242666241996608960734669316651819609309569319152482271362641380551125559050289655253273670451137273883826796413757804679275577136735726787666143551924745567561176761391118898469656541626837592655694872077150159095540632065394094342481280333603567768393204091906141071946380465987653581858827877787980801617655948524757033606992061679010555951012013257931897960441675514952338434752518420981204251764311680023722341966359093203634433126023610899408446083240557507273966642685648880273353200356295529804109851035914827187177625412486916473590786217725144308876543218911087019229289264609193006188057399928973798609252244711549991992877373871481721303505350398910463586651790612347920524203880022362357371205235711898324880603740075541285190957717758935210852670334034416466317462812994428348474078546288807101450016121447144690196104061332902738731533998419049254765956569571562870359385585986173532142483583917146977169281176732244537110845615584208418668493417157813570479285080318590018677886348510052486176046473522498668909170498739639869611357033712521465806253024695501692037485226574585517641275493221975962917933183040509629576144784689809936693591525398627208189461634442302363965615806587793578354489547057014194748894600656400010241626329798152473046514011135452091837259862051394067423505957047048519220751081037500225079483586967708422689414823282410442099123662212857276603898897305106568578049311452763860112372998562501852150882483857135727950751973534926242863994346318752934735286101712001774167174845260236777405455559156624311071736288085211307916380209782009431232172743838932726012355962803882165428832548262113173160457448317947455420623786077863205485543326882711441727499453860859654419478464295273370428778200379857228187516678687217601926640513270746502576941517841541579731536940888435250855212358924629226540604483529422540272783086034046521170859274726493442623275623199230521184848487006495851198352310343729801019784918531681774206977)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece276_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece276_q852_oai

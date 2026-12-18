-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece152_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:46.719778+00:00
-- url     : https://prove2.me/submissions/f8c920bf-455b-4f96-89c3-151e3713bd93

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
private theorem piece152_q852_oai : Chunk 3814046436 3814090281 :=
  certify 0x1202fd916b53c406b7e062bab8af7676778bb02ba5f2b172a8d713e82026f30b95fa9c0b1c143025bdba63f38a4a69d809d473429be8ec2eb479cd03e42a6c9ab089f7405265803db4a1c3aaa18c244bd2c030d976b83dfe9c260169605211ea83e0ba6a20904097ea78a5ddc23d25e802d9bf6b2fb9b13a4351c0747d5b07d1dfab7b7e009d53540fb63a0f7d747030b8faad4a08cafbcce9206606518bb445d55ef40ce503ad2c2f98cc956648058d85bd3712289d5151c0cf6992369b5ed629e80baab46235906ea8d4549030bbabadc6a1e2967a02ad7363cbe03111dd1d240926022e60eb85a909de481cce896dfb8920c33d026cfef49f6619d9905a380f7255ee7a9937590fc08bba01a105c6de8de8144489909750efa8d931c061981962472cce118dc2b7ae03ffb7e47855851e0f3f77861f5e786073a79a8e04885c9d5bcf5f62efb4703a56b7b410d86e33ea18130a46b3ae820408a70c07b05c56eb409e216aa280c41e9c18ce2e77b77e52c08a9824dfad5d5a6de3c5f7fd35c30c004d14703903198b859a4189d80d041641c0ab9ccb236a3915900f58787845ab261ec771601808d4904ad3154f025e09e19ffd46f7d56181242373291f6eed286444d01a823b8cb3edfaea68206083c2074fab66d3ae14b02ff0d531f20db4609f807e3d63a7370b622cfc05e4c04c5e0a7a79a7e02fae714bde75fe29253240be7b1d0eff8575697e02c7df3c0d90fac6f9af32f540a66a4f69658d675a5b4d560ed0ea16c6f1c0276fbc0629db68ade80d4d14ac4e56278577d5fcd501c8014193fffe99739ba96bbef642ccc0cdd4b5df7b2166605df40a77fdd40053b02c7f4e63d1212af27a065cb59027ca1ab42c5140788b0effb6c0a35c813a8b6232cbf344dc05ed9941d071e7b4b2773b92c812d808344f316ba2ebdd97013595ddd9a8728a9605d9d60a3e85dfe153f0177d9b33e2cea1a86da596aa0465fdbf473a34c3c5e6551427e8c0d8896a481db59bd849c9b3ac1914073b0179e86a2815983b53990e6d60d4101a564c3f35e30ce31da1a7818e5760edc8ddf34e977955d3cfe98b12c1569a01f9d63621e52ac766d076b02db749dcdd6e7817b96225b52b2462efc06658d4955373c6264b7dc6a8106f6c7eefdf2eb4e66514ee6f1af72b5f67a580cdb0df20ecb33e724a4a6b5c08ea7e6c641d950d75eb00e64225130ca2dd450f440d8b0a4c50247186b21427da6f753372f6554d02f33b111a6a32af0d0a380c09f718932e098f8a36f54c0c8c4979c7e0c626de30be84f17cdd027493b14f0190deee37db1976764e57d31b44272513d1c0face39677ea782676030e2f62d89db6b3c86914f025d0183470116619acd0c28827a05ae028d240c0d8b71db925bc65e7531a10d7a9f4102f1b41bde40a70ea7a06130266bd97e3c0a40e2553ad24f3e5dc7a39c53348c667f320fead601b2f14d023cac7e453089767875835fa9f6996d1a749ad24f3e5dc7a39c53348b6077f835dc10b4adb49004afbc47a915b5831e7fa8e72c79fea34d030215e1378a15e1368206052500ae97f02b00ae954702b0f272f1f4f4953978fa54c057dc0df5ee06e65d5c3b03d39ddc23f74e753702b5db86a69daaeb6a694902af547e1ea8f9767dc752bc93d83b749b51f3c09d5f668fdb0ca291628e05817d6af2b3a1fcc23478be1d2ad1ad32093f36bcdf396d10294617fdb9bbfd977605aed2e9944a3b89a518c8c9fd0ae17e7a6afb7354d02ffe0fda20f2761a69a8ae6946dc69cb7964b02852d8b49b86c5787f15bcc8bb59bfdce76df8e5b3220c326d692309e94bde1441c3b2220b603cd5566f938d271bafa92dc5594361326ebe353f1b34684634499619c02ae9692b5b4f469a049ab13f8f2ce6a81b5b3ac4d7fcaceeb6a7fe2b7dc3f3039569a029cc2179b25b2774f40f35beb5bcd2d4b9c815372c7433c7629b86fd3bd5ea3a9071f49c12f96a245f56b482e2f498f6a9f2bcf6f55022fc3ed82141099753f4519ea9866e2f3cd49c7c5fa95acd182a18252b1633f3ded4a66a3314703147fabe0e2518029596efb7745ad562d240bc3087313a234d2c7a2812f3c21b9693f2d3902cfbb653f23e3dc343e72a9e60bc8558ec4e7d8ef6da864e0da021659ba035e22a6ae01edf94e21d8d4c3aa17c3b410e4bad61d8a97a5d241abcf1cd4bdb302a161c79c0ec78be0abc93a7814099f4a9649b5ca3b18d3c120e2c27e05c63aff35fcff96eb9fe20e5bb8c299aa3b6e8a2809466b5aedd45f2be7c3b07e1cf6354098fe687b2272d65e9e8acf335a66debaf40a0be4fe3e6dcacb3b8aefb6ce55db803fbb6f3ee85c3a8642b52374244ea8f190c5f6c8103edb6f4782acfb4181a0c0800d3800197fff87fff6800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3814046436) (instOfNatNat (nat_lit 3814046436))) (@OfNat.ofNat Nat (nat_lit 3814090281) (instOfNatNat (nat_lit 3814090281))) (@OfNat.ofNat Nat (nat_lit 42895781176651641394356231496492660955433670567727878991626067426479586863840245564269871264858343432528639601348518425724850155482892064974588037455266518094457543797814185383279474563785094694413817975791139152829100165004293410461905368817861474986867963044050622958175541598010777149483622370488503676502247778250556003992933476828013715107603973625867810314695056677490509791512571881636939318572198079144971456023451634341129051352851343989519245572612197615699752973196964242748212010082383740369968372637767583639535190797393053086739003698456408988260359926129235142516547791933389424490841183957466333981971496856787501716812337032056185645727032200104099720651676424173852983823737869742229920036092900587412295945981368520903029972783443529812475029602504084202396773516620329453954740420291956461992087631772966976435537201955388020161453821631611982140581417863520190923088546983984751802724222944173441203006930338687965633431991411503480769903204408821608797150773331753992505021172596164295981326377779326836024257116019818108739493028838875271378517029422477811419414975247344176348518009616043006904966401450207353971474202396281201849325226357852388996634160244126627047533156680832652168459876628079233367427013050749880348330976853800916755134937859570276474831571252344505025465769875393217206886317981924472235047641605628703965010036698206695086530562253325843934701679530008764991062918789786477415132183372982860682413045554346670864035622013415812642813410336985188567151947030773209884378353294280437347303010011576954273982985147109222908371674441995277448819894324634030459915045312994366494635919116488210684321597727901849477625816375249662106523923501976519803592364825023541201015475098753620508207211800489537055048982458572182946373310209636067239930451675511868175572846881885640959000911591028355312982907406118513711555357688426295502679741353597694876785537802080663139238311612726959577123767229727711449336177250485861987235437631240343868396652132260352301585087599014940944809964077287453998697211057503078395295650271372794335191752100935014501926176271226246073183457671389744868896264369046940170107670462829960525689127085636509529007830931038053339860530074792138702793526981695727127853754278308451666047529987696670154519609586556028060156180145550528634455165089572518555062833725299895533043396341014854594537509807811545763548960791096968277427696484482361535862203030886542660579601948075315827286663371446174324894039123961546247275136660412742264022260468167856407315418404487917565000510778952194812375354803614728516978589317918255832965040661157657591882078848160092571802027880572048495284779138982863690011492035318544358203474222201355327610785770703976732497287185010248326091981113548762769239384806195773675819354982408447075633437089495665445815991585871451980361961250862513406753133332064003043910491438199913618849831483929319472288080878982446693377166001824802397383044779715887054010427067039883063777315201981026954322027747885713252796063223001892936001502883766726230385373931323336372436782680522223405806018112505935486341684144308351969915525216083015903611175870969233667934674906584986145432718006497522101928206952101096073765780942429507273399631854807230940378733689396879811698526942386162578863192062379734837341615170952468124018735404145752185836063637253218496952987137520642579793434162705102361733737722417417652796468872946972039578415402332180820066206362142605645017652131827717367733265211999041899884539164545737648037305067744708241357161563842306706692841808693722299975286534071275573357449452361768217176345501771467289149976794511603091291804028057004906794639249027025763517648935016694446428779233821410734635672598704281221747044798219852137134079698842203420064630513266454795599381147695986048270896662039879245682795675733240509683652591048125350175860232627999768441098726011327206357976344345006289563929528448542207988007504515841550083220361353372035622433136760879192706335940272524243249685815355260278071898009072036213870420170987483049386342219222922263884818340130809189133668594237353982373349351946765452266806054361565233152) (instOfNatNat (nat_lit 42895781176651641394356231496492660955433670567727878991626067426479586863840245564269871264858343432528639601348518425724850155482892064974588037455266518094457543797814185383279474563785094694413817975791139152829100165004293410461905368817861474986867963044050622958175541598010777149483622370488503676502247778250556003992933476828013715107603973625867810314695056677490509791512571881636939318572198079144971456023451634341129051352851343989519245572612197615699752973196964242748212010082383740369968372637767583639535190797393053086739003698456408988260359926129235142516547791933389424490841183957466333981971496856787501716812337032056185645727032200104099720651676424173852983823737869742229920036092900587412295945981368520903029972783443529812475029602504084202396773516620329453954740420291956461992087631772966976435537201955388020161453821631611982140581417863520190923088546983984751802724222944173441203006930338687965633431991411503480769903204408821608797150773331753992505021172596164295981326377779326836024257116019818108739493028838875271378517029422477811419414975247344176348518009616043006904966401450207353971474202396281201849325226357852388996634160244126627047533156680832652168459876628079233367427013050749880348330976853800916755134937859570276474831571252344505025465769875393217206886317981924472235047641605628703965010036698206695086530562253325843934701679530008764991062918789786477415132183372982860682413045554346670864035622013415812642813410336985188567151947030773209884378353294280437347303010011576954273982985147109222908371674441995277448819894324634030459915045312994366494635919116488210684321597727901849477625816375249662106523923501976519803592364825023541201015475098753620508207211800489537055048982458572182946373310209636067239930451675511868175572846881885640959000911591028355312982907406118513711555357688426295502679741353597694876785537802080663139238311612726959577123767229727711449336177250485861987235437631240343868396652132260352301585087599014940944809964077287453998697211057503078395295650271372794335191752100935014501926176271226246073183457671389744868896264369046940170107670462829960525689127085636509529007830931038053339860530074792138702793526981695727127853754278308451666047529987696670154519609586556028060156180145550528634455165089572518555062833725299895533043396341014854594537509807811545763548960791096968277427696484482361535862203030886542660579601948075315827286663371446174324894039123961546247275136660412742264022260468167856407315418404487917565000510778952194812375354803614728516978589317918255832965040661157657591882078848160092571802027880572048495284779138982863690011492035318544358203474222201355327610785770703976732497287185010248326091981113548762769239384806195773675819354982408447075633437089495665445815991585871451980361961250862513406753133332064003043910491438199913618849831483929319472288080878982446693377166001824802397383044779715887054010427067039883063777315201981026954322027747885713252796063223001892936001502883766726230385373931323336372436782680522223405806018112505935486341684144308351969915525216083015903611175870969233667934674906584986145432718006497522101928206952101096073765780942429507273399631854807230940378733689396879811698526942386162578863192062379734837341615170952468124018735404145752185836063637253218496952987137520642579793434162705102361733737722417417652796468872946972039578415402332180820066206362142605645017652131827717367733265211999041899884539164545737648037305067744708241357161563842306706692841808693722299975286534071275573357449452361768217176345501771467289149976794511603091291804028057004906794639249027025763517648935016694446428779233821410734635672598704281221747044798219852137134079698842203420064630513266454795599381147695986048270896662039879245682795675733240509683652591048125350175860232627999768441098726011327206357976344345006289563929528448542207988007504515841550083220361353372035622433136760879192706335940272524243249685815355260278071898009072036213870420170987483049386342219222922263884818340130809189133668594237353982373349351946765452266806054361565233152)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece152_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece152_q852_oai

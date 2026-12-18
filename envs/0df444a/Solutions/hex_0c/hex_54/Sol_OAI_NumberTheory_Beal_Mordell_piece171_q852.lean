-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece171_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:44.566121+00:00
-- url     : https://prove2.me/submissions/f5233abf-47df-4f39-9674-585b2f260b81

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
private theorem piece171_q852_oai : Chunk 3817356808 3817649184 :=
  certify 0x4fc1b6570b4a0418e3a5e780232b3b52e220648bd00465676a5c440c917a009a470c12a59cef7ae15c1540fd31cfbe76085c6df89a470c12a59cef7ae15c1540b138b338e77c365c10503af31c4d677d47470243ba9e2da4b97625f9c126ab9e1f75310c0d6c035991b4d51d2d757d64891642f40f38c32b33d2195d34a80c49ce135dd240db5b18920bcaed29e80437c0eb4d85ece4ff645d55033ed64da738ea7271d1441fb685725e773c51403c184e93885965e5107eda15c979dcf1450261bf71c6414a83014180a0c0506028301416aa0c050576955a9416fb6e57a64302118cd3299abea5b805bfb5e447621e0f89005f4c0846334ca66afa96dc9957e6bde107fc173f564d301bfc4fbc0cd3c6199a20f327a3e94816cb14002957604ad2521f05515b5cf0f6d5c10090fe4175411ad8152ad4342b6c7ee55cf0296c0145188b2b907bde5805a117d807d3695b7c100b888d4d79be91d14341f68cba0617c77bc21d6f016f3d2e4611b56d91c975358ea8814d5223ba7e8630d09f277b93d1332c8be1f9a02cebd986651cb2f38e63f6803de5bf8ae28047072cb028a51fb1ca9e1450a7ae04cd643b601d9eb0f11dee150ef3b7bde966b3d00f24d9c86e5235cf84d4b02f37fa4f66d928779f8179bfd27b36c943bcfc0bcdfe93d9b64a1de7e01d11bbe93f1e1ee1c4ede955b0318bd13a8d7a01e71e97849e608a588f28a7476957029b835dfe212799701d29de534e3222cecc753c0d552997390685cbf5c381120a8ec1b4903554a65ce41a172fd70e04482a3b06d240d5529973905c173b83d519b932f74103554a65ce41295dff77abe894f83afaf4f00259a5d8d1b47269ca0ad86fc71f2bbfeef57d129f075f5e9e01d73ad43d165cc31abdade2cdc000a3ffffa2d315c43337ee676c54b03c7100a2f1fd20fdd80e87185d69469f3077932c091206d67635de90bb599604292425c378d194ccb3240c5e92ddb04423528062817def96adbe5f30aabf1c08985693526439d444349606706a46cda8dcd9cc5c702d18a2d2c7b5862b8aa380a6ea113d47991a8630c07f2c41e06c15955825a48108cbae22e265a1347c50386a11047a5c159256180fb1b301a86f60a6bd02154dd3cd8ccdf91be18073f70c339bc79c15c1026040720be1650974820302ac72286ae182a142b3407fe019c066326941e0808c70e1ef3f1974dc3272c01f5a54f51067da5c81206cb61875065c5ff3b2c045683aaf0fc2a7d76013bd48378a965cc6584700fc1527914d8d451d805b38aa37748fc552845019f157d0f3946cd5d8121c11a3ee85f80f76c5017783604c46c86ee9b89d7aa005a7749b46d56eb6fa26acf7439a6db2e42b6581331f77a2c48d37f5d0c056bb1e79fd34bd19cbe4809f106efbd6ed5edbd80182800598000480001800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3817356808) (instOfNatNat (nat_lit 3817356808))) (@OfNat.ofNat Nat (nat_lit 3817649184) (instOfNatNat (nat_lit 3817649184))) (@OfNat.ofNat Nat (nat_lit 5978213723802239919941647626922538960773554350015490630431471308135853310511716658352313744675957515638839685282371569251235348910557435749663106947475656870122517841229121230665359832606187800521980253260911875035814987024192014688041995450425101329684745305564387756377203806677150456633178115276699317791818499288454253238586197621285010384655187546191779508344985765787328879735835495775411812219356419395097443015292814203897988462561679087380612879065951361977220903583884793031294023076719474711727434856608936243942594623350155565210265245872254233840774734541482302235388995885476931794401198092432494544050820339909464820565879924055554089946983501959185602352427036461143125577051954239612320938721484004955947378206349201123260078000445569152505388528200990923675363997102354530165484056925178884822009996206707237064653615844957114390551615865103066447729796196629038594964629591861267492040327427023629114812800511059625435639923425483641560759602908452689785302733454448464554323209721516137239350402896066191633403561229158076956821265669581142850466647142652804953704513167227802873895984739601720903527902546865423959160687450141249723524297362344555488952769396899624276752892611488830074271669456078716576618472510751754157804908809275516352315269992074679887570049180276576463451643062232988233577036587366835984797640285715605695939444477445368355343178521982582624312603601027327861618680595516820038673010645361646746796993724799525136616971624613717221782301651333293769825830264607944694145877650231317037534210554421549581568244315291546323397851352238080071879711638415258731707442523534839804109424308033764508608443189713845905713151300127918637119901540382451623771122890533437873984109036554086438299598927493429259560037729906295334449909653325682761439986627612577504577242998718694375246285503144666647751116894353642572924353290152557818464993332844601473834599032711260769470538384406839552368209578597737476895338406208154514185136477715944547639063094608408011276025214349119922692365358598377246669855512968212864902877682916708830154803129645741393812018638995060518907300612045541751144696990014721826749483924783789758214250903460478231867836754308152883890666469411100378442478498478039071766915132077582696622821177039075722170626951037826287002088192812662902161724945744295615471564814630404244508879820545972894403804572803837222270858784873981098566443189289563929043157123596854950228583647855452566438176656794758968873054633984) (instOfNatNat (nat_lit 5978213723802239919941647626922538960773554350015490630431471308135853310511716658352313744675957515638839685282371569251235348910557435749663106947475656870122517841229121230665359832606187800521980253260911875035814987024192014688041995450425101329684745305564387756377203806677150456633178115276699317791818499288454253238586197621285010384655187546191779508344985765787328879735835495775411812219356419395097443015292814203897988462561679087380612879065951361977220903583884793031294023076719474711727434856608936243942594623350155565210265245872254233840774734541482302235388995885476931794401198092432494544050820339909464820565879924055554089946983501959185602352427036461143125577051954239612320938721484004955947378206349201123260078000445569152505388528200990923675363997102354530165484056925178884822009996206707237064653615844957114390551615865103066447729796196629038594964629591861267492040327427023629114812800511059625435639923425483641560759602908452689785302733454448464554323209721516137239350402896066191633403561229158076956821265669581142850466647142652804953704513167227802873895984739601720903527902546865423959160687450141249723524297362344555488952769396899624276752892611488830074271669456078716576618472510751754157804908809275516352315269992074679887570049180276576463451643062232988233577036587366835984797640285715605695939444477445368355343178521982582624312603601027327861618680595516820038673010645361646746796993724799525136616971624613717221782301651333293769825830264607944694145877650231317037534210554421549581568244315291546323397851352238080071879711638415258731707442523534839804109424308033764508608443189713845905713151300127918637119901540382451623771122890533437873984109036554086438299598927493429259560037729906295334449909653325682761439986627612577504577242998718694375246285503144666647751116894353642572924353290152557818464993332844601473834599032711260769470538384406839552368209578597737476895338406208154514185136477715944547639063094608408011276025214349119922692365358598377246669855512968212864902877682916708830154803129645741393812018638995060518907300612045541751144696990014721826749483924783789758214250903460478231867836754308152883890666469411100378442478498478039071766915132077582696622821177039075722170626951037826287002088192812662902161724945744295615471564814630404244508879820545972894403804572803837222270858784873981098566443189289563929043157123596854950228583647855452566438176656794758968873054633984)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece171_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece171_q852_oai

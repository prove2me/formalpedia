-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece471_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:32.611216+00:00
-- url     : https://prove2.me/submissions/3a5bbb04-cecf-4ef7-9861-c79f74d4cf52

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
private theorem piece471_q852_oai : Chunk 19268549064 19274551805 :=
  certify 0x30001d00015cce187d772f3f9c1e51c05deb8a3d4ecfc1aa3219606bd8823448f0cb7137c702afc34f6fcdc97731618185413e0155ca2ec41c500121907ff243afb3661809c781059f1d6bff330c063f9b8878e206177604f88f20355d9759bb0395c755a66f2a1c5358a03551b82d1d3d1b7bb036da0ebcdc08ba694a180591541033823e5049a32c0a19b2f9f94975a997e01d929913e62b14bb2b3d91d701c29cfce4e3cef69ca0303ba1bd584c5feb1403f9e2745902ac9afdfce4aa8144ae0febe893b0e641ec5e6c946c87e59f92007db87d08c84c7500c300f0c69ed2a4c5e68f70e5801c4b3b3734c2bb5068024b17bf6d6cad6281afb527b4f349369bd01418057751c7019857b4e9418077382786aabacc42e5aed52c998daf11639a061aefe0e5016c3ebb00325bf6ff13d4695cac8b56b80473215b86fe92cb98005680008663b90363b9eaf8501b9606fd6e7c51a64264b0772402313e586833e8b7f90e4806132517dc5ecde89b0c02324b76a2e122e359228180a65ad695474c69bc500ff6ef7fef537431682014bdf021f7cd9fec9040c5a21c3ea4d2a098a080be9e344a0f200022a972c0e3ce89e9482f67fde80e9912d687964dcc5c84900da6370c884d88aa6b07d792d801d83a6ecbb3531cebf6919d4cec394b5abb9979e01d2ba68640bc5f76a2d1cf014f141ed3e04c2571e3a0ea92afe48a1df67b24088a57dfb8845d565e80b9523f00f51c8200e972c019e786de46cddf6688600f83fc0809121d67c233deb64054fa12f6502d96a75f0508ffd1eba926f86babf440585995e058235da9922ad046a18731ab64700d1e9de5d17a8a23df803e7bf81cedbe66ad673cd0118064e101cd55e6a4789f1e19e7d686c4cd007bbf61d9d5924d77a01c24ed795c90eb1171dfc1764029ddde2f45eeb1a747ffc23828d1d09624c500a050a5425159000a90000ccfa451d9c26f8ecba44cd006bc5c0b909d36b8c0992041955c58ee3a6a383040c7aa99bd458bcac8386016facf8c98eaff6e771400ce1ee6feccede57600ec722005faee4a1d84f1cb6404d55f7bcc04ec65c7a795d8ec9d1b92b6eacc901a1aa950433272277a01497080a7328094dfb140201e976c6878ff976016c06d82a76ed295b1fb3400487dd624f4d8c0029c0002b51a06fd6a86d6e56177340aa678eec673ab7a51de48016af19e0cbbe6ef0131c0c8efabc826aa63dd7e03215f15d320a74591430213ed35d92c4ee3202459a024dbf00904c7e09206c70134b640d5d02f3c77a06e105de3d27bf0775c300e4165bc52459011246d6b42d807c58e1509d87d638fb4dc98dd044dd27061a380e0ada15a83183cc9c1013381c547c8d5eddd48a025653c77bafa59ae402ca65bd39e05cd470279603222154c286aabd35f9019fe2eadd519a3813bd462f9e2f0e5b2fc02023f93a69e7846417e083ae01f0c4b0986ae3436e074c1b781f7bfa3bd80a581bb56f603e7e8bb10885238257a4c3b7600f330b1a68258005180006800088000280004800028000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19268549064) (instOfNatNat (nat_lit 19268549064))) (@OfNat.ofNat Nat (nat_lit 19274551805) (instOfNatNat (nat_lit 19274551805))) (@OfNat.ofNat Nat (nat_lit 14929558424852419133384855053067030845291497355244856484424470355998085751869889075584920543759760041490792828875340604262895623961869716871904580960402934890248252825143952764447186653253533891208432370363018714163387914478980028160407333567670637096892320868979101172531258022598200816233554751958312809733682013970040572684839134468948196660529207845642235795445900341552465381132146741884949629210975633384689273657078490307283548416857420458593917825079856659886248537874455287933867454277277489429176847561192977071257322423063205115286110983048076971166479041533429954710616593636269796641810417326937944486140984093359947199281732693267114030878549365089104152000289624002227349893028865989085552182344433933811066743167109782675857813701729207695287015883672415463246675616776963506288630233242732912415523538920458232213948258796639730945380661121740507892193724213263108746026610772766354888519926947919372715924552981134744567888096485301616208788445048495066860355625474610897117460444275646167987395332966173073756309641633247815098489028539457551338160477088524143394620824216562868070233322132652205302294451915941042518808087336591163248889711659855694930361652087101643851757446829687578204380501828654097738171139118207900427946376595021845242319742693359274109053375166561277178234364091825019606314246780156509020578986958317250199241344410997177147486983324296043119644860973027146425870258295577301254679795306693898955150344923871553964905716118705569033538373480449480045678645894032115569971209333735170067371832926450380289427721508250632777480538840358726476674555158627194712190996584266753855544136576446246405437194220487525349637571840076172615606739897803958904797453062521650223642606064534400596021810891876186044779471612987813214433389911206658764649243076390037826514448747323133726086693266396541727221872181668838334059947916800459865971077144371387583061709361049507915764195036672528092837582864755651451278294621179421632910213025571367224268076574938133527481765077124192424730773942989852081340538202902707431128680939385029178049496912003128438480275026361115537539918477776852272171989870346036292062057109769439604944146190894858446115137296771824228660069008791377019734668483022752628376451023428449033380506768316565690770200362991285732468340418753797502055807336835596631397857541263950702735919029195032272619733438826399890454256479984201054693179972831500868258534346036213964330205900503572889524015490649271575110649836105596787541669034480955735008058338596005108380791309294080005982771740238384414347572103892483468929172109411441302691619198948261747936823361858174195492896611601681862537792454660) (instOfNatNat (nat_lit 14929558424852419133384855053067030845291497355244856484424470355998085751869889075584920543759760041490792828875340604262895623961869716871904580960402934890248252825143952764447186653253533891208432370363018714163387914478980028160407333567670637096892320868979101172531258022598200816233554751958312809733682013970040572684839134468948196660529207845642235795445900341552465381132146741884949629210975633384689273657078490307283548416857420458593917825079856659886248537874455287933867454277277489429176847561192977071257322423063205115286110983048076971166479041533429954710616593636269796641810417326937944486140984093359947199281732693267114030878549365089104152000289624002227349893028865989085552182344433933811066743167109782675857813701729207695287015883672415463246675616776963506288630233242732912415523538920458232213948258796639730945380661121740507892193724213263108746026610772766354888519926947919372715924552981134744567888096485301616208788445048495066860355625474610897117460444275646167987395332966173073756309641633247815098489028539457551338160477088524143394620824216562868070233322132652205302294451915941042518808087336591163248889711659855694930361652087101643851757446829687578204380501828654097738171139118207900427946376595021845242319742693359274109053375166561277178234364091825019606314246780156509020578986958317250199241344410997177147486983324296043119644860973027146425870258295577301254679795306693898955150344923871553964905716118705569033538373480449480045678645894032115569971209333735170067371832926450380289427721508250632777480538840358726476674555158627194712190996584266753855544136576446246405437194220487525349637571840076172615606739897803958904797453062521650223642606064534400596021810891876186044779471612987813214433389911206658764649243076390037826514448747323133726086693266396541727221872181668838334059947916800459865971077144371387583061709361049507915764195036672528092837582864755651451278294621179421632910213025571367224268076574938133527481765077124192424730773942989852081340538202902707431128680939385029178049496912003128438480275026361115537539918477776852272171989870346036292062057109769439604944146190894858446115137296771824228660069008791377019734668483022752628376451023428449033380506768316565690770200362991285732468340418753797502055807336835596631397857541263950702735919029195032272619733438826399890454256479984201054693179972831500868258534346036213964330205900503572889524015490649271575110649836105596787541669034480955735008058338596005108380791309294080005982771740238384414347572103892483468929172109411441302691619198948261747936823361858174195492896611601681862537792454660)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece471_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece471_q852_oai

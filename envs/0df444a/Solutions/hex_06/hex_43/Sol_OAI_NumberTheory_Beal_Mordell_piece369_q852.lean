-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece369_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:02.933855+00:00
-- url     : https://prove2.me/submissions/c48c70d5-3c1d-47b6-be4a-6423f76e296d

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
private theorem piece369_q852_oai : Chunk 11626368328 11629145528 :=
  certify 0x12e6e3c007b960bd1886015b66e8e21bb85e8cdf24015a34dfb95cc0b8f20807af68176a20b8866391c0032cf0a03d0a587f7e00f156e9e993adb503f01befc759667b30c329a380ad89343ea99514b2ac50088f5655ab53a705158a00cb4ebc773a83cc7043020a0b1c7f13c5ac3e82024ea53d4f6825c95e4301df6e5abe9c074b4a61807ce3e6b219a2d660fc01fda8223a6607d3020801a9e4c839feaf264fc0915307fe6da0c6604306eb61d8bc5ab51c3038faa9417c566d6d882040e8f3faea6838a2d04058405b86de73eb262080aebc67076b05d678fc0506077702bfdcb351f10f40afcc4c0ef2305cd97e0084ca5b7a93c96e3b02001ca00073b9c7f932907f572da86580da5c0e7b9d707f9afb52c0150d1c2c5eb7929664a481715ba8a73e0b18aa1b1c0c27be2fb2823e5238ee480e7fdfc8c7348ab7c2b1c00b2036eb62fadf97606401258cfb2d7a9b5040690010ddb7503ea7ea280fd070eebe8a840b5dc50091f7e901a22b50ead8a03e938426337512ee402559d872f30d5f5f60811bceb5331a7b1cdc02ca4af7a3e16636e028f1e65092b60386f40a35f242ecaa029d6a0806a32e35053b090ecb532c08e3986aefd30b722f5c6681bef2cbef73641703d0187ee1bc49812eb97a01d56c8df9966620b68470090018d6d5217d9a7a0400484000d4021713b71a576152d91340603c843d5f2684baa216680fd62183a6d3ef4c7d012c07f9780c1ce92aa8838a481ff6128f723e9b144191c0713cb9b9bf145bff9228026028c780c796d246c50169ddb923ac70f8ac8204b9100b17823449c79140d1de82ad609e55fe2860464a7f8bdccf25dbc1140412082aff4b644e50e280034f8cce97bb7d62fc07d800b2bd98a1eac208080f63e4ec87b65f9d0c0263fa26b5bd0c0447e018635b5fa14d50e03f02a9866c2d07cf7ecf82002c9827bb1447ae43f02b3b06c08fde6db9902920646075865d13b723b00ae69e1039e79bbbb856580b35f58e1b924f952124901a496f3be5b7ebf47a07aa7896379171570f403fb03ee255451da80ea39a611b976eb04064903e5ea90d84f72b1b80f6a766bc3d854dadc1d2c079630ce1ac3418c7732481a1e86ee72af608dc0f4baa38aaf6e549f60801dc24274ea2c7a9bd020024600062753a8ffb321a87d6c8920290f42b04d562d64aabcb03793511fa6be8ba193a381a36cc6dd228304ba5dc9011c720bc98d5acf6de18002ff8542facd6278fc060c4f58a12cd06dae62814347f67aacb99b632c5025e388b737383a26d82006bea2c6bf3317743f037dc4402a29305c438201a0d7757b7309ec3343020dfa7c69eea3e7ae85e9a0236a5f77227508a470400eab7b74e15a61437e03a599b847d23c41ea28cb03880b01f85d55804d9f05c545df9b33e45017da56e9f1863515532a58026357629371a14eec0800918002d800108000b80003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11626368328) (instOfNatNat (nat_lit 11626368328))) (@OfNat.ofNat Nat (nat_lit 11629145528) (instOfNatNat (nat_lit 11629145528))) (@OfNat.ofNat Nat (nat_lit 142294864415268557327940160034814604992969913916819585721798398892122115715736533419257413374907402628901065525978567217871416220324298216348387106867585891122175715957785868534258972487884666622526725657372501181527692068479647603359640577309786503591922785123072407627651477986189178340856861561100853912209952551296152066251859037658115774107454626267460064714018952668481115857092288867242200298904825929927448208073757086603691217117529078291974707117722308204744350680634190419817679472845621418087004984135358890755464933525684596545289956853391477393368597217150675458221178186876695207499041096747750891148591474552955853355635437719430815060535434832227477633257056601028884437032797925927376760296938517762804729055021405710943413294878623217064615405645605055709467694116495851311976425033012415180653076372388458229589960543247292624688264146845783141479526391493139397457234233240755240760708543042408855111647030031278293512731637824350092626359243882244118556000904469291525620806215679843195144641439371352265594388704007488120679250623991665397957908606587562553481526859855632497605136266800926041602961125880094659324650855908311108402980149756378650442385398773557049966116629250298691766606380913733131703296675996800940235392002959882232492122320296768243883674848814963629905734199363588037126956856372347240455996083468951490565591101367925194336417407608511723391796945357715602250504187623845248970716388849340067168029662356288882617039343402246133971589330595186221333033075664592832974848323122239672587369097849148433941258782429027409777668548236711302890942563655354279823475063541389460016736802210638242575934627001521905017266786130007189078011738488436568364179921596288909545173097571523082850381429395808567631520893410588458402790552483716386643881723089508158638854683696821843752306155920795994539584510567889995761809675108851369837349128725380356962018031866501186701180765529149241275557309739145372462730307845174770474079551918322674634930000767091551334441986348624898232418354766647438785803496196996571687147013684410143114135403928113679378403866924047164535973624951430151729196188659461112627635581018580367393433469184714431314363701521329531889879727234643246665510762240191107225270879374054329851932968178029138538098698373824197418157311772673721515645782428713590517275263551230609238443226864125650459117491345953791535436827196886775778493152080945167425879529329381101684338762221642230867837541688033568168674141757637771999461357372202017767402780898565728446907391045795842) (instOfNatNat (nat_lit 142294864415268557327940160034814604992969913916819585721798398892122115715736533419257413374907402628901065525978567217871416220324298216348387106867585891122175715957785868534258972487884666622526725657372501181527692068479647603359640577309786503591922785123072407627651477986189178340856861561100853912209952551296152066251859037658115774107454626267460064714018952668481115857092288867242200298904825929927448208073757086603691217117529078291974707117722308204744350680634190419817679472845621418087004984135358890755464933525684596545289956853391477393368597217150675458221178186876695207499041096747750891148591474552955853355635437719430815060535434832227477633257056601028884437032797925927376760296938517762804729055021405710943413294878623217064615405645605055709467694116495851311976425033012415180653076372388458229589960543247292624688264146845783141479526391493139397457234233240755240760708543042408855111647030031278293512731637824350092626359243882244118556000904469291525620806215679843195144641439371352265594388704007488120679250623991665397957908606587562553481526859855632497605136266800926041602961125880094659324650855908311108402980149756378650442385398773557049966116629250298691766606380913733131703296675996800940235392002959882232492122320296768243883674848814963629905734199363588037126956856372347240455996083468951490565591101367925194336417407608511723391796945357715602250504187623845248970716388849340067168029662356288882617039343402246133971589330595186221333033075664592832974848323122239672587369097849148433941258782429027409777668548236711302890942563655354279823475063541389460016736802210638242575934627001521905017266786130007189078011738488436568364179921596288909545173097571523082850381429395808567631520893410588458402790552483716386643881723089508158638854683696821843752306155920795994539584510567889995761809675108851369837349128725380356962018031866501186701180765529149241275557309739145372462730307845174770474079551918322674634930000767091551334441986348624898232418354766647438785803496196996571687147013684410143114135403928113679378403866924047164535973624951430151729196188659461112627635581018580367393433469184714431314363701521329531889879727234643246665510762240191107225270879374054329851932968178029138538098698373824197418157311772673721515645782428713590517275263551230609238443226864125650459117491345953791535436827196886775778493152080945167425879529329381101684338762221642230867837541688033568168674141757637771999461357372202017767402780898565728446907391045795842)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece369_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece369_q852_oai

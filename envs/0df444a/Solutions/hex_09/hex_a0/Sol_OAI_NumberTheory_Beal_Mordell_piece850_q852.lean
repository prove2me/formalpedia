-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece850_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:54:37.397649+00:00
-- url     : https://prove2.me/submissions/581bdadd-3477-4888-bf30-19aa51ebf60d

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
private theorem piece850_q852_oai : Chunk 68156553536 68276921960 :=
  certify 0x600031fffea00049fffe48ebedf8bc0bc9b141792070a750dd78e111bf0a72400fd9ef4bf070854a1be48100024ffff100026fffefc14b3b4763f3a310331c0a6f62d0561bed9716081e841684c702b7e3e5b1c0800137fff67fffb7fff533b212d9e25c35e361c2681000230001095d71913be39e4d42852c03e15b8fb0e999bb329126810002b0000fcffcebbf884dd037c100c9a01eb9b50cd12a48a02204998ffe481142a91403da53441f27c72af088e04000bc0003221837f5435eae2e2bacb005623621107b890460b9204000c400033471a4f61e332e7b944700b84e62495666237256258087f59522f57c0078911c0096f98db5d2b348abf29601a93401bd5d20f9c1314022a5b69f642e3e5a322814719a214fc71d3a524500430cb644b628f629f807bd545f8b6575247ad1c0adde56d976567800086000ce73dad47e9d374c301c9e14f57c6f07098a181000330000b5e57af8abea643baa3c9007b7cf5bce7d6e3f7c2381a5f831f0db478fabd020006600010ba6e4bc210aa17e94a2581bc3131565af8875179d2c01e470c38d5d13480c8601748d7750cf8bf62de9240f6391913602ffcf5e8606dd63472c7d1441fd04003afcaf4b59e625fa0817ee3cef964622a39020006600011f2aadb86d211f509f8079b2a3c9a0d22bc2e732c02e05934501609064678e072e533e49f3e48463f0320d92845803a915df8189e58cd19ba0f8adf0c080019800032d2e4cab6815b303577668029faab78f74479f9dd490317cdf5bd3efb25ce2180cb6e4cd7b5fc048e691c0028fb1b941268440a86016c433386a000e69c547007e623a8e4c270b4c0a3805530b3cb7e6aa9644100fbda8ba99e774790c8a01056914b66c6f9bcf4080018800020c7fe7996d489ec3da2480bb780aac79571d2f86c900a157a5661a2f227dd8a04000c40001646a0f60d722d46672ed3402f843f4890e87d2e2b39606917625ca63ff76a7824b016e893fc86006e71e0e38060fd606547c50e90b450209423d25f3f4a632618066954488d0151f71045006a8fe40612f8378818a01bc93facfc70d4cbb020005e00004d0ac6288c7a5988df818a2b8350a791e4d2fc08001780000131602a5e886bc2cefa480bc04e5801a7b99d1024900834e3944bd392a37a00c789dcc75e334fad040c58ce4dba7006a4a4a2802ac3e318b8cb96e9211c03a7d08aa5d5dedaf286065eede592974d4ba7f4700de5776bc4ae3dc3d22381ed51e7f7a2a45b39020005a000016f2344dcf20e19b0c8a00f091bd09c247017429240d89c84aba8a2432f1a28039dd731283b20257271c080206dc4b6d80f78622814128510fe0c76e6f94500c1d4ac8ac55302ec4a3810002cfffff9bb3ab0eff69f1baa4500ff201da7dda87d4c6a380b577d2aef5e4364ec0192ede6a2a8449b73a2807d49e218b8ae3df16a12c0e8b0e9429439a5b5e804b210d40ab1e6ac5051c0c99aa76510879f6c7e01f376af230a1d085ed14080015800028000e7fffe80006800038001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 68156553536) (instOfNatNat (nat_lit 68156553536))) (@OfNat.ofNat Nat (nat_lit 68276921960) (instOfNatNat (nat_lit 68276921960))) (@OfNat.ofNat Nat (nat_lit 414377960860183234931847429807227313746091522192187020972323298916317840330527964033388031060410873380812387811532491243056006026228245500941566531904510387705984535774796076800018142459133806145217005554212583929956982403826055876719688269043160347050562494692599166592919346774470858375325585480942940031575656296237006655382307174563167881292554809815277779357065655680458642229302544323159005004416957114100039597748095696916561213188652775745687119414845617296984793323033646258589852775519860126169442534964980791889663324333249450468744600455699751710178768816627993144282158515082044850207738059036669895838797076969607333426492214443540700478908145733399858641081736720644263615788812299963437367614931268709979972273970493293779013070990033622110268231251741369831869282101173840681487950355284720027848721953711579788387537663618613860421433920847620928300799592387925288407190272206633932279390538822656463703565961068119261828421558186356321321442206417075432689717079244526061724621291286176627419547166515936988013122923450205104909173735067779716397924165646025410347710288872488115757617750351162458444927172677021807859471335745935100764626358460169219675185240735572480319639639493666380063561167414667988052986262105849443803226534262865793627129960298963613338707741344477091683728568196935866798779832643527327265859383388974658650406774904138261441159375390365772775482343366633565535556851534340114824253759202897810116420459784118181136126162487757882328107700284363059339863061561279290786958648743485689742784996451657279204537573946969599019016636352361256734906608543277055996328280000855634740144250711123943898399779618059372717004048800354666788719526931041186039830653464727774024695529136160772162085579887295338777474246939574886043037513652738151592020989386556505330853403205572897154004491568687611997108325267541976973618753402346044810624533640991787100388044435394013231456115052551284995278814350522419202440643146015546493496148585075633787251021091194828689470137112845661120452976630432011903454481907736124912875078725983004522037559837018799224047956114363162146635230307591141768897845634051068348155410565851114416741834960141567241400626953785201584974927756059500631340097751443302679887588920646268157076623681849120384055960749965601871965189992463805567655194938491413820879937481301572477459493498042514687312184507134471288622041649564085953055534915699995629401441138457475934474843654082851922038849188278795382340284189668323673255694073116518380937118576193069464730884980543577620147802070973049963559948568243899943176315660509970317218257372467910229681448871172082424257541832721) (instOfNatNat (nat_lit 414377960860183234931847429807227313746091522192187020972323298916317840330527964033388031060410873380812387811532491243056006026228245500941566531904510387705984535774796076800018142459133806145217005554212583929956982403826055876719688269043160347050562494692599166592919346774470858375325585480942940031575656296237006655382307174563167881292554809815277779357065655680458642229302544323159005004416957114100039597748095696916561213188652775745687119414845617296984793323033646258589852775519860126169442534964980791889663324333249450468744600455699751710178768816627993144282158515082044850207738059036669895838797076969607333426492214443540700478908145733399858641081736720644263615788812299963437367614931268709979972273970493293779013070990033622110268231251741369831869282101173840681487950355284720027848721953711579788387537663618613860421433920847620928300799592387925288407190272206633932279390538822656463703565961068119261828421558186356321321442206417075432689717079244526061724621291286176627419547166515936988013122923450205104909173735067779716397924165646025410347710288872488115757617750351162458444927172677021807859471335745935100764626358460169219675185240735572480319639639493666380063561167414667988052986262105849443803226534262865793627129960298963613338707741344477091683728568196935866798779832643527327265859383388974658650406774904138261441159375390365772775482343366633565535556851534340114824253759202897810116420459784118181136126162487757882328107700284363059339863061561279290786958648743485689742784996451657279204537573946969599019016636352361256734906608543277055996328280000855634740144250711123943898399779618059372717004048800354666788719526931041186039830653464727774024695529136160772162085579887295338777474246939574886043037513652738151592020989386556505330853403205572897154004491568687611997108325267541976973618753402346044810624533640991787100388044435394013231456115052551284995278814350522419202440643146015546493496148585075633787251021091194828689470137112845661120452976630432011903454481907736124912875078725983004522037559837018799224047956114363162146635230307591141768897845634051068348155410565851114416741834960141567241400626953785201584974927756059500631340097751443302679887588920646268157076623681849120384055960749965601871965189992463805567655194938491413820879937481301572477459493498042514687312184507134471288622041649564085953055534915699995629401441138457475934474843654082851922038849188278795382340284189668323673255694073116518380937118576193069464730884980543577620147802070973049963559948568243899943176315660509970317218257372467910229681448871172082424257541832721)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece850_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece850_q852_oai

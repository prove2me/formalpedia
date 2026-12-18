-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece489_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:16.719087+00:00
-- url     : https://prove2.me/submissions/b6318806-8d5a-4f51-83a1-dd9a64ee9fb0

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
private theorem piece489_q852_oai : Chunk 22568559104 22575760892 :=
  certify 0x19d096d563e0c1671f749601f130428590cdc8190400e76062a65a6645eaf0928802d0ebdd4118a30e9fa831934e62441d2b23805ab060b6741050e3d0096f5a60dd4c22998276e780a57e1d813a12b0dc750e83cd99c50c09f81c01baaec15e734dc00c79a15112bb51b2d68e06895b49cd3032ed66916688b1aafba4c0de5806a7df07b95c309bf10c02380c1eacc2246efd7bbb6a81a96ffabfcf67b0f4e71dfe39150dd45f3d08a981e2c0ce1ebbbacd600041fffff2224c31490c7b56df818617c4014641591abdc900388790ba5536f4e4a19201e2978d3b1639b9ba5140786cc5f4d233877d862804837e634769fcf496c50343e8d5f1d738d9fa7ae580dde356864966c8a60ec900df1fcfa0a540fc6dbf92000bf640e20c4cccbb01d2878ebf07bc735d80236779735fa2bb5006429148e4af8c513f8a010006fa869bb393e1040152fa49b65091cb52e281f3e6c163c529d350034228ce25812e5b806f3a22cc58204f23d00c83328fbd4c37350ff96780c72d6c9e98eab93c313699832a814600819e01a44d7e88eef6c353f32d3f69f0a27b605e29a60679116e5c7eaada00101ffffe00105ffffcfe32017c6506c43be29206b54dcebbc9d1880807240da4e39a516ad95e2e68e069aa12fe73b8ceb7a31407f942116fe772bf7602e120c08c335819d3f0040215daa23cd3912e63803737c22b91aeab3bd00bb398963d2a0f5cbe181d6fc363b2cfdd43902d62da1007dbbfde8812580129097be2f8e4b81c100fc8af5c362a4275531b5eaa0652de01564da66d3c2b9a89e4cc8e875cf86015cd44f2664743ae7c30208072bc46bd8d980034893bf36cd2a0ec94903001e308667d56700082ffffe5c47c87a3217fdd2c132c03f7260805ae8b0f51e281229cf88654a22e6a85f2c0e1821817ff4e766e286042c81fcd8fc05ee9ff4703081f10e538289939f81ca081a81a4ea79d130c09b4e5bcfa5b35acb7e00f5f187d853c45fecf1402c51ac74a9ed8b4d208113246c0dcb90855b90c0304ad760aa4cf6412080583fc1e41927284856b2c0edc9080593cb57d760398365765e4b2c1d3e4700ed6bdca5d3c0d197a07692363848f692fbb0231546d4f14ff69f7a036964be4b802ea261d1401eee95624ba8be63a8600eb74630f452d4cd34300c39ae820bad1ebcd1042a2073946c897fc24536fce83ce50fa4ae676d8089aaa02c486c7aedefacd3e2dc7cd70d056d1a09b7bb2ae02d7001f57ff0b3f80041800108000680000800017ffff8000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22568559104) (instOfNatNat (nat_lit 22568559104))) (@OfNat.ofNat Nat (nat_lit 22575760892) (instOfNatNat (nat_lit 22575760892))) (@OfNat.ofNat Nat (nat_lit 228916457328026811179052864008510284521512616600721219992037537896280458125048286383735950267934287599543755349415990048273243141085539396278535917996457372297440124114442243615599387966744673824732591750017622595944201023697740024883382406034384272708837172292663966456703687012437526737253374572726252755737642080870301112903358772819193940463142517690000859497898686741675288162134274930514117428419625410143320663388159512341295386871678309648591861630080162656066155526115086134654814482810329725647722627051698456708973293013144129851642510623805165805510002598086706909002172484671561653401383993290686364445159575442146921170593396944414921417151047063119344822895645579194718725595589246135251613076136654349105381623283762374256883302942412517391333968768832579978285461225403176496606061202201633226838562870329729465337948440426138136854923211089154308024060668230182952175482133861906897213930620976900898854099566290979355387659360673426566239545547498793924546159445094477621496969584163342600840667595264184791854826670058769691786692864097796745965664481309422013912269497604273609499913603607595076552487615007638809421372082179299230777055591785655878150410752926340814792181127250759566430839507295465242530653626999626837811381592780254428182134799511054990855316342082927301269067381679810527429691586047810860954416992772532416720212658557382234017079657689465935061177979930146383640113011942174440368832698359395436010263986316069198798585508896376077732088874908463410552002405103900084404408609885882812903906330728002484731780061652660035648966981877196552941676515136440314797389147300013300060558671712011001345050327097443519718599490205885120236623703623514063386426108989977125947959708739164769707982197169755547267323850086439991640515700141725672523547214350122103033619939925657790257776150114457542210097615235990451042979146383558564664800377022468890527694280389416893119723460183823206235006819611268953601024030842284152470294439303094798014462313777299241288651359448661463510362281166083074255125669512457535180934023210794955730826488051886009959410346599756349185595720517832295142105205051950967572762201997447292229245967905389716890385417241656339744178044933) (instOfNatNat (nat_lit 228916457328026811179052864008510284521512616600721219992037537896280458125048286383735950267934287599543755349415990048273243141085539396278535917996457372297440124114442243615599387966744673824732591750017622595944201023697740024883382406034384272708837172292663966456703687012437526737253374572726252755737642080870301112903358772819193940463142517690000859497898686741675288162134274930514117428419625410143320663388159512341295386871678309648591861630080162656066155526115086134654814482810329725647722627051698456708973293013144129851642510623805165805510002598086706909002172484671561653401383993290686364445159575442146921170593396944414921417151047063119344822895645579194718725595589246135251613076136654349105381623283762374256883302942412517391333968768832579978285461225403176496606061202201633226838562870329729465337948440426138136854923211089154308024060668230182952175482133861906897213930620976900898854099566290979355387659360673426566239545547498793924546159445094477621496969584163342600840667595264184791854826670058769691786692864097796745965664481309422013912269497604273609499913603607595076552487615007638809421372082179299230777055591785655878150410752926340814792181127250759566430839507295465242530653626999626837811381592780254428182134799511054990855316342082927301269067381679810527429691586047810860954416992772532416720212658557382234017079657689465935061177979930146383640113011942174440368832698359395436010263986316069198798585508896376077732088874908463410552002405103900084404408609885882812903906330728002484731780061652660035648966981877196552941676515136440314797389147300013300060558671712011001345050327097443519718599490205885120236623703623514063386426108989977125947959708739164769707982197169755547267323850086439991640515700141725672523547214350122103033619939925657790257776150114457542210097615235990451042979146383558564664800377022468890527694280389416893119723460183823206235006819611268953601024030842284152470294439303094798014462313777299241288651359448661463510362281166083074255125669512457535180934023210794955730826488051886009959410346599756349185595720517832295142105205051950967572762201997447292229245967905389716890385417241656339744178044933)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece489_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece489_q852_oai

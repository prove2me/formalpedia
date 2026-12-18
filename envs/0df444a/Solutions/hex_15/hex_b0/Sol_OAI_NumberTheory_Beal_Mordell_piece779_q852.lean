-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece779_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:52:23.014756+00:00
-- url     : https://prove2.me/submissions/20b19434-78ab-456c-9445-98f87e887cfb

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
private theorem piece779_q852_oai : Chunk 53468629824 53555790849 :=
  certify 0x1800047fff6800167fffb7fff67fff38001580014800148001358cddd6275eaa04abe281000370002510c0f03b74581935cc5030a2753213050e97fc6658075965fe6148bff09c35cd010069d71bd3b016282f920143eedce329abfb1b9c7020008200044b045c5d679b91e4d6fe58110535230cd523d2268c900938f8254f2e3a4787b2580716213f7c7d7e4c77ac903a152283b012a93fcde381814b3a23449770512b1c0800238000f071f4aeb82f346ebe08036fe10f2b96228a9c152c073b693f7ea824051278e0086481a9098a7836cac702000920003941dcd0205660b3bb0f9200dab4ca93cabc1aa473240217d5a27c912ec65f86029029a0ddc0de5f4d4c70200096000361c7715df3b958c4106e581e59762f2113c3ab4d2c9004fa978b3b77bfa95aa2581a85153d82087107ed572c0f4f8b25e50c5ae20986039ee91ec7ad15688d31401215bcc1143f800a3a8e004e208f46b399d7e1cc7006ee015ba93faab4ae8a0084771a3dbb02e6ef402d813d4854c024435d8e002ebe8ccbe0f845f6c30155590b06215feecdf804eb36ae0c40c7b4ab0c0800258000b8deee2a8aa0ec0d9a91960400124000500e2e075d91622d53d1cb00739663ee4e61af0e8a380269534b7bfe0714df0c0208bbb0d473c209498606dba794c7083fadfb314034b82833aadec7bdbe28042135a818d76e83310c00979bb2c5c7285d3498e04001240004962a661c7a7cdb2c2f6cb009203395151808a94a392014503a99b9aeef608b3240258e7674d31f3a5c8e280798d203ecd387b2ec05db31735ce35336da080fa1dc3146607f475445020008e00020f335a82f94f859f921e581cf7b293671ce089ca3c9004ab0c738c0636c31a8a03492c8f870eb037470405d0ed526a7aee3d7604001140003472dca3b3496ddbee4c7010e5f1a113de27691419201e3a1311b8e8a9dea1b240789b144871d470c30228008b62fab1a4d6a0eb92cd020008600014bc379cceca956423d239a034fe142b32df32b3ec300dbd900a3e57a49a8d23816b9c9c5862f23c277c5038c7df35a2705abe1ae92069c016dd742772fe92b2409312414558bc307a1f8e06a042548eead19ffe43005c81d8fbb6abd26498a00dcb083735fa6e0ffc30060b6db2c4bde640861806f2a3c118dafe03c70c0396a99b849eecdd97e048fb5344fcdf28aefac7033327f15fcd7b8e1d810004100008e122223f2b722c16fc08001f8000201f0ba08bdf48cc7a0809cb6e9143918b3d55cc9018f7ab5e47f1b5cfbc6380283ab7a599de343d2f1c08001e80015800138000280008800058000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 53468629824) (instOfNatNat (nat_lit 53468629824))) (@OfNat.ofNat Nat (nat_lit 53555790849) (instOfNatNat (nat_lit 53555790849))) (@OfNat.ofNat Nat (nat_lit 1615026045153841090856845650135438041663161573469180652091977061782408634947410348699172668698785203760097933508089499795876839514238474791787730280387092515941867400657490135626058002321297462958337333912476859125697927698660970232494260098901300368168615214946072117423639597473262715219659323429752623756214537372802863361952695330303817258655382975558185747121202893956029009951019476963652616132865763267333102596031117718837624328119687016652285033415034999907157122952635653147525449393593208812993532638637939515554118151260831914353190704948913806186688035946064177703533765905543727804753200217229087825604904196514399677864765822473642456676085913681340350008183560831555462775882587372159462380041190708706262092442355418425993160331371777452396494048115373323445015692045706105571352462243196341831849078396298400793277728828215388529017946058729798129508112336496970665077673348750260010936325835670425161423503083498823287621717876041140027590172098790111245956040620843161566726613131385253454511521550792928815736042489793134507881704606420335465937450350699911875702855395881671019216862408784893260273847912267002851182152703475167955288184061688336850842613733064172729304729504985150889669008474053826198326772155203549536791555247545475322784165562750514130721168467113838154137797414026349027581980807637324200218729494253051757756615747626407556037622038837463443329683734407135400999297838543679675664788219522000600150948534474069716708409449349380921684704600653128403795578756791120520250822122360564427684131776302406705635638991220243636481700405325002849378209018460051040720188114749138759626337189704147335782192999513508329929321781277991140026915580308196809455227208532027046472070910124221805884251713461493880476558247362185495107454612057803596088238221694316605792388795032125996367156062896555620719402700388098826967221239116596397468288240936423835418539523307636345177086005104225113773826446695883367372360125873649283354681462089003586066344602293322337926380434080042570001599129654289089133695459407213007213262758337348091065847662911901756311460703932435334533122364500184417135373029490747480121640821739062301710437460211330085567638496269751722928482666930613991051977459681539351046588412016816381316549237248920024875944418208669761549) (instOfNatNat (nat_lit 1615026045153841090856845650135438041663161573469180652091977061782408634947410348699172668698785203760097933508089499795876839514238474791787730280387092515941867400657490135626058002321297462958337333912476859125697927698660970232494260098901300368168615214946072117423639597473262715219659323429752623756214537372802863361952695330303817258655382975558185747121202893956029009951019476963652616132865763267333102596031117718837624328119687016652285033415034999907157122952635653147525449393593208812993532638637939515554118151260831914353190704948913806186688035946064177703533765905543727804753200217229087825604904196514399677864765822473642456676085913681340350008183560831555462775882587372159462380041190708706262092442355418425993160331371777452396494048115373323445015692045706105571352462243196341831849078396298400793277728828215388529017946058729798129508112336496970665077673348750260010936325835670425161423503083498823287621717876041140027590172098790111245956040620843161566726613131385253454511521550792928815736042489793134507881704606420335465937450350699911875702855395881671019216862408784893260273847912267002851182152703475167955288184061688336850842613733064172729304729504985150889669008474053826198326772155203549536791555247545475322784165562750514130721168467113838154137797414026349027581980807637324200218729494253051757756615747626407556037622038837463443329683734407135400999297838543679675664788219522000600150948534474069716708409449349380921684704600653128403795578756791120520250822122360564427684131776302406705635638991220243636481700405325002849378209018460051040720188114749138759626337189704147335782192999513508329929321781277991140026915580308196809455227208532027046472070910124221805884251713461493880476558247362185495107454612057803596088238221694316605792388795032125996367156062896555620719402700388098826967221239116596397468288240936423835418539523307636345177086005104225113773826446695883367372360125873649283354681462089003586066344602293322337926380434080042570001599129654289089133695459407213007213262758337348091065847662911901756311460703932435334533122364500184417135373029490747480121640821739062301710437460211330085567638496269751722928482666930613991051977459681539351046588412016816381316549237248920024875944418208669761549)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece779_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece779_q852_oai

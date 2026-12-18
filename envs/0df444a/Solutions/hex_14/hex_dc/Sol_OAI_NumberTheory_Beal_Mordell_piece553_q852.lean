-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece553_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:43.742808+00:00
-- url     : https://prove2.me/submissions/3484d86c-bcfb-4abe-b40f-c0ecc22ad2b8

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
private theorem piece553_q852_oai : Chunk 26479096856 26500174788 :=
  certify 0x62a03187bf8ee3e10419200e637c1f9c7a072ad9c7019957c99ad9be17e07ea580a251033fe6859c12fc03220446155593234d2f9604000c40003132384f6dfc217a67f1408002980006c7e2b293536a195c8133b99bdb9cd5a507d9b2c0a57a9e0af210915af6280b16a3a340576c9df1632c0e25696e33a11a6e1f18e00351ba89b21f3249e4b240fd0d35e89b1c9fc2068e04e98a8e56fc6f19d05c7028ac445b836013bd6d6380a7bd68ba6c2f9ca39c500cc86aaddb7b006e7a1800c6ec282eed86b81d31c0dd1c34b81471995a678e040016c0002ede54434767d26cc63f4b0081099b07f6ec3958ede5812364585b9951d110a949030991e2db8d95dd9c38a01e7b50d17acafce7e7c702000c600014d8dbf9e870099c37a0165ddd929a0a21fb5b1408003380005790fb525131da041f852681c5c6cbc217cc9ef7b1c9030af411448134a7e53765802ee88e8d2532262f6c5029225cffdce95cca988a072c5c916eaac6ae27040ff710f10426e5cdc80ff93852344603cf3f0c080035800040efdf2a35dd294b6b1648183f3d44e45376956a0c90353f455e4288d596b76381374e86633f1169bfff1c082434075ffd91b49558e027ef0d7aa5a0a4d950c703031580c7cdc274d84a381cca60f17ab950241b0c03fba1604e332d8e9c6281ba1724cc3b6b8194c1032cae8873c333d2fa820258cfc66fb4a5aaeb04003d132a9a0257c1660801aea48ac5c83e9b900dbb00ae74a6adb9daa39a0780f0740b6683985bf02000de00010cb036a5f1348bd7950a58007913cb4a3fe20cafc080038800033faed2e125645e687cf96073f7d3eed53994bbc9140866b844ddd542af87f8e03b8a22229d00ac35a9140c17f5cfb77882a6cf628139f3a6946a8647319c503156c5b844ccf8f358201959534f5e0047fef62f3408713a2a346ccc571e8192b517b64a6f75bbd037be3c01dc80097d26638197baa78d70ef5a49d94900e27618e3d2f6e3fd1638015c790d1081a5b502000e20000cf75d809b269a6708506581b58ac550d29e7ff885c90360b0e9334f3dc7ec218006397bcdb44b43aefc0257d542d87ba16b02080fdf6bac892681257c1039eca98d35f4a5c88aa380193efdee36e8606ec02645f01d5f63c86e019e66c34e961612e1c64c53008aeb44a711e82271ec001cc00017ec77fc9d4ec92bad040800398001f800118000580002800008000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26479096856) (instOfNatNat (nat_lit 26479096856))) (@OfNat.ofNat Nat (nat_lit 26500174788) (instOfNatNat (nat_lit 26500174788))) (@OfNat.ofNat Nat (nat_lit 6551186151833988896689947083743115446802210482994970319558886736337929522044008680948465989431144782677812033065642129330111698046555676725916629747178596917814795429168120025038054784566822889119065476275427527312715315358983513755454877868719852913537579440670400057891774035006664470371085773109767304674102310884405336191826364641211841634007073498423689796372232270677330340895892736700197387642938520855024574812720301009709818010364167857170041032433901201917327897602660822889578322335139949000966086617236177931867169889938697318407791631494457703939105275818317663609406507665042859050786017193053984547131920805971840331407209992376647390659291776252202938501191571905004256010118124660096195676004298629325186716385384113632134881959743075595888670673906597224665901887103079866427794891391261316876526449934258041584889556475449605921166832787814543059414503887605103249481605206325096007437209654636750477615781143177371632660989698704206669241812110555581516633745510225882081322420970094996310276495626708494870835431591908368699687013779782523531918443981803114343047985561528000516323016931436449338147575982229860980264214203132285163928544963623259048134990305687764603907279381543188764931660534738480815759406114943855769245190460259502159958167279039008514704405045314248986382390068010451657317362342690028713984281634642336828892787554709970694090232358832398164620730957643128159538688013843974505860388306113710353084130484209853681255656481259026907260981173464091397575238709875489115562745148270097425477091063911306606330931799971656549876222178572486821914988479437332220663483606790961808088033935713879541966715178929397115477821769880067360966858521478252718809549121758319727790633812023800839175397162921266858696170954859219445439148134135878186888678011326167127517328081488187461015820026295345632488566265895549571501845706004973705966913673829574966229800219117757110259227987677717316525320370634377085806175551424732702644563947112624038673961541159256307647151347704096810246857471557180787847901608679547455334918045805226445273158423766653025944938490429695794348038) (instOfNatNat (nat_lit 6551186151833988896689947083743115446802210482994970319558886736337929522044008680948465989431144782677812033065642129330111698046555676725916629747178596917814795429168120025038054784566822889119065476275427527312715315358983513755454877868719852913537579440670400057891774035006664470371085773109767304674102310884405336191826364641211841634007073498423689796372232270677330340895892736700197387642938520855024574812720301009709818010364167857170041032433901201917327897602660822889578322335139949000966086617236177931867169889938697318407791631494457703939105275818317663609406507665042859050786017193053984547131920805971840331407209992376647390659291776252202938501191571905004256010118124660096195676004298629325186716385384113632134881959743075595888670673906597224665901887103079866427794891391261316876526449934258041584889556475449605921166832787814543059414503887605103249481605206325096007437209654636750477615781143177371632660989698704206669241812110555581516633745510225882081322420970094996310276495626708494870835431591908368699687013779782523531918443981803114343047985561528000516323016931436449338147575982229860980264214203132285163928544963623259048134990305687764603907279381543188764931660534738480815759406114943855769245190460259502159958167279039008514704405045314248986382390068010451657317362342690028713984281634642336828892787554709970694090232358832398164620730957643128159538688013843974505860388306113710353084130484209853681255656481259026907260981173464091397575238709875489115562745148270097425477091063911306606330931799971656549876222178572486821914988479437332220663483606790961808088033935713879541966715178929397115477821769880067360966858521478252718809549121758319727790633812023800839175397162921266858696170954859219445439148134135878186888678011326167127517328081488187461015820026295345632488566265895549571501845706004973705966913673829574966229800219117757110259227987677717316525320370634377085806175551424732702644563947112624038673961541159256307647151347704096810246857471557180787847901608679547455334918045805226445273158423766653025944938490429695794348038)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece553_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece553_q852_oai

-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece556_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:47.592869+00:00
-- url     : https://prove2.me/submissions/989ac745-5b3a-491f-8137-d12f35b8b3bf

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
private theorem piece556_q852_oai : Chunk 26596778012 26613452700 :=
  certify 0x3d5eb6a22982fcc9790c02c0b08b4631bc31b96c9292c80d23ab877705ec8dbd331565a85b92bee5a8606a6cf25bdf62ab600021ffff90fe9931575f8e6ff53920173f23bfb0f050f16bf240f585318701a400d03628070f771e3c214b1d15450274e0933244a5812df8061959cda11d7b4c6fc03ef9a474b00e505a46281e03bdafb95378d24fc03883fa9d2c87fa0b41754fae0603f461813718ed3b5ac9cfcf164ada78a6a960083ac3fde7fab66390401fc817f04284851fec99606b3e74cbc75d8c33800367fffd54e8f0bb865c00164eb96062ca1e5a754b51717d49340e53b4fb4e130de77606502f4e1ae6aa52544300d01dc7fabf6fab87a04001abfffefebb53fd7e42f540dc34b00ce289921638a80b0a192064d5c8bcc9abbc0fb040b10fa3affe374d14608044485b0a7fa8dac8fc0bb3659603577f1e5e06481dc349558ecbc16dbd0181eb791bdf8a97720615de9a0724ab11e4ff2400f77cb38927e71e4208100068ffff87d6e791a3bf400430e12c0e436fe3ce0cbb5fe09596042771b32e5b3c14eb3c703511898f7c2555abce2381ed2bf615e76f97ed491c0faa78aacf78c8986d86057391db85e510a72dc3031d9af622bf1cb47203f42b559efee62b710402597907b1c74f9f47e05b98ef158f8e4474f4026b8fddd79b55b076073e79f207e9ecd90964703f95abc4648a1e9d1f80611612538df5c4b6b8e9595c0d589b70862e0ed1c798e43921ac6d9a6198f1c0cb7f1bd611136db0e08040e0f8c0d9c51497ab1c0dbe2c9b213e845a7100068ffff783a6524e96d59ff9e232c019380bcdb7dedcfc0ef268115fa9028dc174eb8fa000d1fffeb25eaae3ec02e0917a065806a68516482acb34610c05ccff659368eff0122281a91ee5b2e099e93fcb1c0817e3c9031981ea8d2281d52fd96a6ab523451c5022fc8bd7f67d84a07a00022cea9faf630fc643029ad20fe6d470bac1f81a1e7059734492ba3d0073b0e59a438fe93d339206d1a05b4b982e38bb00a0cf5490f825141d808e8b8cb9f718b5f44158685900a0cf5490f825141d7fa382b1d1fcd2a128c6fcd034c64c4aa691adac378ffe6bd1032f74f1303fb80e425e6c345408e800f543d136ef72a81a9f9bbb08bc98438f70181b3557a5b9bcc806f8012a026111acf35afd8800ac4901017dfb6944a47ebb7ca35e74b2587129baf4e3a1a21f205ff959bd89393870cd3bf17edd657000d7bcdd617aa469fbb2bc54e1eff9b3702000cdfffe65c39baca5ea4c5419f92019a657e9baa86ab77114045237416923518676063dc92f018756acaf403a9fdd963c679c19e804bb9695eb7dce375a0c9029144987dec01d2dd8100068ffff053edaaa2dc0ff1320a32c0800348002f800007fff680003800018000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26596778012) (instOfNatNat (nat_lit 26596778012))) (@OfNat.ofNat Nat (nat_lit 26613452700) (instOfNatNat (nat_lit 26613452700))) (@OfNat.ofNat Nat (nat_lit 48026509906740493579935375830613745292178245238133185606495449054145536615254904560139382361697012770366048713284627289608330572016562479493554365142866087283558840939528561434037870647060525881562143250059439306965654091971881302287397383842353567084857569203905099566847631620321533659115163949223062411947869089819415467984046446135832399851743682015637239586924045157971252369021442203855635124383494990631784052938115755851122074315086586016660088417461168263965536942459890828287464818392345869273708547975310980043438497676344475682737078093332653560832134678499462755576486625466126493941751952921972136057113922195110167825479609730905375897744669930527989218651724236093670708390545745022453320468710933042771630602428553481746418951472139831836537963786944992616733224009046509421714139537320564964650815757653015269946998121433959264946765463395897721803486566934082170247373453681225724650443640721850340501949807693188561522858250624663895323292489225116153223542504200145409240115619221873325202338378817418402220535398685524736518303734194715197598888010301969355861889772169539865437802869185894567077861521268804288233176197520704865854510163091760145399728860474121550854166164567299007243875289276482363723082663531099289455784513250475383649553800088080130272332513537555705601711004659538775819769374252990807791272368391025122462624274678417177313800997875153280416425227854628782832715658893505109385922030447321837329147346572174964103360289211838166805712849087042221594340496600819048757587350473652034642332617241904714391293924069938229953223965473501568826058290905507145267082924514556357806041338090671136581978205785827011971781812330720506532221196422238713579935184886054829146203318520039620849803059130190735726752122041296128947185640465430581894059607441827699625397279116154677715812973251665919252007840960676554392455515359552375706008413874169172180452735873381668019413092365045186825097460902096687843677049257990782995172952399632088123213580734575607076430605959221822868917621545488142614062760519869751578680907669557991680425676396116346251203519193137758490948766038670397708442482794345567247971975922206633156764464358121087800264946956276035437193769312801032380105791520278460058067135810551475179913145368307163423413220350780195111246844557970443233268137644813883704029660732527952474574474151316816003402931346078580888157267479669386698064875214940839634252618792966) (instOfNatNat (nat_lit 48026509906740493579935375830613745292178245238133185606495449054145536615254904560139382361697012770366048713284627289608330572016562479493554365142866087283558840939528561434037870647060525881562143250059439306965654091971881302287397383842353567084857569203905099566847631620321533659115163949223062411947869089819415467984046446135832399851743682015637239586924045157971252369021442203855635124383494990631784052938115755851122074315086586016660088417461168263965536942459890828287464818392345869273708547975310980043438497676344475682737078093332653560832134678499462755576486625466126493941751952921972136057113922195110167825479609730905375897744669930527989218651724236093670708390545745022453320468710933042771630602428553481746418951472139831836537963786944992616733224009046509421714139537320564964650815757653015269946998121433959264946765463395897721803486566934082170247373453681225724650443640721850340501949807693188561522858250624663895323292489225116153223542504200145409240115619221873325202338378817418402220535398685524736518303734194715197598888010301969355861889772169539865437802869185894567077861521268804288233176197520704865854510163091760145399728860474121550854166164567299007243875289276482363723082663531099289455784513250475383649553800088080130272332513537555705601711004659538775819769374252990807791272368391025122462624274678417177313800997875153280416425227854628782832715658893505109385922030447321837329147346572174964103360289211838166805712849087042221594340496600819048757587350473652034642332617241904714391293924069938229953223965473501568826058290905507145267082924514556357806041338090671136581978205785827011971781812330720506532221196422238713579935184886054829146203318520039620849803059130190735726752122041296128947185640465430581894059607441827699625397279116154677715812973251665919252007840960676554392455515359552375706008413874169172180452735873381668019413092365045186825097460902096687843677049257990782995172952399632088123213580734575607076430605959221822868917621545488142614062760519869751578680907669557991680425676396116346251203519193137758490948766038670397708442482794345567247971975922206633156764464358121087800264946956276035437193769312801032380105791520278460058067135810551475179913145368307163423413220350780195111246844557970443233268137644813883704029660732527952474574474151316816003402931346078580888157267479669386698064875214940839634252618792966)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece556_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece556_q852_oai
